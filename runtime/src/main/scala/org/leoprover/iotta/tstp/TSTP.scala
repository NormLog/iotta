package org.leoprover.iotta.tstp

import org.leoprover.iotta.*
import org.leoprover.iotta.calculus.*
import org.leoprover.iotta.calculus.BooleanInference.*
import scala.collection.mutable

/** Renders a [[org.leoprover.iotta.calculus.MembershipProof MembershipProof]] as an SZS-delimited TSTP refutation. */
object TSTP {
  // Classical resolution introduced by the rendering of a membership proof.
  private val resolution = "resolution"

  /** The query established by an indexed split derivation. */
  private enum Query(val tag: String) {
    case Goal extends Query("goal")
    case Conflict extends Query("conflict")
  }

  /** Reuse and materialization cite the logic declaration as well as their split premises. */
  private def splitParents(step: Step, sources: TSTPSourceIndex, denial: Vector[String],
                           id: StepIndex => String): Vector[String] = step.source match {
    case Some(_) if step.rule == DeniedGoal => denial
    case Some(name) => Vector(sources.logic, sources.source(step.rule, name))
    case None =>
      val parents = step.parents.map(id)
      step.rule match {
        case Reuse | Materialization => sources.logic +: parents
        case _ => parents
      }
  }

  /** Name the admission witness explicitly. Append it only when it is an additional premise. */
  private def inference(rule: String, parents: Vector[String], theorem: Boolean,
                        witness: Option[String] = None): String = {
    val info = Option.when(theorem)("status(thm)").toVector ++ witness.map(id => s"admission_witness($id)")
    val references = parents ++ witness.filterNot(parents.contains)
    s"inference($rule,[${info.mkString(",")}],[${references.mkString(",")}])"
  }

  /** Render the proof's goal using the problem's file declarations. The goal may be external.
    * @throws IllegalArgumentException if the problem and proof have different theories.
    */
  def apply(problem: Problem, proof: MembershipProof, file: String): String = {
    require(problem.theory == proof.theory, "The problem and the proof must have the same theory")
    val goal = proof.goal
    val label = s"$file#${goal.name}"
    val sources = TSTPSourceIndex(problem, goal, file)
    val prefix = freshPrefix(problem, goal)
    val body = proof match {
      case u: UnconstrainedProof => unconstrained(u, sources, prefix)
      case c: CredulousProof => IndexedRenderer(c.theory, sources, prefix).render(c)
      case s: SkepticalProof => IndexedRenderer(s.theory, sources, prefix).render(s)
    }
    s"% SZS output start Refutation for $label\n$body\n% SZS output end Refutation for $label"
  }

  private def freshPrefix(problem: Problem, goal: Annotated[Formula]): String = {
    val theory = problem.theory
    val entries = Vector(theory.logic) ++ theory.norms ++ theory.inputs ++ problem.goals :+ goal
    val texts = entries.map(_.value.pretty)
    Iterator.iterate("io_")(_ + "x_").find(pre => !texts.exists(_.contains(pre))).get
  }

  /** Escape a TPTP single-quoted atom. */
  private[tstp] def quote(s: String): String = "'" + s.replace("\\", "\\\\").replace("'", "\\'") + "'"

  private def unconstrained(proof: UnconstrainedProof, sources: TSTPSourceIndex, prefix: String): String = {
    val derivation = proof.derivation
    val out = Vector.newBuilder[String]
    val needed = derivation.reachableSteps
    val gateNeeded = derivation.steps(derivation.root).split.requiresWitness
    val gate = prefix + "all_selected"
    val denial = Vector(sources.logic, "denial")

    def selector(i: NormIndex): String = s"${prefix}s$i"

    def declarations(): Unit = {
      val used = needed.flatMap { i =>
        val step = derivation.steps(i)
        step.source.map(sources.source(step.rule, _))
      }.toSet ++ Set(sources.logic, sources.conjecture)
      out ++= sources.declarations(used)
      out += s"tff(denial,negated_conjecture,~ (${proof.goal.value.pretty}),inference(negate_conjecture,[status(cth)],[${sources.conjecture}]))."
      for ((atom, index) <- derivation.atoms.zipWithIndex) {
        out += s"% ${prefix}in_${index + 1} and ${prefix}out_${index + 1} represent $atom"
      }
      for ((norm, index) <- proof.theory.norms.zipWithIndex) {
        out += s"% ${selector(index + 1)} selects ${norm.name}"
      }
    }

    def defineGate(): Unit = {
      val all = (1 to derivation.selectors).map(selector).mkString(" & ")
      val rhs = if (all.isEmpty) "$true" else all
      out += s"fof(gate_def,definition,($gate <=> ($rhs)),introduced(definition))."
    }

    def clause(s: Split): String = {
      def signed(l: Pivot, atom: String): String = if (l < 0) "~ " + atom else atom
      val tag = if (s.side == Side.In) "in" else "out"
      val literals = Option.when(s.side == Side.In)(gate).toVector ++
        s.guard.toVector.sorted.map(l => signed(l, selector(l.abs))) ++
        s.clause.toVector.sorted.map(l => signed(l, s"${prefix}${tag}_${l.abs}"))
      if (literals.isEmpty) "$false" else literals.mkString(" | ")
    }

    def emitStep(i: StepIndex): Unit = {
      val step = derivation.steps(i)
      val parents = splitParents(step, sources, denial, j => s"c$j")
      val origin = inference(step.rule.pretty, parents, step.rule.isResolution)
      out += s"cnf(c$i,plain,(${clause(step.split)}),$origin)."
    }

    declarations()
    if (gateNeeded) defineGate()
    needed.foreach(emitStep)
    if (gateNeeded) {
      out += s"cnf(open_input,plain,~ $gate,inference(iotta_open_input,[status(thm)],[gate_def,c${derivation.witness}]))."
      out += s"cnf(refutation,plain,$$false,inference($resolution,[status(thm)],[c${derivation.root},open_input]))."
    }
    out.result().mkString("\n")
  }

  /** Serializes indexed derivations and the certificates or Boolean steps that use them. */
  private final class IndexedRenderer(theory: Theory, sources: TSTPSourceIndex, prefix: String) {
    private val lines = Vector.newBuilder[String]
    // Consecutive identifiers span all embedded derivations in this refutation.
    private var count = 0
    // Several Extend steps can cite a single certificate.
    private val certificates = mutable.Map.empty[FeasibilityCertificate, String]
    private val context = Vector(sources.logic, sources.conjecture)

    private def atom(n: String): String = quote(prefix + "atom_" + n)

    private def list(xs: Iterable[String]): String = {
      xs.foldRight(prefix + "nil")((x, tail) => s"${prefix}cons($x,$tail)")
    }

    private def indices(xs: Set[NormIndex]): String = list(xs.toVector.sorted.map(i => s"${prefix}n$i"))

    private def valuation(xs: Set[String]): String = list(xs.toVector.sorted.map(atom))

    private def emit(form: String, rule: String, parents: Vector[String],
                     asCNF: Boolean = false, theorem: Boolean = false, witness: Option[String] = None): String = {
      val id = s"d$count"
      count += 1
      val lang = if (asCNF) "cnf" else "fof"
      val origin = inference(rule, parents, theorem, witness)
      lines += s"$lang($id,plain,($form),$origin)."
      id
    }

    private def certificate(c: FeasibilityCertificate): String = certificates.getOrElseUpdate(c, {
      val models = list(c.omittedModels.map(valuation))
      val record = s"${prefix}feas(${indices(c.retained)},${indices(c.selected)},${valuation(c.output)},$models)"
      val premises = Vector(sources.logic) ++ theory.inputs.map(n => sources.input(n.name)) ++
        c.retained.toVector.sorted.map(i => sources.norm(theory.norms(i - 1).name))
      emit(record, "iotta_feas", premises)
    })

    private def refutation(r: Refutation, query: Query): String = {
      val ids = mutable.Map.empty[StepIndex, String]
      val querySymbol = prefix + query.tag
      val denial = query match {
        case Query.Goal => context
        case Query.Conflict => Vector(sources.logic)
      }

      def signed(l: Pivot, symbol: String): String = {
        if (l < 0) s"${prefix}neg($symbol)" else s"${prefix}pos($symbol)"
      }

      def judgement(step: Step): String = {
        val s = step.split
        val guard = list(s.guard.toVector.sorted.map(l => signed(l, s"${prefix}n${l.abs}")))
        val clause = list(s.clause.toVector.sorted.map(l => signed(l, atom(r.atoms(l.abs - 1)))))
        val side = if (s.side == Side.In) "input" else "output"
        s"${prefix}indexed($querySymbol,${indices(step.support)},$prefix$side,$guard,$clause)"
      }

      for (i <- r.reachableSteps) {
        val step = r.steps(i)
        val parents = splitParents(step, sources, denial, ids)
        ids(i) = emit(judgement(step), step.rule.pretty, parents, witness = step.admissionWitness.map(ids))
      }
      emit(s"${prefix}closed($querySymbol,${indices(r.support)})", "iotta_close", Vector(ids(r.root)))
    }

    private def skeptical(proof: SkepticalProof): Unit = {
      val ids = mutable.Map.empty[BooleanStepIndex, String]

      def premises(inference: BooleanInference): Vector[String] = inference match {
        case ByConflict(r) => Vector(refutation(r, Query.Conflict), "denial")
        case ByDeny(r) => Vector(refutation(r, Query.Goal), "denial")
        case ByExtend(c, _) => Vector(certificate(c), "denial")
        case ByResolution(l, r, _) => Vector(ids(l), ids(r))
      }

      def clause(literals: BooleanClause): String = {
        if (literals.isEmpty) "$false"
        else literals.toVector.sorted.map(l => (if (l < 0) "~ " else "") + s"${prefix}u${l.abs}").mkString(" | ")
      }

      for (i <- proof.reachableSteps) {
        val step = proof.steps(i)
        ids(i) = emit(clause(step.clause), step.rule.pretty, premises(step.inference),
          asCNF = true, theorem = step.rule.isResolution)
      }
      emit("$false", "iotta_skep", Vector(ids(proof.root)))
    }

    /** Emit the source declarations, denial of membership and its refutation. */
    def render(proof: CredulousProof | SkepticalProof): String = {
      lines ++= sources.declarations
      lines += s"fof(denial,negated_conjecture,~ ${prefix}member,inference(iotta_deny_membership,[],[${context.mkString(",")}]))."
      proof match {
        case c: CredulousProof =>
          val parents = Vector(refutation(c.derivation, Query.Goal), certificate(c.certificate))
          val member = emit(prefix + "member", "iotta_cred", parents)
          emit("$false", resolution, Vector(member, "denial"), theorem = true)
        case s: SkepticalProof => skeptical(s)
      }
      lines.result().mkString("\n")
    }
  }
}
