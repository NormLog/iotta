package org.leoprover.iotta.tstp

import org.leoprover.iotta.*
import org.leoprover.iotta.prover.*
import scala.collection.mutable

/** Renders a membership proof as an SZS-delimited TSTP refutation. */
object TSTP {
  /** Render one query. The problem supplies the file declarations and the goal may be external. */
  def apply(problem: Problem, goal: Annotated[Formula], proof: MembershipProof, file: String): String = {
    val label = s"$file#${goal.name}"
    val sources = TSTPSourceIndex(problem, goal, file)
    val prefix = freshPrefix(problem, goal)
    val body = proof match {
      case r: Refutation => unconstrained(problem.theory, goal, r, sources, prefix)
      case c: CredulousProof => IndexedRenderer(problem.theory, sources, prefix).render(c)
      case s: SkepticalProof => IndexedRenderer(problem.theory, sources, prefix).render(s)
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

  private def splitSteps(proof: Refutation): Vector[StepIndex] = {
    val needed = mutable.Set.empty[StepIndex]
    val todo = mutable.Stack(proof.root)
    while (todo.nonEmpty) {
      val i = todo.pop()
      if (needed.add(i)) {
        proof.steps(i).parents.foreach(todo.push)
        proof.steps(i).admissionWitness.foreach(todo.push)
      }
    }
    needed.toVector.sorted
  }

  private def unconstrained(theory: Theory, goal: Annotated[Formula], proof: Refutation,
                            sources: TSTPSourceIndex, prefix: String): String = {
    val out = Vector.newBuilder[String]
    val needed = splitSteps(proof)
    val gateNeeded = proof.steps(proof.root).split.side == Side.In
    val gate = prefix + "all_selected"

    def selector(i: NormIndex): String = s"${prefix}s$i"

    def declarations(): Unit = {
      val used = needed.flatMap { i =>
        val step = proof.steps(i)
        step.source.map(sources.source(step.rule, _))
      }.toSet ++ Set(sources.logic, sources.conjecture)
      out ++= sources.declarations(used)
      out += s"tff(denial,negated_conjecture,~ (${goal.value.pretty}),inference(negate_conjecture,[status(cth)],[${sources.conjecture}]))."
      for ((atom, index) <- proof.atoms.zipWithIndex) {
        out += s"% ${prefix}in_${index + 1} and ${prefix}out_${index + 1} represent $atom"
      }
      for ((norm, index) <- theory.norms.zipWithIndex) {
        out += s"% ${selector(index + 1)} selects ${norm.name}"
      }
    }

    def defineGate(): Unit = {
      val all = (1 to proof.selectors).map(selector).mkString(" & ")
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

    def parents(step: Step): Vector[String] = step.source match {
      case Some(_) if step.rule == Rule.DeniedGoal => Vector(sources.logic, "denial")
      case Some(name) => Vector(sources.logic, sources.source(step.rule, name))
      case None =>
        val ids = step.parents.map(j => s"c$j")
        if (step.rule == Rule.Reuse || step.rule == Rule.Materialize) sources.logic +: ids else ids
    }

    def emitStep(i: StepIndex): Unit = {
      val step = proof.steps(i)
      val status = if (step.rule.isResolution) "[status(thm)]" else "[]"
      val inference = s"inference(${step.rule.pretty},$status,[${parents(step).mkString(",")}])"
      out += s"cnf(c$i,plain,(${clause(step.split)}),$inference)."
    }

    declarations()
    if (gateNeeded) defineGate()
    needed.foreach(emitStep)
    if (gateNeeded) {
      out += s"cnf(open_input,plain,~ $gate,inference(iotta_open_input,[status(thm)],[gate_def,c${proof.witness}]))."
      out += s"cnf(refutation,plain,$$false,inference(resolution,[status(thm)],[c${proof.root},open_input]))."
    }
    out.result().mkString("\n")
  }

  /** Serializes indexed derivations and the certificates or Boolean steps that use them. */
  private final class IndexedRenderer(theory: Theory, sources: TSTPSourceIndex, prefix: String) {
    private val lines = Vector.newBuilder[String]
    // Consecutive identifiers span all embedded derivations in this refutation.
    private var count = 0
    // Several Extend steps can cite a single certificate.
    private val certificates = mutable.Map.empty[Feasibility, String]
    private val context = Vector(sources.logic, sources.conjecture)

    private def atom(n: String): String = quote(prefix + "atom_" + n)

    private def list(xs: Iterable[String]): String = {
      xs.foldRight(prefix + "nil")((x, tail) => s"${prefix}cons($x,$tail)")
    }

    private def indices(xs: Set[NormIndex]): String = list(xs.toVector.sorted.map(i => s"${prefix}n$i"))

    private def valuation(xs: Set[String]): String = list(xs.toVector.sorted.map(atom))

    private def emit(form: String, rule: String, parents: Vector[String], asCNF: Boolean = false): String = {
      val id = s"d$count"
      count += 1
      val lang = if (asCNF) "cnf" else "fof"
      val status = if (rule == "resolution") "[status(thm)]" else "[]"
      lines += s"$lang($id,plain,($form),inference($rule,$status,[${parents.mkString(",")}]))."
      id
    }

    private def certificate(c: Feasibility): String = certificates.getOrElseUpdate(c, {
      val models = list(c.omittedModels.map(valuation))
      val record = s"${prefix}feas(${indices(c.retained)},${indices(c.selected)},${valuation(c.output)},$models)"
      val premises = Vector(sources.logic) ++ theory.inputs.map(n => sources.input(n.name)) ++
        c.retained.toVector.sorted.map(i => sources.norm(theory.norms(i - 1).name))
      emit(record, "iotta_feas", premises)
    })

    private def terminal(r: Refutation, query: String): String = {
      val ids = mutable.Map.empty[StepIndex, String]

      def signed(l: Pivot, symbol: String): String = {
        if (l < 0) s"${prefix}neg($symbol)" else s"${prefix}pos($symbol)"
      }

      def judgement(step: Step): String = {
        val s = step.split
        val guard = list(s.guard.toVector.sorted.map(l => signed(l, s"${prefix}n${l.abs}")))
        val clause = list(s.clause.toVector.sorted.map(l => signed(l, atom(r.atoms(l.abs - 1)))))
        val side = if (s.side == Side.In) "input" else "output"
        s"${prefix}indexed($prefix$query,${indices(step.support)},$prefix$side,$guard,$clause)"
      }

      def premises(step: Step): Vector[String] = step.source match {
        case Some(_) if step.rule == Rule.DeniedGoal => if (query == "conflict") Vector(sources.logic) else context
        case Some(name) => Vector(sources.logic, sources.source(step.rule, name))
        case None => step.parents.map(ids)
      }

      for (i <- splitSteps(r)) {
        val step = r.steps(i)
        val parents = premises(step) ++ step.admissionWitness.map(ids)
        ids(i) = emit(judgement(step), step.rule.pretty, parents)
      }
      emit(s"${prefix}closed($prefix$query,${indices(r.support)})", "iotta_close", Vector(ids(r.root)))
    }

    private def booleanSteps(proof: SkepticalProof): Vector[BooleanStepIndex] = {
      val needed = mutable.Set.empty[BooleanStepIndex]
      val todo = mutable.Stack(proof.root)
      while (todo.nonEmpty) {
        val i = todo.pop()
        if (needed.add(i)) {
          proof.steps(i).rule match {
            case BooleanRule.Resolve(l, r, _) =>
              todo.push(l)
              todo.push(r)
            case _ => ()
          }
        }
      }
      needed.toVector.sorted
    }

    private def skeptical(proof: SkepticalProof): Unit = {
      val ids = mutable.Map.empty[BooleanStepIndex, String]

      def inference(rule: BooleanRule): (String, Vector[String]) = rule match {
        case BooleanRule.Conflict(r) => ("iotta_conflict", Vector(terminal(r, "conflict"), "denial"))
        case BooleanRule.Deny(r) => ("iotta_deny", Vector(terminal(r, "goal"), "denial"))
        case BooleanRule.Extend(c, _) => ("iotta_extend", Vector(certificate(c), "denial"))
        case BooleanRule.Resolve(l, r, _) => ("resolution", Vector(ids(l), ids(r)))
      }

      def clause(literals: Set[RetentionLiteral]): String = {
        if (literals.isEmpty) "$false"
        else literals.toVector.sorted.map(l => (if (l < 0) "~ " else "") + s"${prefix}u${l.abs}").mkString(" | ")
      }

      for (i <- booleanSteps(proof)) {
        val step = proof.steps(i)
        val (rule, parents) = inference(step.rule)
        ids(i) = emit(clause(step.clause), rule, parents, asCNF = true)
      }
      emit("$false", "iotta_skep", Vector(ids(proof.root)))
    }

    /** Emit the source declarations, denial of membership and its refutation. */
    def render(proof: CredulousProof | SkepticalProof): String = {
      lines ++= sources.declarations
      lines += s"fof(denial,negated_conjecture,~ ${prefix}member,inference(iotta_deny_membership,[],[${context.mkString(",")}]))."
      proof match {
        case c: CredulousProof =>
          val parents = Vector(terminal(c.terminal, "goal"), certificate(c.certificate))
          val member = emit(prefix + "member", "iotta_cred", parents)
          emit("$false", "resolution", Vector(member, "denial"))
        case s: SkepticalProof => skeptical(s)
      }
      lines.result().mkString("\n")
    }
  }
}
