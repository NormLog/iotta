package org.leoprover.iotta.tstp

import org.leoprover.iotta.*
import org.leoprover.iotta.prover.{BooleanRule, CredulousProof, Feasibility, MembershipProof, Refutation, Rule, SkepticalProof}

import scala.collection.mutable

object TSTP {
  private[iotta] def freshPrefix(p: Problem): String =
    val entries = Vector(p.logic) ++ p.norms ++ p.inputs ++ p.goals
    Iterator.iterate("io_")(_ + "x_").find(pre => !entries.exists(_.text.contains(pre))).get

  def apply(p: Problem, goal: Annotated[Formula], proof: MembershipProof, file: String): String = proof match {
    case r: Refutation => unconstrained(p, goal, r, file)
    case c: CredulousProof => constrained(p, goal, Left(c), file)
    case s: SkepticalProof => constrained(p, goal, Right(s), file)
  }

  def unconstrained(p: Problem, goal: Annotated[Formula], proof: Refutation, file: String): String = {
    val out = Vector.newBuilder[String]
    val label = s"$file#${goal.name}"
    out += s"% SZS output start Refutation for $label"
    val gateNeeded = proof.steps(proof.root).split.input
    val needed = mutable.Set.empty[Int]
    val todo = mutable.Stack(proof.root)
    if gateNeeded then todo.push(proof.witness)
    while todo.nonEmpty do
      val i = todo.pop()
      if needed.add(i) then proof.steps(i).parents.foreach(todo.push)
    val sources = TSTPSources(p, goal, file)
    val used = needed.flatMap(i => proof.steps(i).source).toSet ++ Set(goal.name, p.logic.name)
    out ++= sources.declarations(used)
    out += s"tff(denial,negated_conjecture,~ (${goal.text}),inference(negate_conjecture,[status(cth)],[${sources.conjecture}]))."
    val prefix = freshPrefix(p)

    def selector(i: Int) = s"${prefix}s$i"

    val gate = prefix + "all_selected"
    for (atom, index) <- proof.atoms.zipWithIndex do
      out += s"% ${prefix}in_${index + 1} and ${prefix}out_${index + 1} represent $atom"
    for (norm, index) <- p.norms.zipWithIndex do
      out += s"% ${selector(index + 1)} selects ${norm.name}"
    if gateNeeded then
      val all = (1 to proof.selectors).map(selector).mkString(" & ")
      val rhs = if all.isEmpty then "$true" else all
      out += s"fof(gate_def,definition,($gate <=> ($rhs)),introduced(definition))."
    for i <- needed.toVector.sorted do
      val step = proof.steps(i)
      val s = step.split
      val tag = if s.input then "in" else "out"

      def signed(l: Int, atom: String) = (if l < 0 then "~ " else "") + atom

      val literals = Option.when(s.input)(gate).toVector ++
        s.guard.toVector.sorted.map(l => signed(l, selector(l.abs))) ++
        s.clause.toVector.sorted.map(l => signed(l, s"${prefix}${tag}_${l.abs}"))
      val clause = if literals.isEmpty then "$false" else literals.mkString(" | ")
      val parents = step.source match
        case Some(n) => Vector(sources.logic, if step.rule == Rule.DeniedGoal then "denial" else sources.source(step.rule, n))
        case None =>
          val ids = step.parents.map(j => s"c$j")
          if step.rule == Rule.Reuse || step.rule == Rule.Materialize then sources.logic +: ids else ids
      val status = if step.rule.isResolution then "[status(thm)]" else "[]"
      out += s"cnf(c$i,plain,($clause),inference(${step.rule.pretty},$status,[${parents.mkString(",")}]))."
    if gateNeeded then
      out += s"cnf(open_input,plain,~ $gate,inference(iotta_open_input,[status(thm)],[gate_def,c${proof.witness}]))."
      out += s"cnf(refutation,plain,$$false,inference(resolution,[status(thm)],[c${proof.root},open_input]))."
    out += s"% SZS output end Refutation for $label"
    out.result().mkString("\n")
  }

  def constrained(p: Problem, goal: Annotated[Formula], proof: Either[CredulousProof, SkepticalProof], file: String): String = {
    val lines = Vector.newBuilder[String]
    val label = s"$file#${goal.name}"
    val sources = TSTPSources(p, goal, file)
    val prefix = freshPrefix(p)

    def quote(s: String) = "'" + s.replace("\\", "\\\\").replace("'", "\\'") + "'"

    def atom(n: String) = quote(prefix + "atom_" + n)

    def list(xs: Iterable[String]) = xs.foldRight(prefix + "nil")((x, tail) => s"${prefix}cons($x,$tail)")

    def indices(xs: Set[Int]) = list(xs.toVector.sorted.map(i => s"${prefix}n$i"))

    def valuation(xs: Set[String]) = list(xs.toVector.sorted.map(atom))

    var count = 0

    def emit(form: String, rule: String, parents: Vector[String], cnf: Boolean = false): String =
      val id = s"d$count"
      count += 1
      val lang = if cnf then "cnf" else "fof"
      val status = if rule == "resolution" then "[status(thm)]" else "[]"
      lines += s"$lang($id,plain,($form),inference($rule,$status,[${parents.mkString(",")}]))."
      id

    lines += s"% SZS output start Refutation for $label"
    lines ++= sources.declarations
    val logic = sources.logic
    val context = Vector(logic, sources.conjecture)
    lines += s"fof(denial,negated_conjecture,~ ${prefix}member,inference(iotta_deny_membership,[],[${context.mkString(",")}]))."
    val certificates = mutable.Map.empty[Feasibility, String]

    def cert(c: Feasibility): String = certificates.getOrElseUpdate(c, {
      val models = list(c.omittedModels.map(valuation))
      val record = s"${prefix}feas(${indices(c.retained)},${indices(c.selected)},${valuation(c.output)},$models)"
      val premises = Vector(logic) ++ p.inputs.map(n => sources.input(n.name)) ++
        c.retained.toVector.sorted.map(i => sources.norm(p.norms(i - 1).name))
      emit(record, "iotta_feas", premises)
    })

    def terminal(r: Refutation, query: String): String =
      val needed = mutable.Set.empty[Int]
      val todo = mutable.Stack(r.root)
      while todo.nonEmpty do
        val i = todo.pop()
        if needed.add(i) then
          r.steps(i).parents.foreach(todo.push)
          r.steps(i).admissionWitness.foreach(todo.push)
      val ids = mutable.Map.empty[Int, String]

      def signed(l: Int, atom: String) = if l < 0 then s"${prefix}neg($atom)" else s"${prefix}pos($atom)"

      for i <- needed.toVector.sorted do
        val step = r.steps(i)
        val s = step.split
        val guard = list(s.guard.toVector.sorted.map(l => signed(l, s"${prefix}n${l.abs}")))
        val clause = list(s.clause.toVector.sorted.map(l => signed(l, atom(r.atoms(l.abs - 1)))))
        val side = if s.input then "input" else "output"
        val judgement = s"${prefix}indexed(${prefix}$query,${indices(step.support)},${prefix}$side,$guard,$clause)"
        val premises = step.source match
          case Some(_) if step.rule == Rule.DeniedGoal => if query == "conflict" then Vector(logic) else context
          case Some(n) => Vector(logic, sources.source(step.rule, n))
          case None => step.parents.map(ids)
        val witness = step.admissionWitness.map(ids)
        ids(i) = emit(judgement, step.rule.pretty, premises ++ witness)
      emit(s"${prefix}closed(${prefix}$query,${indices(r.support)})", "iotta_close", Vector(ids(r.root)))

    proof match
      case Left(c) =>
        val member = emit(prefix + "member", "iotta_cred", Vector(terminal(c.terminal, "goal"), cert(c.certificate)))
        emit("$false", "resolution", Vector(member, "denial"))
      case Right(s) =>
        val needed = mutable.Set.empty[Int]
        val todo = mutable.Stack(s.root)
        while todo.nonEmpty do
          val i = todo.pop()
          if needed.add(i) then s.steps(i).rule match
            case BooleanRule.Resolve(l, r, _) => todo.push(l); todo.push(r)
            case _ => ()
        val ids = mutable.Map.empty[Int, String]
        for i <- needed.toVector.sorted do
          val step = s.steps(i)
          val (rule, parents) = step.rule match
            case BooleanRule.Conflict(r) => ("iotta_conflict", Vector(terminal(r, "conflict"), "denial"))
            case BooleanRule.Deny(r) => ("iotta_deny", Vector(terminal(r, "goal"), "denial"))
            case BooleanRule.Extend(c, _) => ("iotta_extend", Vector(cert(c), "denial"))
            case BooleanRule.Resolve(l, r, _) => ("resolution", Vector(ids(l), ids(r)))
          val literals = step.clause.toVector.sorted.map(l => (if l < 0 then "~ " else "") + s"${prefix}u${l.abs}")
          ids(i) = emit(if literals.isEmpty then "$false" else literals.mkString(" | "), rule, parents, cnf = true)
        emit("$false", "iotta_skep", Vector(ids(s.root)))
    lines += s"% SZS output end Refutation for $label"
    lines.result().mkString("\n")
  }
}
