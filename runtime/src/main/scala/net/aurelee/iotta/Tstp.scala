package net.aurelee.iotta

import scala.collection.mutable

object Tstp:
  private[iotta] def ruleName(rule: Rule): String = rule match
    case Rule.Head => "iotta_head"
    case Rule.DeniedBody => "iotta_denied_body"
    case Rule.Input => "iotta_input"
    case Rule.DeniedGoal => "iotta_denied_goal"
    case Rule.Reuse => "iotta_reuse"
    case Rule.ThroughputInput => "iotta_throughput_input"
    case Rule.Materialize => "iotta_materialize"
    case Rule.OutResolution => "iotta_out_resolution"
    case Rule.InResolution => "iotta_in_resolution"
    case Rule.CaseResolution => "iotta_case_resolution"
    case Rule.SelectorResolution => "iotta_selector_resolution"

  def render(p: Problem, goal: Annotated[Formula], proof: MembershipProof, file: String): String = proof match
    case r: Refutation => render(p, goal, r, file)
    case c: CredulousProof => ConstrainedTstp.render(p, goal, Left(c), file)
    case s: SkepticalProof => ConstrainedTstp.render(p, goal, Right(s), file)

  def render(p: Problem, goal: Annotated[Formula], proof: Refutation, file: String): String =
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
    val sources = ProofSources(p, goal, file)
    val used = needed.flatMap(i => proof.steps(i).source).toSet ++ Set(goal.name, p.logic.name)
    out ++= sources.declarations(used)
    out += s"tff(denial,negated_conjecture,~ (${goal.text}),inference(negate_conjecture,[status(cth)],[${sources.conjecture}]))."
    val prefix = sources.prefix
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
      out += s"cnf(c$i,plain,($clause),inference(${Tstp.ruleName(step.rule)},$status,[${parents.mkString(",")}]))."
    if gateNeeded then
      out += s"cnf(open_input,plain,~ $gate,inference(iotta_open_input,[status(thm)],[gate_def,c${proof.witness}]))."
      out += s"cnf(refutation,plain,$$false,inference(resolution,[status(thm)],[c${proof.root},open_input]))."
    out += s"% SZS output end Refutation for $label"
    out.result().mkString("\n")
