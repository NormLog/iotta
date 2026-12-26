package net.aurelee.iotta

import scala.collection.mutable

/** Indexed judgements and certificates are first-order records; the repair clauses
  * themselves are ordinary propositional clauses over the retention atoms. */
private object ConstrainedTstp:
  def render(p: Problem, goal: Annotated[Formula], proof: Either[CredulousProof, SkepticalProof], file: String): String =
    val lines = Vector.newBuilder[String]
    val label = s"$file#${goal.name}"
    val sources = ProofSources(p, goal, file)
    val prefix = sources.prefix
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
        ids(i) = emit(judgement, Tstp.ruleName(step.rule), premises ++ witness)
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
