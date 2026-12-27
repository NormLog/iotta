package org.leoprover.iotta.prover

import org.leoprover.iotta.*

import scala.collection.mutable

object Prover:
  /** The unconstrained API returns a single split refutation. */
  def prove(problem: Problem, goal: Annotated[Formula], sos: Boolean = true): Option[Refutation] =
    require(problem.logic.value.mode == OutputMode.Unconstrained, "Use Prover.decide for constrained output")
    val search = SplitSearch(problem, goal.value, goal.name, sos, indexed = false)
    while search.hasWork && search.terminals.isEmpty do search.advance()
    search.terminals.headOption

  /** Decide the declared output mode, retaining the evidence for a positive answer. */
  def decide(problem: Problem, goal: Annotated[Formula], sos: Boolean = true): Option[MembershipProof] =
    problem.logic.value.mode match
      case OutputMode.Unconstrained => prove(problem, goal, sos)
      case OutputMode.Credulous(_) => Constrained(problem, goal, sos).credulous()
      case OutputMode.Skeptical(constraints) => Constrained(problem, goal, sos).skeptical(constraints)

private class SplitSearch(p: Problem, query: Formula, querySource: String, sos: Boolean, indexed: Boolean):
  private val cnf = Clausification()
  private val empty = Set.empty[Int]
  private val logic = p.logic.value
  private var steps = Vector.empty[Step]
  private val known = mutable.Map.empty[(Split, Boolean), mutable.ArrayBuffer[Set[Int]]]
  private val pending = mutable.LinkedHashSet.empty[Int]
  private val partners = mutable.Map.empty[(Boolean, Boolean, Int), mutable.ArrayBuffer[Int]]
  private val witnesses = mutable.Map.empty[Set[Int], Int]
  private val justifications = mutable.Map.empty[Set[Int], Step]
  private val closed = mutable.Set.empty[Set[Int]]
  val terminals = mutable.Queue.empty[Refutation]
  private var selections = 0
  private var pendingOutput = 0

  private def record(step: Step): Int =
    val i = steps.size
    steps :+= step
    i

  private def admit(justification: Step, witness: Int): Unit =
    val step = justification.copy(support = justification.support ++ steps(witness).support, admissionWitness = Some(witness))
    if closed.add(step.support) then
      val root = record(step)
      terminals.enqueue(Refutation(steps, root, witness,
        p.norms.size, cnf.atomNames))

  private def offer(s: Split, rule: Rule, parents: Vector[Int], source: Option[String],
                    support: Set[Int]): Option[Int] =
    if s.guard.exists(i => s.guard(-i)) || s.clause.exists(i => s.clause(-i)) then return None
    val active = s.clause.isEmpty
    val marked = sos && (if rule == Rule.SelectorResolution then true
      else if active then s.guard.forall(_ > 0)
      else rule == Rule.DeniedGoal || rule.isResolution || s.clause.forall(_ > 0))
    val step = Step(s, rule, parents, source, marked, support)
    if active && s.input && s.guard.isEmpty then
      if !justifications.contains(support) then
        justifications(support) = step
        witnesses.values.foreach(admit(step, _))
      return None

    val supports = known.getOrElseUpdate((s, marked), mutable.ArrayBuffer.empty)
    if supports.exists(_.subsetOf(support)) then return None
    supports += support
    val i = record(step)
    if active && !s.input then
      if !witnesses.contains(support) then
        witnesses(support) = i
        justifications.values.foreach(admit(_, i))
      if s.guard.isEmpty && closed.add(support) then
        terminals.enqueue(Refutation(steps, i, i, p.norms.size, cnf.atomNames))
    if !active && !s.input then pendingOutput += 1
    if !active || s.guard.nonEmpty then pending += i
    Some(i)

  for (n, j) <- p.norms.zipWithIndex do
    val i = j + 1
    val support = if indexed then Set(i) else empty
    val (body, head) = n.value
    def sources(f: Formula, input: Boolean) =
      cnf.cnf(f, input).toVector.flatMap { c =>
        val s = Split(input, Set(if input then i else -i), c)
        offer(s, if input then Rule.DeniedBody else Rule.Head, Vector.empty, Some(n.name), support)
      }
    val heads = sources(head, false)
    val bodies = sources(body, true)
    if logic.operator.reuse then
      for h <- heads do offer(steps(h).split.copy(input = true), Rule.Reuse, Vector(h), None, support)
    if logic.operator.cases && logic.throughput then
      for b <- bodies; h <- heads do
        val material = steps(b).split.clause ++ steps(h).split.clause
        offer(Split(false, empty, material), Rule.Materialize, Vector(b, h), None, support)
  for in <- p.inputs; c <- cnf.cnf(in.value, false) do
    offer(Split(true, empty, c), Rule.Input, Vector.empty, Some(in.name), empty)
    if logic.throughput then offer(Split(false, empty, c), Rule.ThroughputInput, Vector.empty, Some(in.name), empty)
  for c <- cnf.cnf(query, true) do
    offer(Split(false, empty, c), Rule.DeniedGoal, Vector.empty, Some(querySource), empty)

  def hasWork: Boolean = pending.nonEmpty && (witnesses.nonEmpty || pendingOutput > 0)
  def advance(): Unit =
    selections += 1
    val i = if selections % 5 == 0 then pending.head else pending.minBy { j =>
      val s = steps(j).split
      (2 * s.clause.size + s.guard.size, j)
    }
    pending -= i
    val step = steps(i)
    val s = step.split
    val active = s.clause.isEmpty
    if !active && !s.input then pendingOutput -= 1
    val literals = if active then s.guard else s.clause
    def key(l: Int) = (active, !active && s.input, l)
    for lit <- literals.toVector.sorted; bucket <- partners.get(key(-lit)); j <- bucket do
      val other = steps(j)
      if !sos || step.marked || other.marked then
        val t = other.split
        val support = step.support ++ other.support
        if active then
          offer(Split(true, (s.guard - lit) ++ (t.guard - (-lit)), empty),
            Rule.SelectorResolution, Vector(i, j), None, support)
        else
          val guard = s.guard ++ t.guard
          val needsCase = s.input && guard.count(_ > 0) > 1
          if !needsCase || logic.operator.cases then
            val rule = if needsCase then Rule.CaseResolution else if s.input then Rule.InResolution else Rule.OutResolution
            offer(Split(s.input, guard, (s.clause - lit) ++ (t.clause - (-lit))), rule, Vector(i, j), None, support)
    for lit <- literals do partners.getOrElseUpdate(key(lit), mutable.ArrayBuffer.empty) += i
