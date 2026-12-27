package org.leoprover.iotta.prover

import org.leoprover.iotta.prover.SplitSearch
import org.leoprover.iotta.*

import scala.collection.mutable

private class BooleanSearch(sos: Boolean):
  private var steps = Vector.empty[BooleanStep]
  private val known = mutable.Set.empty[(Set[Int], Boolean)]
  private val pending = mutable.Queue.empty[Int]
  private val partners = mutable.Map.empty[Int, mutable.ArrayBuffer[Int]]
  var proof = Option.empty[SkepticalProof]

  def offer(clause: Set[Int], rule: BooleanRule): Unit =
    val marked = sos && (rule.isInstanceOf[BooleanRule.Resolve] || clause.forall(_ > 0))
    if proof.isEmpty && !clause.exists(i => clause(-i)) && known.add((clause, marked)) then
      val i = steps.size
      steps :+= BooleanStep(clause, rule, marked)
      if clause.isEmpty then proof = Some(SkepticalProof(steps, i)) else pending.enqueue(i)

  def hasWork: Boolean = pending.nonEmpty
  def advance(): Unit =
    val i = pending.dequeue()
    val step = steps(i)
    for lit <- step.clause; bucket <- partners.get(-lit); j <- bucket do
      val other = steps(j)
      if !sos || step.marked || other.marked then
        offer((step.clause - lit) ++ (other.clause - (-lit)), BooleanRule.Resolve(i, j, lit))
    for lit <- step.clause do partners.getOrElseUpdate(lit, mutable.ArrayBuffer.empty) += i

private class Constrained(p: Problem, goal: Annotated[Formula], sos: Boolean):
  private val query = SplitSearch(p, goal.value, goal.name, sos, indexed = true)
  private val certificates = Feasibility.Searches(p)

  def credulous(): Option[CredulousProof] =
    val terminals = mutable.Map.empty[Set[Int], Refutation]
    while query.terminals.nonEmpty || query.hasWork || certificates.hasWork do
      if query.terminals.nonEmpty then
        val terminal = query.terminals.dequeue()
        terminals(terminal.support) = terminal
        certificates.schedule(terminal.support)
      else if query.hasWork then query.advance()
      if certificates.hasWork then
        certificates.advance() match
          case Some(cert) => return Some(CredulousProof(terminals(cert.retained), cert))
          case None => ()
    None

  def skeptical(constraints: Vector[Formula]): Option[SkepticalProof] =
    val conjunction = constraints.reduceOption(Formula.And.apply).getOrElse(Formula.Const(true))
    val conflict = SplitSearch(p, Formula.Not(conjunction), p.logic.name, sos, indexed = true)
    val bool = BooleanSearch(sos)
    val all = (1 to p.norms.size).toSet
    val candidates = (all.size to 1 by -1).iterator.flatMap(size => all.subsets(size))
    def work(search: SplitSearch) = search.hasWork || search.terminals.nonEmpty
    def advance(search: SplitSearch, source: Refutation => BooleanRule): Unit =
      if search.terminals.nonEmpty then
        val terminal = search.terminals.dequeue()
        bool.offer(terminal.support.map(-_), source(terminal))
      else if search.hasWork then search.advance()

    // Round-robin across finite tasks. The empty retained set has no Extend instance.
    while bool.proof.isEmpty && (work(query) || work(conflict) || bool.hasWork || candidates.hasNext || certificates.hasWork) do
      advance(query, BooleanRule.Deny.apply)
      advance(conflict, BooleanRule.Conflict.apply)
      if bool.proof.isEmpty && candidates.hasNext then
        certificates.schedule(candidates.next())
      if bool.proof.isEmpty && certificates.hasWork then
        for cert <- certificates.advance(); i <- cert.retained do
          bool.offer((all -- cert.retained) + i, BooleanRule.Extend(cert, i))
      if bool.proof.isEmpty && bool.hasWork then bool.advance()
    bool.proof
