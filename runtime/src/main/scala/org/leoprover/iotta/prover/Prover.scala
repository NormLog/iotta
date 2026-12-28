package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import scala.collection.mutable

/** Entry point for propositional I/O membership. Each call creates fresh search state. */
object Prover {
  /** Return a proof retaining the supplied theory and goal, or None after saturation.
    * The goal may be supplied independently of the original NXF document.
    */
  def prove(theory: Theory, goal: Annotated[Formula], sos: Boolean = true): Option[MembershipProof] = {
    theory.logic.value.mode match {
      case OutputMode.Unconstrained =>
        val search = SplitSearch(theory, goal, sos, indexed = false)
        while (search.hasWork && search.terminals.isEmpty) search.advance()
        search.terminals.headOption.map(UnconstrainedProof(theory, goal, _))
      case OutputMode.Credulous(_) => Constrained(theory, goal, sos).credulous()
      case OutputMode.Skeptical(constraints) => Constrained(theory, goal, sos).skeptical(constraints)
    }
  }
}

/** Given-clause search for a goal or conflict, optionally tracking norm supports. */
private class SplitSearch(theory: Theory, query: Annotated[Formula], sos: Boolean, indexed: Boolean) {
  // Share atom identifiers across all premises and the query.
  private val converter = Clausification()
  private val logic = theory.logic.value
  // Derivations refer to earlier steps by position.
  private var steps = Vector.empty[Step]
  // A known subset of the support makes another split with the same mark redundant.
  private val known = mutable.Map.empty[(Split, Boolean), mutable.ArrayBuffer[Set[NormIndex]]]
  // Split weights count propositional literals twice and selectors once.
  private val pending = SizeAgeQueue[StepIndex]()
  // None denotes the selector domain shared by active splits of both sides.
  private val partners = mutable.Map.empty[(Option[Side], Pivot), mutable.ArrayBuffer[StepIndex]]
  // Output witnesses and empty input derivations can arrive in either order.
  private val witnesses = mutable.Map.empty[Set[NormIndex], StepIndex]
  private val justifications = mutable.Map.empty[Set[NormIndex], Step]
  // Emit at most one terminal per combined support.
  private val closed = mutable.Set.empty[Set[NormIndex]]
  // Without a witness, only unprocessed output clauses can still enable closure.
  private var pendingOutput = 0

  /** Terminal derivations waiting for the caller to consume them. */
  val terminals = mutable.Queue.empty[Refutation]

  seed()

  private def seed(): Unit = {
    for ((norm, j) <- theory.norms.zipWithIndex) seedNorm(norm, j + 1)
    for (in <- theory.inputs; input <- Input(in, converter)) {
      offer(input)
      Throughput(input, logic).foreach(offer)
    }
    DeniedGoal(query, converter).foreach(offer)
  }

  private def seedNorm(norm: Annotated[Norm], i: NormIndex): Unit = {
    val heads = Head(norm, i, converter, indexed).flatMap(offer)
    val bodies = DeniedBody(norm, i, converter, indexed).flatMap(offer)
    for (head <- heads) Reuse(head, logic).foreach(offer)
    if (Materialization.enabled(logic)) {
      for (body <- bodies; head <- heads) Materialization(body, head, logic).foreach(offer)
    }
  }

  private def record(step: Step): StepIndex = {
    val i = steps.size
    steps :+= step
    i
  }

  private def terminal(root: StepIndex, witness: StepIndex): Unit = {
    terminals.enqueue(Refutation(steps, root, witness, theory.norms.size, converter.atomNames))
  }

  private def admit(justification: Step, witness: StepIndex): Unit = {
    val support = justification.support ++ steps(witness).support
    if (closed.add(support)) {
      val root = record(justification.copy(support = support, admissionWitness = Some(witness)))
      terminal(root, witness)
    }
  }

  private def registerInput(step: Step): Unit = {
    if (!justifications.contains(step.support)) {
      justifications(step.support) = step
      witnesses.values.foreach(admit(step, _))
    }
  }

  private def registerOutput(i: StepIndex): Unit = {
    val step = steps(i)
    if (!witnesses.contains(step.support)) {
      witnesses(step.support) = i
      justifications.values.foreach(admit(_, i))
    }
    if (step.split.empty && closed.add(step.support)) terminal(i, i)
  }

  private def marked(s: Split, rule: Rule): Boolean = {
    if (!sos) false
    else if (rule == SelectorResolution) true
    else if (s.active) s.guard.forall(_ > 0)
    else rule == DeniedGoal || rule.isResolution || s.clause.forall(_ > 0)
  }

  private def insert(step: Step): Option[Premise] = {
    val s = step.split
    val supports = known.getOrElseUpdate((s, step.marked), mutable.ArrayBuffer.empty)
    if (supports.exists(_.subsetOf(step.support))) return None
    supports += step.support
    val i = record(step)
    if (s.side == Side.Out) {
      if (s.active) registerOutput(i) else pendingOutput += 1
    }
    if (!s.empty) pending.enqueue(i, s.weight)
    Some((i, step))
  }

  /** Return the recorded premise if the candidate is admitted for further inferences. */
  private def offer(candidate: Step): Option[Premise] = {
    val s = candidate.split
    if (s.tautological) return None
    val step = if (marked(s, candidate.rule)) candidate.copy(marked = true) else candidate
    if (s.side == Side.In && s.empty) {
      registerInput(step)
      None
    } else insert(step)
  }

  /** Whether another selection could contribute to a terminal derivation. */
  def hasWork: Boolean = pending.nonEmpty && (witnesses.nonEmpty || pendingOutput > 0)

  /** Resolve one given clause with processed partners, then index it for later selections. */
  def advance(): Unit = {
    val i = pending.dequeue()
    val selected = steps(i)
    val left: Premise = (i, selected)
    if (!selected.split.active && selected.split.side == Side.Out) pendingOutput -= 1
    val domain = Option.unless(selected.split.active)(selected.split.side)
    val pivots = selected.split.pivots
    for (pivot <- pivots.toVector.sorted; bucket <- partners.get((domain, -pivot)); j <- bucket) {
      val other = steps(j)
      if (!sos || selected.marked || other.marked) {
        Resolution(left, (j, other), pivot, logic.operator).foreach(offer)
      }
    }
    for (pivot <- pivots) {
      partners.getOrElseUpdate((domain, pivot), mutable.ArrayBuffer.empty) += i
    }
  }
}
