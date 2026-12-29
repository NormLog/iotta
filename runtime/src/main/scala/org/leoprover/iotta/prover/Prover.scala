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
        while (search.hasWork && !search.hasTerminal) search.advance()
        Option.when(search.hasTerminal)(UnconstrainedProof(theory, goal, search.takeTerminal()))
      case OutputMode.Credulous(_) => ConstrainedSearch(theory, goal, sos).credulous()
      case OutputMode.Skeptical(constraints) => ConstrainedSearch(theory, goal, sos).skeptical(constraints)
    }
  }
}

/** Redundancy checks for norm-indexed split resolution. */
private object SplitSearch {
  /** Insert a support if it is minimal, removing its strict supersets from the index. */
  def addMinimalSupport(supports: mutable.ArrayBuffer[Set[NormIndex]], candidate: Set[NormIndex]): Boolean = {
    if (supports.exists(_.subsetOf(candidate))) return false
    supports.filterInPlace(existing => !candidate.subsetOf(existing))
    supports += candidate
    true
  }
}

/** Given-clause search for a goal or conflict, optionally tracking norm supports. */
private class SplitSearch(theory: Theory, query: Annotated[Formula], sos: Boolean, indexed: Boolean) {
  // Share atom identifiers across all premises and the query.
  private val converter = Clausification()
  private val logic = theory.logic.value
  // Derivations refer to earlier steps by position.
  private var steps = Vector.empty[Step]
  // SoS membership of recorded clauses, indexed by their position in this search.
  private val sosMarked = mutable.BitSet.empty
  // Only minimal supports are indexed. Earlier derivations keep their step indices.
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

  // Completed derivations in order of admission.
  private val terminals = mutable.Queue.empty[Refutation]

  seed()

  /** Whether a completed derivation awaits collection. */
  def hasTerminal: Boolean = terminals.nonEmpty

  /** Remove and return the oldest completed derivation when `hasTerminal` holds. */
  def takeTerminal(): Refutation = terminals.dequeue()

  private def seed(): Unit = {
    for ((norm, j) <- theory.norms.zipWithIndex) seedNorm(norm, j + 1)
    for (in <- theory.inputs; input <- Input(in.value, converter)) {
      offerInitial(input, in.name)
      // Even an empty input awaiting admission can supply a throughput clause.
      for (split <- Throughput(input, logic)) {
        offer(Step(split, Throughput, Vector.empty, Some(in.name)))
      }
    }
    DeniedGoal(query.value, converter).foreach(offerInitial(_, query.name))
  }

  private def seedNorm(norm: Annotated[Norm], i: NormIndex): Unit = {
    val support = if (indexed) Set(i) else Set.empty[NormIndex]
    val heads = Head(norm.value, i, converter).flatMap(offerInitial(_, norm.name, support))
    val bodies = DeniedBody(norm.value, i, converter).flatMap(offerInitial(_, norm.name, support))
    for ((h, head) <- heads; split <- Reuse(head, logic)) {
      offerDerived(split, Reuse, Vector(h))
    }
    if (Materialization.enabled(logic)) {
      for ((b, body) <- bodies; (h, head) <- heads; split <- Materialization(body, head, logic)) {
        offerDerived(split, Materialization, Vector(b, h))
      }
    }
  }

  /** Keep each admitted source with its proof index for subsequent source rules. */
  private def offerInitial(clause: InitialClause, name: String,
                           support: Set[NormIndex] = Set.empty): Option[(StepIndex, InitialClause)] = {
    val step = Step(clause.split, clause.rule, Vector.empty, Some(name), support)
    offer(step).map(i => (i, clause))
  }

  /** A derived split inherits the norm supports of its premises. */
  private def offerDerived(split: Split, rule: SplitRule, parents: Vector[StepIndex]): Unit = {
    val support = if (indexed) {
      parents.foldLeft(Set.empty[NormIndex])((used, i) => used ++ steps(i).support)
    } else Set.empty[NormIndex]
    offer(Step(split, rule, parents, None, support))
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

  private def weight(s: Split): Int = 2 * s.clause.size + s.guard.size

  private def mark(s: Split, rule: SplitRule): Boolean = {
    if (!sos) false
    else if (rule == SelectorResolution) true
    else if (s.active) s.guard.forall(_ > 0)
    else rule == DeniedGoal || rule.isResolution || s.clause.forall(_ > 0)
  }

  private def insert(step: Step): Option[StepIndex] = {
    val s = step.split
    val marked = mark(s, step.rule)
    val supports = known.getOrElseUpdate((s, marked), mutable.ArrayBuffer.empty)
    if (!SplitSearch.addMinimalSupport(supports, step.support)) return None
    val i = record(step)
    if (marked) sosMarked += i
    if (s.side == Side.Out) {
      if (s.active) registerOutput(i) else pendingOutput += 1
    }
    if (!s.empty) pending.enqueue(i, weight(s))
    Some(i)
  }

  /** Return the proof index if the candidate is admitted for further inferences. */
  private def offer(step: Step): Option[StepIndex] = {
    val s = step.split
    if (s.tautological) return None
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
    if (!selected.split.active && selected.split.side == Side.Out) pendingOutput -= 1
    val domain = Option.unless(selected.split.active)(selected.split.side)
    val pivots = selected.split.pivots
    for (pivot <- pivots.toVector.sorted; bucket <- partners.get((domain, -pivot)); j <- bucket) {
      if (!sos || sosMarked(i) || sosMarked(j)) {
        Resolution(selected.split, steps(j).split, pivot, logic.operator).foreach { case (split, rule) =>
          offerDerived(split, rule, Vector(i, j))
        }
      }
    }
    for (pivot <- pivots) {
      partners.getOrElseUpdate((domain, pivot), mutable.ArrayBuffer.empty) += i
    }
  }
}
