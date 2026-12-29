package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import scala.collection.mutable

/** Entry point for propositional I/O membership. Each call creates fresh search state. */
object Prover {
  /** Return a proof retaining the supplied theory and goal, or `None` if the goal is outside the output.
    * The goal may be supplied independently of the original NXF document.
    */
  def prove(theory: Theory, goal: Annotated[Formula], sos: Boolean = true): Option[MembershipProof] = {
    theory.logic.value.mode match {
      case OutputMode.Unconstrained =>
        val search = SplitSearch(theory, goal, sos, indexed = false)
        while (search.hasWork && !search.hasRefutation) search.advance()
        Option.when(search.hasRefutation)(UnconstrainedProof(theory, goal, search.takeRefutation()))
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
  // Emit at most one refutation per combined support.
  private val closed = mutable.Set.empty[Set[NormIndex]]
  // Without a witness, only unprocessed output clauses can still enable closure.
  private var pendingOutput = 0

  // Completed derivations in order of admission.
  private val refutations = mutable.Queue.empty[Refutation]

  seed()

  /** Whether a refutation awaits collection. */
  def hasRefutation: Boolean = refutations.nonEmpty

  /** Remove and return the oldest refutation when `hasRefutation` holds. */
  def takeRefutation(): Refutation = refutations.dequeue()

  private def premise(i: StepIndex): Premise = (i, steps(i))

  private def seed(): Unit = {
    for ((norm, j) <- theory.norms.zipWithIndex) seedNorm(norm, j + 1)
    for (in <- theory.inputs; input <- Input(in.value, converter)) {
      offer(Step.initial(input, in.name))
      // Even an empty input awaiting admission can supply a throughput clause.
      for (split <- Throughput(input, logic)) {
        offer(Step.throughput(split, in.name))
      }
    }
    for (clause <- DeniedGoal(query.value, converter)) offer(Step.initial(clause, query.name))
  }

  private def seedNorm(norm: Annotated[Norm], i: NormIndex): Unit = {
    val support = if (indexed) Set(i) else Set.empty[NormIndex]
    // Keep admitted norm clauses with their proof indices for reuse and materialization.
    def offerInitial(clause: InitialClause): Option[(StepIndex, InitialClause)] = {
      offer(Step.initial(clause, norm.name, support)).map(j => (j, clause))
    }

    val heads = Head(norm.value, i, converter).flatMap(offerInitial)
    val bodies = DeniedBody(norm.value, i, converter).flatMap(offerInitial)
    for ((h, head) <- heads; split <- Reuse(head, logic)) {
      offer(Step.derived(split, Reuse, Vector(premise(h))))
    }
    if (Materialization.enabled(logic)) {
      for ((b, body) <- bodies; (h, head) <- heads; split <- Materialization(body, head, logic)) {
        offer(Step.derived(split, Materialization, Vector(premise(b), premise(h))))
      }
    }
  }

  private def record(step: Step): StepIndex = {
    val i = steps.size
    steps :+= step
    i
  }

  private def enqueueRefutation(root: StepIndex): Unit = {
    refutations.enqueue(Refutation(steps, root, theory.norms.size, converter.atomNames))
  }

  private def admitEmptyInput(justification: Step, witness: StepIndex): Unit = {
    val step = Step.admit(justification, premise(witness))
    if (closed.add(step.support)) {
      val root = record(step)
      enqueueRefutation(root)
    }
  }

  private def registerEmptyInput(step: Step): Unit = {
    if (!justifications.contains(step.support)) {
      justifications(step.support) = step
      witnesses.values.foreach(admitEmptyInput(step, _))
    }
  }

  private def registerOutputWitness(i: StepIndex): Unit = {
    val step = steps(i)
    if (!witnesses.contains(step.support)) {
      witnesses(step.support) = i
      justifications.values.foreach(admitEmptyInput(_, i))
    }
    if (step.split.empty && closed.add(step.support)) enqueueRefutation(i)
  }

  private def weight(s: Split): Int = 2 * s.clause.size + s.guard.size

  /** On entering selector resolution, mark all-positive guards so the unmarked guards
    * are jointly satisfied by setting every selector to false. Selector resolvents
    * stay in the set of support regardless of their polarity.
    */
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
    if (s.outputWitness) registerOutputWitness(i)
    else if (s.side == Side.Out) pendingOutput += 1
    if (!s.empty) pending.enqueue(i, weight(s))
    Some(i)
  }

  /** Return the index of an inserted clause. Empty input clauses await admission separately. */
  private def offer(step: Step): Option[StepIndex] = {
    val s = step.split
    if (s.tautological) return None
    if (s.requiresWitness) {
      registerEmptyInput(step)
      None
    } else insert(step)
  }

  /** Whether another selection could contribute to a refutation. */
  def hasWork: Boolean = pending.nonEmpty && (witnesses.nonEmpty || pendingOutput > 0)

  /** Resolve one given clause with processed partners, then index it for later selections. */
  def advance(): Unit = {
    val i = pending.dequeue()
    val selected = steps(i).split
    if (!selected.active && selected.side == Side.Out) pendingOutput -= 1
    val domain = Option.unless(selected.active)(selected.side)
    val pivots = selected.pivots
    for (pivot <- pivots.toVector.sorted; bucket <- partners.get((domain, -pivot)); j <- bucket) {
      if (!sos || sosMarked(i) || sosMarked(j)) {
        Resolution(selected, steps(j).split, pivot, logic.operator).foreach { case (split, rule) =>
          offer(Step.derived(split, rule, Vector(premise(i), premise(j))))
        }
      }
    }
    for (pivot <- pivots) {
      partners.getOrElseUpdate((domain, pivot), mutable.ArrayBuffer.empty) += i
    }
  }
}
