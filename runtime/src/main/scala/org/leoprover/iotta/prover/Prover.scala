package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import scala.collection.mutable

/** Entry point for propositional I/O membership. Each call creates fresh search state. */
object Prover {
  /** Return evidence for the goal under the theory's output mode, or None after saturation.
    * The goal may be supplied independently of the original NXF document.
    */
  def prove(theory: Theory, goal: Annotated[Formula], sos: Boolean = true): Option[MembershipProof] = {
    theory.logic.value.mode match {
      case OutputMode.Unconstrained =>
        val search = SplitSearch(theory, goal.value, goal.name, sos, indexed = false)
        while (search.hasWork && search.terminals.isEmpty) search.advance()
        search.terminals.headOption
      case OutputMode.Credulous(_) => Constrained(theory, goal, sos).credulous()
      case OutputMode.Skeptical(constraints) => Constrained(theory, goal, sos).skeptical(constraints)
    }
  }
}

/** Given-clause search for a goal or conflict, optionally tracking norm supports. */
private class SplitSearch(theory: Theory, query: Formula, querySource: String, sos: Boolean, indexed: Boolean) {
  // Share atom identifiers across all premises and the query.
  private val converter = Clausification()
  private val logic = theory.logic.value
  // Derivations refer to earlier steps by position.
  private var steps = Vector.empty[Step]
  // A known subset of the support makes another split with the same mark redundant.
  private val known = mutable.Map.empty[(Split, Boolean), mutable.ArrayBuffer[Set[NormIndex]]]
  // Insertion order supplies the oldest clause on every fifth selection.
  private val pending = mutable.LinkedHashSet.empty[StepIndex]
  private var selections = 0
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
    for (in <- theory.inputs; clause <- converter.toCNF(in.value, neg = false)) {
      offer(Split(Side.In, Set.empty, clause), Rule.Input, source = Some(in.name))
      if (logic.throughput) {
        offer(Split(Side.Out, Set.empty, clause), Rule.ThroughputInput, source = Some(in.name))
      }
    }
    for (clause <- converter.toCNF(query, neg = true)) {
      offer(Split(Side.Out, Set.empty, clause), Rule.DeniedGoal, source = Some(querySource))
    }
  }

  private def seedNorm(norm: Annotated[(Formula, Formula)], i: NormIndex): Unit = {
    val support = if (indexed) Set(i) else Set.empty[NormIndex]
    val (body, head) = norm.value

    def sources(f: Formula, side: Side): Vector[StepIndex] = {
      val input = side == Side.In
      val guard = Set(if (input) i else -i)
      val rule = if (input) Rule.DeniedBody else Rule.Head
      converter.toCNF(f, neg = input).toVector.flatMap { clause =>
        offer(Split(side, guard, clause), rule, source = Some(norm.name), support = support)
      }
    }

    val heads = sources(head, Side.Out)
    val bodies = sources(body, Side.In)
    if (logic.operator.reuse) {
      for (h <- heads) {
        offer(steps(h).split.copy(side = Side.In), Rule.Reuse, Vector(h), support = support)
      }
    }
    if (logic.operator.cases && logic.throughput) {
      for (b <- bodies; h <- heads) {
        val material = steps(b).split.clause ++ steps(h).split.clause
        offer(Split(Side.Out, Set.empty, material), Rule.Materialize, Vector(b, h), support = support)
      }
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
    if (step.split.guard.isEmpty && closed.add(step.support)) terminal(i, i)
  }

  private def marked(s: Split, rule: Rule): Boolean = {
    if (!sos) false
    else if (rule == Rule.SelectorResolution) true
    else if (s.active) s.guard.forall(_ > 0)
    else rule == Rule.DeniedGoal || rule.isResolution || s.clause.forall(_ > 0)
  }

  private def insert(step: Step): Option[StepIndex] = {
    val s = step.split
    val supports = known.getOrElseUpdate((s, step.marked), mutable.ArrayBuffer.empty)
    if (supports.exists(_.subsetOf(step.support))) return None
    supports += step.support
    val i = record(step)
    if (s.side == Side.Out) {
      if (s.active) registerOutput(i) else pendingOutput += 1
    }
    if (s.pivots.nonEmpty) pending += i
    Some(i)
  }

  private def offer(s: Split, rule: Rule, parents: Vector[StepIndex] = Vector.empty,
                    source: Option[String] = None, support: Set[NormIndex] = Set.empty): Option[StepIndex] = {
    if (s.guard.exists(i => s.guard(-i)) || s.clause.exists(i => s.clause(-i))) return None
    val step = Step(s, rule, parents, source, marked(s, rule), support)
    if (s.side == Side.In && s.active && s.guard.isEmpty) {
      registerInput(step)
      None
    } else insert(step)
  }

  private def select(): StepIndex = {
    selections += 1
    val i = if (selections % 5 == 0) pending.head else pending.minBy { j =>
      val s = steps(j).split
      (2 * s.clause.size + s.guard.size, j)
    }
    pending -= i
    val selected = steps(i).split
    if (!selected.active && selected.side == Side.Out) pendingOutput -= 1
    i
  }

  /** Whether another selection could contribute to a terminal derivation. */
  def hasWork: Boolean = pending.nonEmpty && (witnesses.nonEmpty || pendingOutput > 0)

  /** Resolve one given clause with processed partners, then index it for later selections. */
  def advance(): Unit = {
    val i = select()
    val selected = steps(i)
    val domain = Option.unless(selected.split.active)(selected.split.side)
    val pivots = selected.split.pivots
    for (pivot <- pivots.toVector.sorted; bucket <- partners.get((domain, -pivot)); j <- bucket) {
      val other = steps(j)
      if (!sos || selected.marked || other.marked) {
        Resolution(selected.split, other.split, pivot, logic.operator).foreach { case (split, rule) =>
          offer(split, rule, Vector(i, j), support = selected.support ++ other.support)
        }
      }
    }
    for (pivot <- pivots) {
      partners.getOrElseUpdate((domain, pivot), mutable.ArrayBuffer.empty) += i
    }
  }
}
