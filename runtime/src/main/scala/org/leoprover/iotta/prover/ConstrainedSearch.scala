package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import scala.collection.mutable

/** Given-clause resolution over retention literals for skeptical membership. */
private class BooleanSearch(sos: Boolean) {
  // Boolean proof steps in derivation order.
  private var steps = Vector.empty[BooleanStep]
  // SoS membership is local to this Boolean search.
  private val sosMarked = mutable.BitSet.empty
  // Keep different SoS marks distinct during duplicate elimination.
  private val known = mutable.Set.empty[(BooleanClause, Boolean)]
  // Boolean weight is the number of retention literals.
  private val pending = SizeAgeQueue[BooleanStepIndex]()
  // Processed clauses indexed by their signed literals.
  private val partners = mutable.Map.empty[RetentionLiteral, mutable.ArrayBuffer[BooleanStepIndex]]

  // Snapshot at the first derivation of the empty clause.
  private var result = Option.empty[(Vector[BooleanStep], BooleanStepIndex)]

  /** The Boolean derivation and the index of its first empty clause, once found. */
  def refutation: Option[(Vector[BooleanStep], BooleanStepIndex)] = result

  /** Add a new non-tautological clause or record a completed refutation. */
  def offer(step: BooleanStep): Unit = {
    val clause = step.clause
    val marked = sos && (step.rule.isResolution || clause.forall(_ > 0))
    if (refutation.isEmpty && !clause.exists(i => clause(-i)) && known.add((clause, marked))) {
      val i = steps.size
      steps :+= step
      if (marked) sosMarked += i
      if (clause.isEmpty) result = Some((steps, i))
      else pending.enqueue(i, clause.size)
    }
  }

  /** Whether a Boolean clause awaits selection. */
  def hasWork: Boolean = pending.nonEmpty

  /** Resolve the selected Boolean clause with its processed partners. */
  def advance(): Unit = {
    val i = pending.dequeue()
    val step = steps(i)
    val left: BooleanPremise = (i, step)
    for (lit <- step.clause; bucket <- partners.get(-lit); j <- bucket) {
      if (!sos || sosMarked(i) || sosMarked(j)) {
        BooleanStep.resolve(left, (j, steps(j)), lit).foreach(offer)
      }
    }
    for (lit <- step.clause) partners.getOrElseUpdate(lit, mutable.ArrayBuffer.empty) += i
  }
}

/** Combines norm-indexed goal derivations with feasibility searches for one query. */
private class ConstrainedSearch(theory: Theory, goal: Annotated[Formula], sos: Boolean) {
  // Refutation supports determine which norm sets can establish the goal.
  private val query = SplitSearch(theory, goal, sos, indexed = true)
  // Rotate between the retained sets awaiting feasibility certificates.
  private val feasibility = FeasibilitySearch(theory)

  /** Find a goal derivation with a feasible support. */
  def credulous(): Option[CredulousProof] = {
    val refutations = mutable.Map.empty[Set[NormIndex], Refutation]
    while (query.hasRefutation || query.hasWork || feasibility.hasWork) {
      if (query.hasRefutation) {
        val refutation = query.takeRefutation()
        refutations(refutation.support) = refutation
        feasibility.schedule(refutation.support)
      } else if (query.hasWork) query.advance()
      if (feasibility.hasWork) {
        feasibility.advance() match {
          case Some(cert) => return Some(CredulousProof(theory, goal, refutations(cert.retained), cert))
          case None => ()
        }
      }
    }
    None
  }

  /** Refute the existence of a maximal feasible set failing to establish the goal. */
  def skeptical(constraints: Vector[Formula]): Option[SkepticalProof] = {
    val conjunction = constraints.reduceOption(Formula.And.apply).getOrElse(Formula.Const(true))
    val conflictGoal = Annotated(theory.logic.name, Formula.Not(conjunction))
    val conflict = SplitSearch(theory, conflictGoal, sos, indexed = true)
    val bool = BooleanSearch(sos)
    val all: Set[NormIndex] = (1 to theory.norms.size).toSet
    // The empty retained set has no Extend instance.
    val candidates = (all.size to 1 by -1).iterator.flatMap(size => all.subsets(size))

    def work(search: SplitSearch): Boolean = search.hasWork || search.hasRefutation

    def advance(search: SplitSearch, source: Refutation => BooleanStep): Unit = {
      if (search.hasRefutation) bool.offer(source(search.takeRefutation()))
      else if (search.hasWork) search.advance()
    }

    def extend(): Unit = {
      if (candidates.hasNext) feasibility.schedule(candidates.next())
      if (feasibility.hasWork) {
        for (cert <- feasibility.advance(); i <- cert.retained) {
          bool.offer(BooleanStep.extend(cert, i, all))
        }
      }
    }

    // Interleave the four finite searches to avoid exhausting any one of them first.
    def hasWork: Boolean = work(query) || work(conflict) || bool.hasWork || candidates.hasNext || feasibility.hasWork

    while (bool.refutation.isEmpty && hasWork) {
      advance(query, BooleanStep.deny)
      advance(conflict, BooleanStep.conflict)
      if (bool.refutation.isEmpty) extend()
      if (bool.refutation.isEmpty && bool.hasWork) bool.advance()
    }
    bool.refutation.map { case (steps, root) => SkepticalProof(theory, goal, steps, root) }
  }
}
