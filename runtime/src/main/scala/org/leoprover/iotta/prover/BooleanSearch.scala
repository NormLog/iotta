package org.leoprover.iotta.prover

import org.leoprover.iotta.SizeAgeQueue
import org.leoprover.iotta.calculus.*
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
