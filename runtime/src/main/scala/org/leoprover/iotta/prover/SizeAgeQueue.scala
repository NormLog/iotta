package org.leoprover.iotta.prover

import scala.collection.mutable

/** Pending clauses for one search. Four minimum-weight selections alternate with one oldest selection. */
private[prover] final class SizeAgeQueue[Index: Ordering] {
  // Both indices refer to the same entries. Earlier proof steps break ties on weight.
  private val byAge = mutable.LinkedHashSet.empty[(Int, Index)]
  private val byWeight = mutable.TreeSet.empty[(Int, Index)]
  // Position in this search's five-selection cycle.
  private var position = 0

  /** Add a new clause in derivation order, with its fixed selection weight. */
  def enqueue(index: Index, weight: Int): Unit = {
    val entry = (weight, index)
    byAge += entry
    byWeight += entry
  }

  /** Whether a clause awaits selection. */
  def nonEmpty: Boolean = byAge.nonEmpty

  /** Select the next clause and remove it from both indices. */
  def dequeue(): Index = {
    position = (position + 1) % 5
    val entry = if (position == 0) byAge.head else byWeight.head
    byAge -= entry
    byWeight -= entry
    entry._2
  }
}
