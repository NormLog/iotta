package org.leoprover.iotta

import scala.collection.mutable

/** Select a minimum-weight entry four times, then the oldest remaining entry.
  * The index ordering breaks weight ties. Age follows insertion order.
  */
private[iotta] final class SizeAgeQueue[Index: Ordering] {
  // Both orderings contain the same (weight, index) pairs.
  private val byAge = mutable.LinkedHashSet.empty[(Int, Index)]
  private val byWeight = mutable.TreeSet.empty[(Int, Index)]
  // The selection cycle continues across periods when the queue is empty.
  private var position = 0

  /** Add an entry with its fixed selection weight. */
  def enqueue(index: Index, weight: Int): Unit = {
    val entry = (weight, index)
    byAge += entry
    byWeight += entry
  }

  /** Whether any entries await selection. */
  def nonEmpty: Boolean = byAge.nonEmpty

  /** Remove the next entry and return its index. Requires a nonempty queue. */
  def dequeue(): Index = {
    position = (position + 1) % 5
    val entry = if (position == 0) byAge.head else byWeight.head
    byAge -= entry
    byWeight -= entry
    entry._2
  }
}
