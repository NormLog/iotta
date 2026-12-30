package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.calculus.FeasibilityCertificate
import scala.collection.mutable

/** Interleaves feasibility checks for several retained norm sets. */
private[prover] final class FeasibilitySearch(theory: Theory) {
  // Each queue entry stores the retained norms and their remaining selections.
  private val pending = mutable.Queue.empty[(Set[NormIndex], Iterator[Set[NormIndex]])]

  /** Consider larger selections first, including the empty selection last. */
  def schedule(retained: Set[NormIndex]): Unit = {
    val selections = (retained.size to 0 by -1).iterator.flatMap(size => retained.subsets(size))
    pending.enqueue((retained, selections))
  }

  /** Whether any retained set still has an unchecked selection. */
  def hasWork: Boolean = pending.nonEmpty

  /** Check one selection and requeue the search if more alternatives remain. */
  def advance(): Option[FeasibilityCertificate] = {
    val (retained, selections) = pending.dequeue()
    val result = checkSelection(retained, selections.next())
    if (result.isEmpty && selections.hasNext) pending.enqueue((retained, selections))
    result
  }

  private def checkSelection(retained: Set[NormIndex], selected: Set[NormIndex]): Option[FeasibilityCertificate] = {
    val conditions = FeasibilityCertificate.conditions(theory, retained, selected).iterator
    val valuations = Vector.newBuilder[Set[String]]
    while (conditions.hasNext) {
      ModelFinder.find(conditions.next()) match {
        case Some(valuation) => valuations += valuation
        case None => return None
      }
    }
    val models = valuations.result()
    Some(FeasibilityCertificate(retained, selected, models.head, models.tail))
  }
}

/** Search for a feasibility certificate for a single retained norm set. */
object FeasibilitySearch {
  /** Search for a [[org.leoprover.iotta.calculus.FeasibilityCertificate FeasibilityCertificate]]
    * for the retained norm indices.
    * Return `None` if no selection of heads admits the required valuations.
    * @throws IllegalArgumentException if a retained index is outside the range `1 to theory.norms.size`.
    */
  def find(theory: Theory, retained: Set[NormIndex]): Option[FeasibilityCertificate] = {
    retained.foreach { i =>
      require(i >= 1 && i <= theory.norms.size,
        s"Invalid retained norm index $i (one-based indexing, norm count ${theory.norms.size})")
    }
    val search = FeasibilitySearch(theory)
    search.schedule(retained)
    var result = Option.empty[FeasibilityCertificate]
    while (search.hasWork && result.isEmpty) result = search.advance()
    result
  }
}
