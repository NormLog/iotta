package org.leoprover.iotta.prover

import org.leoprover.iotta.*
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

  private def model(fs: Vector[Formula]): Option[Set[String]] = {
    val converter = Clausification()
    val clauses = fs.iterator.flatMap(converter.toCNF(_, neg = false)).toSet

    def search(rest: Set[Set[Literal]], positive: Set[AtomId]): Option[Set[AtomId]] = {
      if (rest.isEmpty) return Some(positive)
      if (rest.contains(Set.empty[Literal])) return None
      val shortest = rest.minBy(_.size)
      val lit = shortest.head

      def assign(l: Literal): Option[Set[AtomId]] = {
        val remaining = rest.collect { case c if !c(l) => c - (-l) }
        search(remaining, if (l > 0) positive + l else positive)
      }

      val first = assign(lit)
      if (shortest.size == 1) first else first.orElse(assign(-lit))
    }

    search(clauses, Set.empty).map(converter.decodeValuation)
  }

  private def checkSelection(retained: Set[NormIndex], selected: Set[NormIndex]): Option[FeasibilityCertificate] = {
    val valuations = Vector.newBuilder[Set[String]]
    val ok = FeasibilityCertificate.conditions(theory, retained, selected).forall { fs =>
      model(fs).exists { valuation =>
        valuations += valuation
        true
      }
    }
    Option.when(ok) {
      val vs = valuations.result()
      FeasibilityCertificate(retained, selected, vs.head, vs.tail)
    }
  }
}
