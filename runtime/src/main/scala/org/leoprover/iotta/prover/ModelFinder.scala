package org.leoprover.iotta.prover

import org.leoprover.iotta.{AtomId, Clausification, Formula, Literal}

/** Propositional model search by branching on a literal of a shortest clause. */
private[prover] object ModelFinder {
  /** Return the true atoms of a satisfying valuation, or None if the formulas are inconsistent.
    * All atoms outside the returned set are false.
    */
  def find(formulas: Iterable[Formula]): Option[Set[String]] = {
    val converter = Clausification()
    val clauses = formulas.iterator.flatMap(converter.toCNF(_, neg = false)).toSet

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
}
