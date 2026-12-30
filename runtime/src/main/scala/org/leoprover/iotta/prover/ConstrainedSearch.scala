package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.calculus.{BooleanStep, CredulousProof, Refutation, SkepticalProof}
import scala.collection.mutable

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
