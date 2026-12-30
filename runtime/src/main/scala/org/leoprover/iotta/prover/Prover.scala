/** Proof search for unconstrained, credulous and skeptical output. */
package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.calculus.{MembershipProof, UnconstrainedProof}

/** Entry point for propositional I/O membership. Each call creates fresh search state. */
object Prover {
  /** Return a [[org.leoprover.iotta.calculus.MembershipProof MembershipProof]] for the supplied theory
    * and goal, or `None` if the goal is outside the output.
    * The goal may be supplied independently of the original NXF document.
    * @param sos Whether to use set-of-support search. Defaults to `true`.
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
