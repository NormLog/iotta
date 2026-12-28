package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import scala.collection.mutable

/** Given-clause resolution over retention literals for skeptical membership. */
private class BooleanSearch(sos: Boolean) {
  // Boolean proof steps in derivation order.
  private var steps = Vector.empty[BooleanStep]
  // Keep different SoS marks distinct during duplicate elimination.
  private val known = mutable.Set.empty[(Set[RetentionLiteral], Boolean)]
  // Boolean weight is the number of retention literals.
  private val pending = SizeAgeQueue[BooleanStepIndex]()
  // Processed clauses indexed by their signed literals.
  private val partners = mutable.Map.empty[RetentionLiteral, mutable.ArrayBuffer[BooleanStepIndex]]

  /** The Boolean derivation and the index of its first empty clause. */
  var refutation = Option.empty[(Vector[BooleanStep], BooleanStepIndex)]

  /** Add a new non-tautological clause or record a completed refutation. */
  def offer(clause: Set[RetentionLiteral], inference: BooleanInference): Unit = {
    val marked = sos && (inference.rule.isResolution || clause.forall(_ > 0))
    if (refutation.isEmpty && !clause.exists(i => clause(-i)) && known.add((clause, marked))) {
      val i = steps.size
      steps :+= BooleanStep(clause, inference, marked)
      if (clause.isEmpty) refutation = Some((steps, i))
      else pending.enqueue(i, clause.size)
    }
  }

  /** Whether a Boolean clause awaits selection. */
  def hasWork: Boolean = pending.nonEmpty

  /** Resolve the selected Boolean clause with its processed partners. */
  def advance(): Unit = {
    val i = pending.dequeue()
    val step = steps(i)
    for (lit <- step.clause; bucket <- partners.get(-lit); j <- bucket) {
      val other = steps(j)
      if (!sos || step.marked || other.marked) {
        BooleanResolution(step.clause, other.clause, lit).foreach { clause =>
          offer(clause, BooleanResolution(i, j, lit))
        }
      }
    }
    for (lit <- step.clause) partners.getOrElseUpdate(lit, mutable.ArrayBuffer.empty) += i
  }
}

/** Combines norm-indexed goal derivations with feasibility searches for one query. */
private class Constrained(theory: Theory, goal: Annotated[Formula], sos: Boolean) {
  // Terminal supports determine which norm sets can establish the goal.
  private val query = SplitSearch(theory, goal, sos, indexed = true)
  // Rotate between the retained sets awaiting feasibility certificates.
  private val certificates = Feasibility.Searches(theory)

  /** Find a goal derivation with a feasible support. */
  def credulous(): Option[CredulousProof] = {
    val terminals = mutable.Map.empty[Set[NormIndex], Refutation]
    while (query.terminals.nonEmpty || query.hasWork || certificates.hasWork) {
      if (query.terminals.nonEmpty) {
        val terminal = query.terminals.dequeue()
        terminals(terminal.support) = terminal
        certificates.schedule(terminal.support)
      } else if (query.hasWork) query.advance()
      if (certificates.hasWork) {
        certificates.advance() match {
          case Some(cert) => return Some(CredulousProof(theory, goal, terminals(cert.retained), cert))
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

    def work(search: SplitSearch): Boolean = search.hasWork || search.terminals.nonEmpty

    def advance(search: SplitSearch, source: Refutation => BooleanInference): Unit = {
      if (search.terminals.nonEmpty) {
        val terminal = search.terminals.dequeue()
        bool.offer(terminal.support.map(-_), source(terminal))
      } else if (search.hasWork) search.advance()
    }

    def extend(): Unit = {
      if (candidates.hasNext) certificates.schedule(candidates.next())
      if (certificates.hasWork) {
        for (cert <- certificates.advance(); i <- cert.retained) {
          bool.offer((all -- cert.retained) + i, Extend(cert, i))
        }
      }
    }

    // Interleave the four finite searches to avoid exhausting any one of them first.
    def hasWork: Boolean = work(query) || work(conflict) || bool.hasWork || candidates.hasNext || certificates.hasWork

    while (bool.refutation.isEmpty && hasWork) {
      advance(query, Deny.apply)
      advance(conflict, Conflict.apply)
      if (bool.refutation.isEmpty) extend()
      if (bool.refutation.isEmpty && bool.hasWork) bool.advance()
    }
    bool.refutation.map { case (steps, root) => SkepticalProof(theory, goal, steps, root) }
  }
}
