package org.leoprover.iotta.prover

import org.leoprover.iotta.{Annotated, Formula, NormIndex, Theory}
import scala.collection.mutable

/** Nonnegative number of selector atoms, one for each norm in the theory. */
type SelectorCount = Int

/** Zero-based position in a split derivation. */
type StepIndex = Int

/** Zero-based position in a Boolean derivation. */
type BooleanStepIndex = Int

/** A Boolean premise paired with its position in the derivation. */
type BooleanPremise = (BooleanStepIndex, BooleanStep)

/** A split clause with its rule, source declaration or earlier premises, and norm support.
  * Unconstrained derivations leave the support empty. An empty input split also cites
  * the earlier output witness required for admission.
  */
case class Step(split: Split, rule: SplitRule, parents: Vector[StepIndex], source: Option[String],
                support: Set[NormIndex] = Set.empty, admissionWitness: Option[StepIndex] = None)

/** Evidence for one inference over retention literals. */
sealed trait BooleanInference(val rule: BooleanRule)

/** The premises recorded for each Boolean rule. */
object BooleanInference {
  /** The indexed derivation of the conflict. */
  final case class ByConflict(terminal: Refutation) extends BooleanInference(Conflict)

  /** The indexed derivation of the goal. */
  final case class ByDeny(terminal: Refutation) extends BooleanInference(Deny)

  /** The feasibility certificate and one norm retained by it. */
  final case class ByExtend(certificate: FeasibilityCertificate, index: NormIndex) extends BooleanInference(Extend)

  /** Two earlier Boolean premises and the signed pivot of the left premise. */
  final case class ByResolution(left: BooleanStepIndex, right: BooleanStepIndex, pivot: RetentionLiteral)
    extends BooleanInference(BooleanResolution)
}

/** A clause over retention literals and the evidence for its derivation. */
final case class BooleanStep private (clause: BooleanClause, inference: BooleanInference) {
  /** The rule that produced this clause. */
  def rule: BooleanRule = inference.rule
}

/** Record the conclusion of each Boolean rule together with its premises. */
object BooleanStep {
  import BooleanInference.*

  /** Cite a conflict derivation to exclude supersets of its support. */
  def conflict(terminal: Refutation): BooleanStep = {
    new BooleanStep(Conflict(terminal.support), ByConflict(terminal))
  }

  /** Cite a goal derivation to exclude supersets of its support. */
  def deny(terminal: Refutation): BooleanStep = {
    new BooleanStep(Deny(terminal.support), ByDeny(terminal))
  }

  /** Cite a certificate for a set containing the given norm in the theory's norm universe. */
  def extend(certificate: FeasibilityCertificate, index: NormIndex, universe: Set[NormIndex]): BooleanStep = {
    new BooleanStep(Extend(certificate.retained, index, universe), ByExtend(certificate, index))
  }

  /** Record the parent indices and the signed pivot if resolution is applicable. */
  def resolve(left: BooleanPremise, right: BooleanPremise, pivot: RetentionLiteral): Option[BooleanStep] = {
    val (i, first) = left
    val (j, second) = right
    BooleanResolution(first.clause, second.clause, pivot).map { clause =>
      new BooleanStep(clause, ByResolution(i, j, pivot))
    }
  }
}

/** Follow premises backwards, then restore the original derivation order. */
private def reachableIndices[Index: Ordering](root: Index)(premises: Index => Iterable[Index]): Vector[Index] = {
  val needed = mutable.Set.empty[Index]
  val todo = mutable.Stack(root)
  while (todo.nonEmpty) {
    val i = todo.pop()
    if (needed.add(i)) premises(i).foreach(todo.push)
  }
  needed.toVector.sorted
}

/** A split derivation of a goal or conflict, with the output witness and symbol tables for replay. */
case class Refutation(steps: Vector[Step], root: StepIndex, witness: StepIndex, selectors: SelectorCount,
                      atoms: Vector[String]) {
  /** Norm index carried by the root in indexed search. Always empty in unconstrained search. */
  def support: Set[NormIndex] = steps(root).support

  /** One-based indices of the norm sources used to derive the root, including its admission witness.
    * Applies to both indexed and unconstrained derivations.
    */
  def usedNorms: Set[NormIndex] = {
    // The singleton guard contains -i for a head and +i for a denied body.
    reachableSteps.iterator.map(steps).collect {
      case step if step.rule == Head || step.rule == DeniedBody => step.split.guard.head.abs
    }.toSet
  }

  /** Indices of the root and its ancestors, including admission witnesses, once each in derivation order. */
  def reachableSteps: Vector[StepIndex] = reachableIndices(root) { i =>
    val step = steps(i)
    step.parents ++ step.admissionWitness
  }
}

/** Evidence that the goal belongs to the output of the theory. */
sealed trait MembershipProof {
  /** The theory supplied to the prover, including its output mode. */
  def theory: Theory

  /** The original annotated conjecture, even if the derivation never uses its denial. */
  def goal: Annotated[Formula]
}

/** A goal derivation establishing unconstrained membership. */
case class UnconstrainedProof(theory: Theory, goal: Annotated[Formula], derivation: Refutation) extends MembershipProof

/** A goal derivation whose supporting norms have a feasibility certificate. */
case class CredulousProof(theory: Theory, goal: Annotated[Formula], derivation: Refutation,
                          certificate: FeasibilityCertificate) extends MembershipProof

/** A Boolean refutation excluding every repair that could falsify the goal. */
case class SkepticalProof(theory: Theory, goal: Annotated[Formula], steps: Vector[BooleanStep],
                          root: BooleanStepIndex) extends MembershipProof {
  /** Indices of the Boolean root and its ancestors, once each in derivation order.
    * Each refutation cited by Conflict or Deny has its own step indices.
    */
  def reachableSteps: Vector[BooleanStepIndex] = reachableIndices(root) { i =>
    steps(i).inference match {
      case BooleanInference.ByResolution(left, right, _) => List(left, right)
      case _ => Nil
    }
  }
}
