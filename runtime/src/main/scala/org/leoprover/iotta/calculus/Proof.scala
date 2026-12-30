package org.leoprover.iotta.calculus

import org.leoprover.iotta.{Annotated, Formula, NormIndex, Theory}
import scala.collection.mutable

/** Nonnegative number of selector atoms, one for each norm in the theory. */
type SelectorCount = Int

/** Zero-based position in a split derivation. */
type StepIndex = Int

/** Zero-based position in a Boolean derivation. */
type BooleanStepIndex = Int

/** A split premise paired with its position in the derivation. */
type Premise = (StepIndex, Step)

/** A Boolean premise paired with its position in the derivation. */
type BooleanPremise = (BooleanStepIndex, BooleanStep)

/** A split clause with its rule, source declaration or earlier premises, and norm support.
  * Unconstrained derivations leave the support empty. An empty input split clause may
  * await admission. Once recorded in a derivation, it cites an earlier output witness.
  */
case class Step(split: Split, rule: SplitRule, parents: Vector[StepIndex], source: Option[String],
                support: Set[NormIndex] = Set.empty, admissionWitness: Option[StepIndex] = None)

/** Record split conclusions with their sources, premises and norm supports. */
object Step {
  /** Cite the source declaration. Indexed norm clauses carry the singleton support of their norm. */
  def initial(clause: InitialClause, source: String, support: Set[NormIndex] = Set.empty): Step = {
    Step(clause.split, clause.rule, Vector.empty, Some(source), support)
  }

  /** Cite the input declaration directly, even if its empty input clause awaits admission. */
  def throughput(split: Split, source: String): Step = {
    Step(split, Throughput, Vector.empty, Some(source))
  }

  /** Preserve premise order and inherit the union of the premise supports. */
  def derived(split: Split, rule: SplitRule, premises: Vector[Premise]): Step = {
    val support = premises.foldLeft(Set.empty[NormIndex]) {
      case (used, (_, step)) => used ++ step.support
    }
    Step(split, rule, premises.map(_._1), None, support)
  }

  /** Admit a pending empty input split clause with an output witness and include its norm support.
    * @throws IllegalArgumentException if the input is ineligible or already admitted,
    *                                  or the witness is not an active output split clause.
    */
  def admit(justification: Step, witness: Premise): Step = {
    val (i, output) = witness
    require(justification.split.requiresWitness, "Admission requires an empty input split clause")
    require(justification.admissionWitness.isEmpty, "The input step has already been admitted")
    require(output.split.outputWitness, "The witness must be an active output split clause")
    justification.copy(support = justification.support ++ output.support, admissionWitness = Some(i))
  }
}

/** Evidence for one inference over retention literals. */
sealed trait BooleanInference(val rule: BooleanRule)

/** The premises recorded for each Boolean rule. */
object BooleanInference {
  /** The indexed derivation of the conflict. */
  final case class ByConflict(refutation: Refutation) extends BooleanInference(Conflict)

  /** The indexed derivation of the goal. */
  final case class ByDeny(refutation: Refutation) extends BooleanInference(Deny)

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
  def conflict(refutation: Refutation): BooleanStep = {
    new BooleanStep(Conflict(refutation.support), ByConflict(refutation))
  }

  /** Cite a goal derivation to exclude supersets of its support. */
  def deny(refutation: Refutation): BooleanStep = {
    new BooleanStep(Deny(refutation.support), ByDeny(refutation))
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

/** A split derivation of a goal or conflict, with symbol tables for replay.
  * `steps` contains all steps recorded up to closure. Only the indices in `reachableSteps`
  * contribute to the derivation of `root`.
  */
case class Refutation(steps: Vector[Step], root: StepIndex, selectors: SelectorCount, atoms: Vector[String]) {
  /** An empty output root witnesses itself. An empty input root cites its admission witness. */
  def witness: StepIndex = steps(root).admissionWitness.getOrElse(root)

  /** Norm support carried by the root. Always empty in unconstrained derivations. */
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

/** Evidence that the goal belongs to the output of the theory.
  * The output mode determines whether the evidence is a split refutation, a refutation
  * with a feasibility certificate, or a Boolean refutation over retained norms.
  */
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

/** A Boolean refutation excluding every repair that could falsify the goal.
  * `steps` contains all recorded Boolean steps. `reachableSteps` identifies those used to derive `root`.
  */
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
