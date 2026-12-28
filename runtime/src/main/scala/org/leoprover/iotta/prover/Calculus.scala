package org.leoprover.iotta.prover

import leo.datastructures.Pretty
import org.leoprover.iotta.{Annotated, Formula, Literal, Logic, NormIndex, OutOperator, Theory}
import scala.collection.mutable

/** Number of selector atoms, one for each norm in the theory. */
type SelectorCount = Int

/** Signed norm index in the guard of a split clause. */
type SelectorLiteral = Int

/** Signed norm index in a Boolean clause over retained norms. */
type RetentionLiteral = Int

/** Signed literal selected from a clause or, for active splits, its guard. */
type Pivot = Int

/** Zero-based position in a split derivation. */
type StepIndex = Int

/** Zero-based position in a Boolean derivation. */
type BooleanStepIndex = Int

/** Source and inference rules for split clauses. */
enum Rule extends Pretty {
  case Head, DeniedBody, Input, DeniedGoal
  case Reuse, ThroughputInput, Materialize
  case OutResolution, InResolution, CaseResolution, SelectorResolution

  /** Whether this step resolves two complementary literals. */
  def isResolution: Boolean = this match {
    case OutResolution | InResolution | CaseResolution | SelectorResolution => true
    case Head | DeniedBody | Input | DeniedGoal | Rule.Reuse | ThroughputInput | Materialize => false
  }

  /** Inference name used in TSTP proofs. */
  override def pretty: String = this match {
    case Head => "iotta_head"
    case DeniedBody => "iotta_denied_body"
    case Input => "iotta_input"
    case DeniedGoal => "iotta_denied_goal"
    case Rule.Reuse => "iotta_reuse"
    case ThroughputInput => "iotta_throughput_input"
    case Materialize => "iotta_materialize"
    case OutResolution => "iotta_out_resolution"
    case InResolution => "iotta_in_resolution"
    case CaseResolution => "iotta_case_resolution"
    case SelectorResolution => "iotta_selector_resolution"
  }
}

/** Input and output literals belong to separate resolution domains. */
enum Side {
  case In, Out
}

/** A side-annotated pair of a selector guard and a propositional clause. */
case class Split(side: Side, guard: Set[SelectorLiteral], clause: Set[Literal]) {
  /** An empty propositional component enables resolution on the guard. */
  def active: Boolean = clause.isEmpty

  /** Both the selector guard and the propositional clause are empty. */
  def empty: Boolean = active && guard.isEmpty

  /** Whether the guard or clause contains a complementary pair. */
  def tautological: Boolean = guard.exists(i => guard(-i)) || clause.exists(i => clause(-i))

  /** Selection weight, counting each propositional literal twice. */
  def weight: Int = 2 * clause.size + guard.size

  /** Literals available as pivots in this split clause. */
  def pivots: Set[Pivot] = if (active) guard else clause
}

/** Reuse of an initial norm head on the input side. */
object Reuse {
  /** Preserve the head's guard and clause for out3 and out4. */
  def apply(head: Step, logic: Logic): Option[(Split, Rule)] = {
    Option.when(logic.operator.reuse && head.initialHead) {
      (head.split.copy(side = Side.In), Rule.Reuse)
    }
  }
}

/** Throughput reads directly from the CNF of the input. */
object Throughput {
  /** Copy an input source clause to the output, even when the clause is empty. */
  def apply(clause: Set[Literal], logic: Logic): Option[(Split, Rule)] = {
    Option.when(logic.throughput) {
      (Split(Side.Out, Set.empty, clause), Rule.ThroughputInput)
    }
  }
}

/** Materialization of a norm as an unguarded implication on the output side. */
object Materialization {
  /** Whether the search needs to enumerate pairs of body and head clauses. */
  def enabled(logic: Logic): Boolean = logic.operator.cases && logic.throughput

  /** Combine one initial denied-body clause with one initial head of the same norm. */
  def apply(deniedBody: Step, head: Step, logic: Logic): Option[(Split, Rule)] = {
    if (!enabled(logic) || !head.initialHead) return None
    val body = deniedBody.split
    if (deniedBody.rule != Rule.DeniedBody || deniedBody.parents.nonEmpty || body.side != Side.In) return None
    Option.when(deniedBody.source == head.source && body.guard == Set(-head.split.guard.head)) {
      (Split(Side.Out, Set.empty, body.clause ++ head.split.clause), Rule.Materialize)
    }
  }
}

/** Binary split resolution, independent of clause selection and set of support. */
object Resolution {
  /** Resolve on the signed pivot of the left premise if the operator admits the rule.
    * Active premises resolve on selectors across sides. Other premises must share a side.
    * Tautology deletion and redundancy checks belong to the search.
    */
  def apply(left: Split, right: Split, pivot: Pivot, operator: OutOperator): Option[(Split, Rule)] = {
    if (left.active != right.active || !left.pivots(pivot) || !right.pivots(-pivot)) return None
    if (left.active) {
      val guard = (left.guard - pivot) ++ (right.guard - (-pivot))
      Some((Split(Side.In, guard, Set.empty), Rule.SelectorResolution))
    } else if (left.side != right.side) {
      None
    } else {
      val guard = left.guard ++ right.guard
      val rule = left.side match {
        case Side.Out => Rule.OutResolution
        case Side.In if guard.count(_ > 0) <= 1 => Rule.InResolution
        case Side.In if operator.cases => Rule.CaseResolution
        case Side.In => return None
      }
      val clause = (left.clause - pivot) ++ (right.clause - (-pivot))
      Some((Split(left.side, guard, clause), rule))
    }
  }
}

/** A split clause with its premises or source and its SoS mark.
  * The norm index `support` is empty throughout unconstrained search.
  * An empty input split also records the output witness required for admission.
  */
case class Step(split: Split, rule: Rule, parents: Vector[StepIndex], source: Option[String], marked: Boolean,
                support: Set[NormIndex] = Set.empty, admissionWitness: Option[StepIndex] = None) {
  /** Only initial head occurrences qualify for reuse and materialization. */
  private[prover] def initialHead: Boolean = {
    rule == Rule.Head && source.nonEmpty && parents.isEmpty && split.side == Side.Out &&
      split.guard.size == 1 && split.guard.head < 0
  }
}

/** Binary resolution on Boolean clauses over norm retention. */
object BooleanResolution {
  /** Resolve on the signed pivot of the left premise if its complement occurs on the right. */
  def apply(left: Set[RetentionLiteral], right: Set[RetentionLiteral],
            pivot: RetentionLiteral): Option[Set[RetentionLiteral]] = {
    Option.when(left(pivot) && right(-pivot)) {
      (left - pivot) ++ (right - (-pivot))
    }
  }
}

/** Evidence for a clause in the Boolean refutation of a skeptical counterexample. */
enum BooleanRule {
  case Conflict(terminal: Refutation)
  case Deny(terminal: Refutation)
  case Extend(certificate: Feasibility, index: NormIndex)
  case Resolve(left: BooleanStepIndex, right: BooleanStepIndex, pivot: RetentionLiteral)
}

/** A clause over retention literals, its justification and its SoS mark. */
case class BooleanStep(clause: Set[RetentionLiteral], rule: BooleanRule, marked: Boolean)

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
      case step if step.rule == Rule.Head || step.rule == Rule.DeniedBody => step.split.guard.head.abs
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
                          certificate: Feasibility) extends MembershipProof

/** A Boolean refutation excluding every repair that could falsify the goal. */
case class SkepticalProof(theory: Theory, goal: Annotated[Formula], steps: Vector[BooleanStep],
                          root: BooleanStepIndex) extends MembershipProof {
  /** Indices of the Boolean root and its ancestors, once each in derivation order.
    * Each refutation cited by Conflict or Deny has its own step indices.
    */
  def reachableSteps: Vector[BooleanStepIndex] = reachableIndices(root) { i =>
    steps(i).rule match {
      case BooleanRule.Resolve(left, right, _) => List(left, right)
      case _ => Nil
    }
  }
}
