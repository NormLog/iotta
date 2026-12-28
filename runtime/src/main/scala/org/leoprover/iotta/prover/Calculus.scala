package org.leoprover.iotta.prover

import leo.datastructures.Pretty
import org.leoprover.iotta.{Annotated, Clausification, Formula, Literal, Logic, Norm, NormIndex, OutOperator, Theory}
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

/** A split inference premise paired with its position in the derivation. */
type Premise = (StepIndex, Step)

/** Zero-based position in a Boolean derivation. */
type BooleanStepIndex = Int

/** A calculus rule with its TSTP inference name and resolution status. */
sealed trait Rule(override val pretty: String, val isResolution: Boolean = false) extends Pretty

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

/** Source rules produce unmarked steps using the atom numbering of the current search. */
sealed trait InitialRule extends Rule {
  /** Attach the declaration name and optional norm support to each clause of a CNF. */
  protected final def initial(name: String, side: Side, guard: Set[SelectorLiteral],
                              clauses: Set[Set[Literal]], support: Set[NormIndex] = Set.empty): Vector[Step] = {
    clauses.iterator.map { clause =>
      Step(Split(side, guard, clause), this, Vector.empty, Some(name), marked = false, support = support)
    }.toVector
  }
}

/** Initial output clauses of a norm head. */
object Head extends Rule("iotta_head") with InitialRule {
  /** Guard each clause of the head by the negative selector of the norm. */
  def apply(norm: Annotated[Norm], i: NormIndex, cnf: Clausification, indexed: Boolean = false): Vector[Step] = {
    initial(norm.name, Side.Out, Set(-i), cnf.toCNF(norm.value.head, neg = false), if (indexed) Set(i) else Set.empty)
  }
}

/** Initial input clauses of a negated norm body. */
object DeniedBody extends Rule("iotta_denied_body") with InitialRule {
  /** Guard each clause of the negated body by the positive selector of the norm. */
  def apply(norm: Annotated[Norm], i: NormIndex, cnf: Clausification, indexed: Boolean = false): Vector[Step] = {
    initial(norm.name, Side.In, Set(i), cnf.toCNF(norm.value.body, neg = true), if (indexed) Set(i) else Set.empty)
  }
}

/** Initial clauses of an input declaration. */
object Input extends Rule("iotta_input") with InitialRule {
  /** Return the unguarded input clauses, including any empty clause. */
  def apply(input: Annotated[Formula], cnf: Clausification): Vector[Step] = {
    initial(input.name, Side.In, Set.empty, cnf.toCNF(input.value, neg = false))
  }
}

/** Initial clauses of a negated query. */
object DeniedGoal extends Rule("iotta_denied_goal") with InitialRule {
  /** Return the unguarded output clauses of the negated goal or conflict query. */
  def apply(goal: Annotated[Formula], cnf: Clausification): Vector[Step] = {
    initial(goal.name, Side.Out, Set.empty, cnf.toCNF(goal.value, neg = true))
  }
}

/** Reuse of an initial norm head on the input side. */
object Reuse extends Rule("iotta_reuse") {
  /** Copy an initial head to the input side for out3 and out4, preserving its guard and support. */
  def apply(head: Premise, logic: Logic): Option[Step] = {
    val (i, step) = head
    Option.when(logic.operator.reuse && step.initialHead) {
      Step(step.split.copy(side = Side.In), this, Vector(i), None, marked = false, support = step.support)
    }
  }
}

/** Throughput reads directly from the CNF of the input. */
object Throughput extends Rule("iotta_throughput_input") {
  /** Cite the input declaration directly, even when its empty clause is awaiting admission. */
  def apply(input: Step, logic: Logic): Option[Step] = {
    if (!logic.throughput || input.rule != Input || input.source.isEmpty || input.parents.nonEmpty) return None
    Option.when(input.split.side == Side.In && input.split.guard.isEmpty) {
      Step(input.split.copy(side = Side.Out), this, Vector.empty, input.source, marked = false)
    }
  }
}

/** Materialization of a norm as an unguarded implication on the output side. */
object Materialization extends Rule("iotta_materialize") {
  /** Whether the search needs to enumerate pairs of body and head clauses. */
  def enabled(logic: Logic): Boolean = logic.operator.cases && logic.throughput

  /** Combine one initial denied-body clause with one initial head of the same norm. */
  def apply(deniedBody: Premise, head: Premise, logic: Logic): Option[Step] = {
    val (b, bodyStep) = deniedBody
    val (h, headStep) = head
    if (!enabled(logic) || !headStep.initialHead) return None
    val body = bodyStep.split
    if (bodyStep.rule != DeniedBody || bodyStep.parents.nonEmpty || body.side != Side.In) return None
    Option.when(bodyStep.source == headStep.source && body.guard == Set(-headStep.split.guard.head)) {
      val split = Split(Side.Out, Set.empty, body.clause ++ headStep.split.clause)
      Step(split, this, Vector(b, h), None, marked = false, support = bodyStep.support ++ headStep.support)
    }
  }
}

/** Propositional resolution between output clauses. */
object OutResolution extends Rule("iotta_out_resolution", isResolution = true)

/** Input resolution with at most one positive selector in the resulting guard. */
object InResolution extends Rule("iotta_in_resolution", isResolution = true)

/** Input resolution with multiple positive selectors, available in out2 and out4. */
object CaseResolution extends Rule("iotta_case_resolution", isResolution = true)

/** Resolution on guards of active split clauses. */
object SelectorResolution extends Rule("iotta_selector_resolution", isResolution = true)

/** Binary resolution. For split clauses, select the applicable rule from the two premises. */
object Resolution extends Rule("resolution", isResolution = true) {
  /** Resolve on the signed pivot of the left premise if the operator admits the rule.
    * Active premises resolve on selectors across sides. Other premises must share a side.
    * Tautology deletion and redundancy checks belong to the search.
    */
  def apply(left: Premise, right: Premise, pivot: Pivot, operator: OutOperator): Option[Step] = {
    val (i, first) = left
    val (j, second) = right
    val a = first.split
    val b = second.split

    def conclusion(split: Split, rule: Rule): Step = {
      Step(split, rule, Vector(i, j), None, marked = false, support = first.support ++ second.support)
    }

    if (a.active != b.active || !a.pivots(pivot) || !b.pivots(-pivot)) return None
    if (a.active) {
      val guard = (a.guard - pivot) ++ (b.guard - (-pivot))
      Some(conclusion(Split(Side.In, guard, Set.empty), SelectorResolution))
    } else if (a.side != b.side) {
      None
    } else {
      val guard = a.guard ++ b.guard
      val rule = a.side match {
        case Side.Out => OutResolution
        case Side.In if guard.count(_ > 0) <= 1 => InResolution
        case Side.In if operator.cases => CaseResolution
        case Side.In => return None
      }
      val clause = (a.clause - pivot) ++ (b.clause - (-pivot))
      Some(conclusion(Split(a.side, guard, clause), rule))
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
    rule == Head && source.nonEmpty && parents.isEmpty && split.side == Side.Out &&
      split.guard.size == 1 && split.guard.head < 0
  }
}

/** Evidence for one application of a Boolean rule. */
sealed trait BooleanInference(val rule: Rule)

/** Exclude retained sets containing a conflict. */
object Conflict extends Rule("iotta_conflict")

/** The indexed derivation of the conflict. */
case class Conflict(terminal: Refutation) extends BooleanInference(Conflict)

/** Exclude retained sets that establish the conjecture. */
object Deny extends Rule("iotta_deny")

/** The indexed derivation of the goal. */
case class Deny(terminal: Refutation) extends BooleanInference(Deny)

/** Require maximality of the retained set. */
object Extend extends Rule("iotta_extend")

/** The feasible extension and the retained norm used in this instance. */
case class Extend(certificate: FeasibilityCertificate, index: NormIndex) extends BooleanInference(Extend)

/** Binary resolution on Boolean clauses over norm retention. */
object BooleanResolution extends Rule(Resolution.pretty, isResolution = true) {
  /** Resolve on the signed pivot of the left premise if its complement occurs on the right. */
  def apply(left: Set[RetentionLiteral], right: Set[RetentionLiteral],
            pivot: RetentionLiteral): Option[Set[RetentionLiteral]] = {
    Option.when(left(pivot) && right(-pivot)) {
      (left - pivot) ++ (right - (-pivot))
    }
  }
}

/** The two Boolean premises and the signed pivot in the left premise. */
case class BooleanResolution(left: BooleanStepIndex, right: BooleanStepIndex,
                             pivot: RetentionLiteral) extends BooleanInference(BooleanResolution)

/** A clause over retention literals, its justification and its SoS mark. */
case class BooleanStep(clause: Set[RetentionLiteral], inference: BooleanInference, marked: Boolean) {
  /** The rule that produced this clause. */
  def rule: Rule = inference.rule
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
      case BooleanResolution(left, right, _) => List(left, right)
      case _ => Nil
    }
  }
}
