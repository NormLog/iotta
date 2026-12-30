/** Split and Boolean inference rules, derivations and feasibility certificates. */
package org.leoprover.iotta.calculus

import leo.datastructures.Pretty
import org.leoprover.iotta.{Clausification, Formula, Literal, Logic, Norm, NormIndex, OutOperator}

/** A nonzero signed norm index in a guard. Its absolute value must identify a norm in the theory. */
type SelectorLiteral = Int

/** A nonzero signed retention literal. Its absolute value must identify a norm in the theory. */
type RetentionLiteral = Int

/** Nonzero signed literal from the left premise's clause or, for active splits, its guard. */
type Pivot = Int

/** A disjunction of signed retention literals. The empty clause denotes falsity. */
type BooleanClause = Set[RetentionLiteral]

/** A calculus rule whose pretty representation is its TSTP inference name. */
sealed trait Rule extends Pretty {
  /** Whether the rule is a resolution inference. */
  def isResolution: Boolean
}

/** A rule that produces a split clause. */
sealed trait SplitRule(override val pretty: String, override val isResolution: Boolean = false) extends Rule

/** A rule that produces a clause over norm retention literals. */
sealed trait BooleanRule(override val pretty: String, override val isResolution: Boolean = false) extends Rule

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

  /** Every active output split clause witnesses an output derivation. */
  def outputWitness: Boolean = side == Side.Out && active

  /** An empty input split clause closes a derivation only with an output witness. */
  def requiresWitness: Boolean = side == Side.In && empty

  /** Whether the guard or clause contains a complementary pair. */
  def tautological: Boolean = guard.exists(i => guard(-i)) || clause.exists(i => clause(-i))

  /** Literals available as pivots in this split clause. */
  def pivots: Set[Pivot] = if (active) guard else clause
}

/** An initial split clause with its source rule. A norm's selector identifies the norm. */
case class InitialClause(split: Split, rule: InitialRule) {
  /** An initial head has a single negative selector on the output side. */
  private[calculus] def isHead: Boolean = {
    rule == Head && split.side == Side.Out && split.guard.size == 1 && split.guard.head < 0
  }
}

/** Source rules use a common atom numbering for all initial clauses of a query. */
sealed trait InitialRule extends SplitRule {
  /** Attach the side, guard and source rule to each clause of a CNF. */
  protected final def initial(side: Side, guard: Set[SelectorLiteral],
                              clauses: Set[Set[Literal]]): Vector[InitialClause] = {
    clauses.iterator.map(c => InitialClause(Split(side, guard, c), this)).toVector
  }
}

/** Initial output clauses of a norm head. */
object Head extends SplitRule("iotta_head") with InitialRule {
  /** Guard each clause of the head by the negative selector of the norm.
    * @param i One-based position of this norm in the theory.
    */
  def apply(norm: Norm, i: NormIndex, cnf: Clausification): Vector[InitialClause] = {
    initial(Side.Out, Set(-i), cnf.toCNF(norm.head, neg = false))
  }
}

/** Initial input clauses of a negated norm body. */
object DeniedBody extends SplitRule("iotta_denied_body") with InitialRule {
  /** Guard each clause of the negated body by the positive selector of the norm.
    * @param i One-based position of this norm in the theory.
    */
  def apply(norm: Norm, i: NormIndex, cnf: Clausification): Vector[InitialClause] = {
    initial(Side.In, Set(i), cnf.toCNF(norm.body, neg = true))
  }
}

/** Initial clauses of an input formula. */
object Input extends SplitRule("iotta_input") with InitialRule {
  /** Return the unguarded input clauses, including any empty clause. */
  def apply(input: Formula, cnf: Clausification): Vector[InitialClause] = {
    initial(Side.In, Set.empty, cnf.toCNF(input, neg = false))
  }
}

/** Initial clauses of a negated query. */
object DeniedGoal extends SplitRule("iotta_denied_goal") with InitialRule {
  /** Return the unguarded output clauses of the negated goal or conflict query. */
  def apply(goal: Formula, cnf: Clausification): Vector[InitialClause] = {
    initial(Side.Out, Set.empty, cnf.toCNF(goal, neg = true))
  }
}

/** Reuse of an initial norm head on the input side. */
object Reuse extends SplitRule("iotta_reuse") {
  /** Copy an initial head to the input side for out3 and out4, preserving its guard. */
  def apply(head: InitialClause, logic: Logic): Option[Split] = {
    Option.when(logic.operator.reuse && head.isHead)(head.split.copy(side = Side.In))
  }
}

/** Throughput reads directly from the CNF of the input. */
object Throughput extends SplitRule("iotta_throughput_input") {
  /** Copy an initial input clause to the output side, including the empty clause. */
  def apply(input: InitialClause, logic: Logic): Option[Split] = {
    val s = input.split
    Option.when(logic.throughput && input.rule == Input && s.side == Side.In && s.guard.isEmpty) {
      s.copy(side = Side.Out)
    }
  }
}

/** Materialization of a norm as an unguarded implication on the output side. */
object Materialization extends SplitRule("iotta_materialize") {
  /** Materialization applies to out2 and out4 with throughput. */
  def enabled(logic: Logic): Boolean = logic.operator.cases && logic.throughput

  /** Match an initial denied body and head by their complementary singleton guards. */
  def apply(deniedBody: InitialClause, head: InitialClause, logic: Logic): Option[Split] = {
    if (!enabled(logic) || !head.isHead) return None
    val body = deniedBody.split
    if (deniedBody.rule != DeniedBody || body.side != Side.In) return None
    Option.when(body.guard == Set(-head.split.guard.head)) {
      Split(Side.Out, Set.empty, body.clause ++ head.split.clause)
    }
  }
}

/** Propositional resolution between output clauses. */
object OutResolution extends SplitRule("iotta_out_resolution", isResolution = true)

/** Input resolution with at most one positive selector in the resulting guard. */
object InResolution extends SplitRule("iotta_in_resolution", isResolution = true)

/** Input resolution with multiple positive selectors, available in out2 and out4. */
object CaseResolution extends SplitRule("iotta_case_resolution", isResolution = true)

/** Resolution on guards of active split clauses. */
object SelectorResolution extends SplitRule("iotta_selector_resolution", isResolution = true)

/** Select and apply the applicable split resolution rule. */
object Resolution {
  /** Return the resolvent and its rule for a nonzero signed pivot of the left premise.
    * Active premises resolve on selectors across sides. Other premises must share a side.
    */
  def apply(left: Split, right: Split, pivot: Pivot, operator: OutOperator): Option[(Split, SplitRule)] = {
    if (left.active != right.active || !left.pivots(pivot) || !right.pivots(-pivot)) return None
    if (left.active) {
      val guard = (left.guard - pivot) ++ (right.guard - (-pivot))
      Some((Split(Side.In, guard, Set.empty), SelectorResolution))
    } else if (left.side != right.side) {
      None
    } else {
      val guard = left.guard ++ right.guard
      val rule = left.side match {
        case Side.Out => OutResolution
        case Side.In if guard.count(_ > 0) <= 1 => InResolution
        case Side.In if operator.cases => CaseResolution
        case Side.In => return None
      }
      val clause = (left.clause - pivot) ++ (right.clause - (-pivot))
      Some((Split(left.side, guard, clause), rule))
    }
  }
}

/** Exclude retained sets containing a conflict. */
object Conflict extends BooleanRule("iotta_conflict") {
  /** Negate the retention literals of a conflict support. */
  def apply(support: Set[NormIndex]): BooleanClause = support.map(-_)
}

/** Exclude retained sets that establish the conjecture. */
object Deny extends BooleanRule("iotta_deny") {
  /** Negate the retention literals of a goal support. */
  def apply(support: Set[NormIndex]): BooleanClause = support.map(-_)
}

/** Require maximality of the retained set. */
object Extend extends BooleanRule("iotta_extend") {
  /** Exclude subsets of a feasible set that omit the given norm.
    * @param retained A certified feasible set of norm indices.
    * @param index A one-based norm index in `retained`.
    * @param universe All norm indices of the theory, from one to the number of norms.
    */
  def apply(retained: Set[NormIndex], index: NormIndex, universe: Set[NormIndex]): BooleanClause = {
    (universe -- retained) + index
  }
}

/** Binary resolution on Boolean clauses over norm retention. */
object BooleanResolution extends BooleanRule("resolution", isResolution = true) {
  /** Resolve on the nonzero signed pivot of the left clause if its complement occurs on the right. */
  def apply(left: BooleanClause, right: BooleanClause, pivot: RetentionLiteral): Option[BooleanClause] = {
    Option.when(left(pivot) && right(-pivot)) {
      (left - pivot) ++ (right - (-pivot))
    }
  }
}
