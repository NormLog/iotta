package org.leoprover.iotta.calculus

import org.leoprover.iotta.*
import org.scalatest.funsuite.AnyFunSuite

/** Checks split clauses, structural rules and resolution on both sides. */
class SplitRuleSpec extends AnyFunSuite {
  test("propositional resolution requires complementary literals on the same side") {
    assertTypeError("val rule: SplitRule = Resolution")
    val body = Split(Side.In, Set(1), Set(4, 5))
    val input = Split(Side.In, Set.empty, Set(-4, 6))
    val head = Split(Side.Out, Set(-1), Set(4, 5))
    val goal = input.copy(side = Side.Out)
    val in = (Split(Side.In, Set(1), Set(5, 6)), InResolution)
    val out = (Split(Side.Out, Set(-1), Set(5, 6)), OutResolution)
    for (op <- OutOperator.values) {
      assert(Resolution(body, input, 4, op).contains(in))
      assert(Resolution(body, input, 5, op).isEmpty)
      assert(Resolution(body, goal, 4, op).isEmpty)
      assert(Resolution(head, goal, 4, op).contains(out))
    }
  }

  test("split properties distinguish the selector and propositional components") {
    val split = Split(Side.In, Set(1), Set(-1, 2))
    assert(!split.active && !split.empty && !split.tautological)
    assert(split.pivots == Set(-1, 2))
    assert(split.copy(guard = Set(1, -1)).tautological)
    assert(split.copy(clause = Set(2, -2)).tautological)
    val active = split.copy(clause = Set.empty)
    assert(active.active && !active.empty && active.pivots == Set(1))
    val empty = active.copy(guard = Set.empty)
    assert(empty.empty && empty.pivots.isEmpty && !empty.tautological)
  }

  test("only active outputs witness closure and only empty inputs require a witness") {
    val empty = Split(Side.In, Set.empty, Set.empty)
    val guarded = empty.copy(guard = Set(1))
    val unit = empty.copy(clause = Set(1))
    assert(empty.requiresWitness && !empty.outputWitness)
    for (s <- Seq(guarded, unit)) assert(!s.requiresWitness && !s.outputWitness)
    for (s <- Seq(empty, guarded, unit).map(_.copy(side = Side.Out))) {
      assert(!s.requiresWitness)
      assert(s.outputWitness == s.active)
    }
  }

  test("reuse copies only initial heads and preserves the selector") {
    val head = InitialClause(Split(Side.Out, Set(-1), Set(3)), Head)
    val expected = Split(Side.In, Set(-1), Set(3))
    for (op <- OutOperator.values) {
      val result = Reuse(head, Logic(op, throughput = false))
      if (op == OutOperator.Out3 || op == OutOperator.Out4) assert(result.contains(expected))
      else assert(result.isEmpty)
    }
    val logic = Logic(OutOperator.Out4, throughput = true)
    assert(Reuse(head.copy(rule = DeniedGoal), logic).isEmpty)
    assert(Reuse(head.copy(split = head.split.copy(side = Side.In)), logic).isEmpty)
    assert(Reuse(head.copy(split = head.split.copy(guard = Set(1))), logic).isEmpty)
    assertTypeError("def invalid(s: Split, logic: Logic) = Reuse(s, logic)")
    assertTypeError("def invalid(s: Split) = InitialClause(s, OutResolution)")
  }

  test("throughput reads input clauses directly, including the empty clause") {
    for (op <- OutOperator.values; clause <- Seq(Set.empty[Literal], Set(1, -2))) {
      val input = InitialClause(Split(Side.In, Set.empty, clause), Input)
      val expected = Split(Side.Out, Set.empty, clause)
      val logic = Logic(op, throughput = true)
      assert(Throughput(input, logic.copy(throughput = false)).isEmpty)
      assert(Throughput(input, logic).contains(expected))
      assert(Throughput(input.copy(rule = DeniedBody), logic).isEmpty)
      assert(Throughput(input.copy(split = input.split.copy(guard = Set(1))), logic).isEmpty)
      assert(Throughput(input.copy(split = input.split.copy(side = Side.Out)), logic).isEmpty)
    }
  }

  test("materialization requires initial sources of the same norm, Case and throughput") {
    val body = InitialClause(Split(Side.In, Set(1), Set(-2)), DeniedBody)
    val head = InitialClause(Split(Side.Out, Set(-1), Set(3)), Head)
    val expected = Split(Side.Out, Set.empty, Set(-2, 3))
    for (op <- OutOperator.values; through <- Seq(false, true)) {
      val result = Materialization(body, head, Logic(op, through))
      if (through && (op == OutOperator.Out2 || op == OutOperator.Out4)) assert(result.contains(expected))
      else assert(result.isEmpty)
    }
    val logic = Logic(OutOperator.Out2, throughput = true)
    val otherGuard = body.copy(split = body.split.copy(guard = Set(2)))
    assert(Materialization(otherGuard, head, logic).isEmpty)
    assert(Materialization(body.copy(rule = Input), head, logic).isEmpty)
    assert(Materialization(body, head.copy(rule = DeniedGoal), logic).isEmpty)
    assert(Materialization(body, head.copy(split = head.split.copy(guard = Set.empty)), logic).isEmpty)
  }

  test("only out2 and out4 admit multiple positive selectors by case resolution") {
    val left = Split(Side.In, Set(1), Set(3))
    val right = Split(Side.In, Set(2), Set(-3))
    val expected = (Split(Side.In, Set(1, 2), Set.empty), CaseResolution)
    for (op <- OutOperator.values) {
      val result = Resolution(left, right, 3, op)
      if (op == OutOperator.Out2 || op == OutOperator.Out4) {
        assert(result.contains(expected))
      } else assert(result.isEmpty)
    }
  }

  test("selector resolution joins active clauses across sides and rejects mixed domains") {
    val left = Split(Side.Out, Set(-1, -2), Set.empty)
    val right = Split(Side.In, Set(1), Set.empty)
    val expected = (Split(Side.In, Set(-2), Set.empty), SelectorResolution)
    assert(Resolution(left, right, -1, OutOperator.Out1).contains(expected))
    assert(Resolution(right, left, 1, OutOperator.Out1).contains(expected))
    val inactive = right.copy(clause = Set(1))
    assert(Resolution(left, inactive, -1, OutOperator.Out1).isEmpty)
  }
}
