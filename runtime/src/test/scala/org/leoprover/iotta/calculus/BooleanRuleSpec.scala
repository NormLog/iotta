package org.leoprover.iotta.calculus

import org.scalatest.funsuite.AnyFunSuite

/** Checks Boolean inference rules and the types of their proof steps. */
class BooleanRuleSpec extends AnyFunSuite {
  test("split and Boolean rules are distinct and proof steps carry no search marks") {
    assertTypeError("def invalid(step: Step) = step.copy(rule = Extend)")
    assertTypeError("val invalid: BooleanRule = SelectorResolution")
    assertTypeError("def invalid(inference: BooleanInference) = BooleanStep(Set(1), inference)")
    assertTypeError("def invalid(step: Step) = step.sosMarked")
    assertTypeError("def invalid(step: BooleanStep) = step.sosMarked")
  }

  test("the Boolean calculus operates on norm sets and clauses alone") {
    val support = Set(1, 2)
    assert(Conflict(support) == Set(-1, -2))
    assert(Deny(support) == Set(-1, -2))
    assert(Conflict(Set.empty).isEmpty && Deny(Set.empty).isEmpty)
    assert(Extend(support, 1, Set(1, 2, 3)) == Set(1, 3))
    assert(Extend(support, 2, support) == Set(2))
    assert(BooleanResolution(Deny(support), Extend(support, 2, support), -2).contains(Set(-1)))
  }

  test("Boolean resolution checks the signed pivot and can derive the empty clause") {
    val left = Set(1, -2)
    val right = Set(2, 3)
    assert(BooleanResolution(left, right, -2).contains(Set(1, 3)))
    assert(BooleanResolution(right, left, 2).contains(Set(1, 3)))
    assert(BooleanResolution(left, right, 2).isEmpty)
    assert(BooleanResolution(left, right, 1).isEmpty)
    assert(BooleanResolution(Set(-1), Set(1), -1).contains(Set.empty))
  }
}
