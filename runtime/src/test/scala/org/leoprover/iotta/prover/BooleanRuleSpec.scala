package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.Formula.*
import org.scalatest.funsuite.AnyFunSuite

/** Checks Boolean conclusions, premise references and the interfaces of both searches. */
class BooleanRuleSpec extends AnyFunSuite {
  test("split and Boolean rules are distinct and search results are read-only") {
    assertTypeError("def invalid(step: Step) = step.copy(rule = Extend)")
    assertTypeError("val invalid: BooleanRule = SelectorResolution")
    assertTypeError("def invalid(search: BooleanSearch): Unit = { search.refutation = None }")
    assertTypeError("def invalid(search: SplitSearch): Unit = search.refutations.clear()")
    assertTypeError("def invalid(search: BooleanSearch, step: BooleanStep): Unit = search.offer(Set(1), step)")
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

  test("Boolean proof construction records the evidence for each raw conclusion") {
    val goal = Annotated("goal", And(Atom("p"), Atom("q")))
    val mode = OutputMode.Skeptical(Vector(Not(goal.value)))
    val logic = Annotated("logic", Logic(OutOperator.Out1, throughput = false, mode))
    val norms = Vector("p", "q", "r").map(name => Annotated(name, Norm(Const(true), Atom(name))))
    val theory = Theory(logic, norms, Vector.empty)
    val search = SplitSearch(theory, goal, sos = true, indexed = true)
    while (!search.hasRefutation && search.hasWork) search.advance()
    assert(search.hasRefutation)
    val refutation = search.takeRefutation()
    assert(!search.hasRefutation)
    assert(refutation.support == Set(1, 2))
    val conflict = BooleanStep.conflict(refutation)
    assert(conflict.clause == Set(-1, -2) && conflict.inference == BooleanInference.ByConflict(refutation))
    val deny = BooleanStep.deny(refutation)
    assert(deny.clause == Set(-1, -2) && deny.inference == BooleanInference.ByDeny(refutation))
    val certificate = FeasibilitySearch.find(theory, Set(1, 3)).get
    val extend = BooleanStep.extend(certificate, 1, Set(1, 2, 3))
    assert(extend.clause == Set(1, 2) && extend.inference == BooleanInference.ByExtend(certificate, 1))

    val left: BooleanPremise = (2, deny)
    val right: BooleanPremise = (5, extend)
    assert(BooleanStep.resolve(left, right, 1).isEmpty)
    val result = BooleanStep.resolve(left, right, -1).get
    assert(result.inference == BooleanInference.ByResolution(2, 5, -1))
    // Tautology deletion belongs to the search.
    assert(result.clause == Set(-2, 2))
  }
}
