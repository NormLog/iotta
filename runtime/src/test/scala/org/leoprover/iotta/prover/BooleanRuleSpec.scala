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
    assertTypeError("def invalid(search: SplitSearch): Unit = search.terminals.clear()")
    assertTypeError("def invalid(search: BooleanSearch, in: BooleanInference): Unit = search.offer(Set(1), in)")
  }

  test("Boolean sources determine their clauses and resolution records its indexed premises") {
    val goal = Annotated("goal", And(Atom("p"), Atom("q")))
    val mode = OutputMode.Skeptical(Vector(Not(goal.value)))
    val logic = Annotated("logic", Logic(OutOperator.Out1, throughput = false, mode))
    val norms = Vector("p", "q", "r").map(name => Annotated(name, Norm(Const(true), Atom(name))))
    val theory = Theory(logic, norms, Vector.empty)
    val search = SplitSearch(theory, goal, sos = true, indexed = true)
    while (!search.hasTerminal && search.hasWork) search.advance()
    assert(search.hasTerminal)
    val terminal = search.takeTerminal()
    assert(!search.hasTerminal)
    assert(terminal.support == Set(1, 2))
    assert(Conflict(terminal).conclusion == Set(-1, -2))
    val deny = Deny(terminal)
    assert(deny.conclusion == Set(-1, -2))
    val certificate = FeasibilityCertificate.find(theory, Set(1, 3)).get
    val extend = Extend(certificate, 1, Set(1, 2, 3))
    assert(extend.conclusion == Set(1, 2))

    val left: BooleanPremise = (2, BooleanStep(deny, sosMarked = false))
    val right: BooleanPremise = (5, BooleanStep(extend, sosMarked = true))
    assert(BooleanResolution(left, right, 1).isEmpty)
    val result = BooleanResolution(left, right, -1).get
    assert(result.left == 2 && result.right == 5 && result.pivot == -1)
    // Tautology deletion belongs to the search.
    assert(result.conclusion == Set(-2, 2))
  }
}
