package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.Formula.*
import org.scalatest.funsuite.AnyFunSuite

/** Checks source clausification independently of the given-clause loop. */
class InitialRuleSpec extends AnyFunSuite {
  private val p = Atom("p")
  private val q = Atom("q")
  private val r = Atom("r")

  test("the four source rules share atom numbers and preserve their declarations") {
    val cnf = Clausification()
    val norm = Annotated("n", Norm(Or(r, p), And(p, q)))
    val heads = Head(norm, 7, cnf, indexed = true)
    val bodies = DeniedBody(norm, 7, cnf, indexed = true)
    val inputs = Input(Annotated("i", And(r, Not(q))), cnf)
    val goals = DeniedGoal(Annotated("g", Or(q, r)), cnf)

    def check(steps: Vector[Step], rule: SplitRule, name: String, side: Side, guard: Set[SelectorLiteral],
              units: Set[Literal], support: Set[NormIndex]): Unit = {
      assert(steps.size == units.size)
      assert(steps.map(_.split).toSet == units.map(l => Split(side, guard, Set(l))))
      for (step <- steps) {
        assert(step.rule == rule && step.source.contains(name) && step.support == support)
        assert(step.parents.isEmpty && step.admissionWitness.isEmpty && !step.sosMarked)
      }
    }

    assert(cnf.atomNames == Vector("p", "q", "r"))
    check(heads, Head, "n", Side.Out, Set(-7), Set(1, 2), Set(7))
    check(bodies, DeniedBody, "n", Side.In, Set(7), Set(-3, -1), Set(7))
    check(inputs, Input, "i", Side.In, Set.empty, Set(3, -2), Set.empty)
    check(goals, DeniedGoal, "g", Side.Out, Set.empty, Set(-2, -3), Set.empty)
    assert(Head(norm, 7, cnf) == heads.map(_.copy(support = Set.empty)))
    assert(DeniedBody(norm, 7, cnf) == bodies.map(_.copy(support = Set.empty)))
  }

  test("an empty CNF produces no steps and an empty clause still produces a step") {
    val cnf = Clausification()
    val top = Annotated("t", Const(true))
    val bottom = Annotated("f", Const(false))
    assert(Input(top, cnf).isEmpty && DeniedGoal(bottom, cnf).isEmpty)
    assert(Input(bottom, cnf).map(_.split) == Vector(Split(Side.In, Set.empty, Set.empty)))
    assert(DeniedGoal(top, cnf).map(_.split) == Vector(Split(Side.Out, Set.empty, Set.empty)))
    val norm = Annotated("n", Norm(top.value, bottom.value))
    assert(Head(norm, 1, cnf).map(_.split) == Vector(Split(Side.Out, Set(-1), Set.empty)))
    assert(DeniedBody(norm, 1, cnf).map(_.split) == Vector(Split(Side.In, Set(1), Set.empty)))
  }

  test("reuse and materialization cite the supplied source indices for a multi-clause norm") {
    val logic = Logic(OutOperator.Out4, throughput = true)
    val cnf = Clausification()
    val norm = Annotated("n", Norm(Or(Atom("a"), Atom("b")), And(p, q)))
    val heads: Vector[Premise] = Vector(2, 5).zip(Head(norm, 3, cnf, indexed = true))
    val bodies: Vector[Premise] = Vector(7, 9).zip(DeniedBody(norm, 3, cnf, indexed = true))
    val copies = heads.flatMap(Reuse(_, logic))
    val implications = for (b <- bodies; h <- heads; step <- Materialization(b, h, logic)) yield step
    assert(copies.map(_.parents) == Vector(Vector(2), Vector(5)))
    assert(copies.forall(_.rule == Reuse))
    assert(implications.map(_.parents) == Vector(Vector(7, 2), Vector(7, 5), Vector(9, 2), Vector(9, 5)))
    assert(implications.forall(_.rule == Materialization))
    assert((copies ++ implications).forall(s => s.source.isEmpty && s.support == Set(3)))
  }
}
