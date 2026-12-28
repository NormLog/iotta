package org.leoprover.iotta.prover

import org.leoprover.iotta.Formula.*
import org.scalatest.funsuite.AnyFunSuite

/** Checks propositional model search independently of feasibility certificates. */
class ModelFinderSpec extends AnyFunSuite {
  test("the empty conjunction has a model and the empty clause has none") {
    assert(ModelFinder.find(Vector.empty).contains(Set.empty[String]))
    assert(ModelFinder.find(Vector(Const(false))).isEmpty)
  }

  test("unit propagation respects shared atoms and returns only true atoms") {
    val p = Atom("p")
    val q = Atom("q")
    val formulas = Vector(p, Implies(p, Not(q)))
    assert(ModelFinder.find(formulas).contains(Set("p")))
    assert(ModelFinder.find(formulas :+ q).isEmpty)
  }

  test("branching finds the unique model or rules out both alternatives") {
    val p = Atom("p")
    val q = Atom("q")
    val formulas = Vector(Or(p, q), Or(Not(p), q), Or(Not(p), Not(q)))
    assert(ModelFinder.find(formulas).contains(Set("q")))
    assert(ModelFinder.find(formulas :+ Or(p, Not(q))).isEmpty)
  }
}
