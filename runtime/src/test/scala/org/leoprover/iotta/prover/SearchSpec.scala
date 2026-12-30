package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.Formula.*
import org.leoprover.iotta.calculus.*
import org.scalatest.funsuite.AnyFunSuite

/** Checks how split and Boolean searches schedule inferences and record proofs. */
class SearchSpec extends AnyFunSuite {
  test("search results are read-only and Boolean search accepts proof steps") {
    assertTypeError("def invalid(search: BooleanSearch): Unit = { search.refutation = None }")
    assertTypeError("def invalid(search: SplitSearch): Unit = search.refutations.clear()")
    assertTypeError("def invalid(search: BooleanSearch, step: BooleanStep): Unit = search.offer(Set(1), step)")
  }

  test("the search records names, parents and norm supports for multi-clause sources") {
    val p = Atom("p")
    val q = Atom("q")
    val logic = Annotated("logic", Logic(OutOperator.Out4, throughput = true))
    val norm = Annotated("n", Norm(Or(Atom("a"), Atom("b")), And(p, q)))
    val theory = Theory(logic, Vector(norm), Vector.empty)
    val goal = Annotated("g", Const(true))
    for (indexed <- Seq(true, false); sos <- Seq(true, false)) {
      val search = SplitSearch(theory, goal, sos, indexed)
      val steps = search.takeRefutation().steps
      val support = if (indexed) Set(1) else Set.empty[NormIndex]
      val sources = steps.filter(s => s.rule == Head || s.rule == DeniedBody)
      assert(sources.size == 4 && sources.forall(s => s.source.contains("n") && s.parents.isEmpty))
      val copies = steps.filter(_.rule == Reuse)
      val implications = steps.filter(_.rule == Materialization)
      assert(copies.map(_.parents) == Vector(Vector(0), Vector(1)))
      assert(implications.map(_.parents) == Vector(Vector(2, 0), Vector(2, 1), Vector(3, 0), Vector(3, 1)))
      assert((copies ++ implications).forall(_.source.isEmpty))
      assert((sources ++ copies ++ implications).forall(_.support == support))
      assert(steps.last.rule == DeniedGoal && steps.last.source.contains("g") && steps.last.support.isEmpty)
    }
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

  test("Boolean search selects complementary units before an older binary clause with either SoS setting") {
    val logic = Logic(OutOperator.Out1, throughput = false, OutputMode.Credulous(Vector.empty))
    val norms = Vector("p", "q").map(name => Annotated(name, Norm(Const(true), Atom(name))))
    val theory = Theory(Annotated("logic", logic), norms, Vector.empty)
    val goal = Annotated("goal", Atom("p"))
    val proof = Prover.prove(theory, goal).get.asInstanceOf[CredulousProof]
    val all = Set(1, 2)
    val both = FeasibilitySearch.find(theory, all).get
    for (sos <- Seq(true, false)) {
      val search = BooleanSearch(sos)
      search.offer(BooleanStep.extend(proof.certificate, 1, all))
      search.offer(BooleanStep.extend(both, 1, all))
      search.offer(BooleanStep.deny(proof.derivation))
      search.advance()
      search.advance()
      val (steps, root) = search.refutation.get
      assert(steps(root).clause.isEmpty)
      assert(steps(root).rule == BooleanResolution)
      assert(steps(root).inference == BooleanInference.ByResolution(2, 1, -1))
    }
  }
}
