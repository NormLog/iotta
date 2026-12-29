package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.Formula.*
import org.scalatest.funsuite.AnyFunSuite

/** Checks the initial rules and the recording of their conclusions. */
class InitialRuleSpec extends AnyFunSuite {
  private val p = Atom("p")
  private val q = Atom("q")
  private val r = Atom("r")

  test("the four initial rules share atom numbers and identify their sources") {
    val cnf = Clausification()
    val norm = Norm(Or(r, p), And(p, q))
    val heads = Head(norm, 7, cnf)
    val bodies = DeniedBody(norm, 7, cnf)
    val inputs = Input(And(r, Not(q)), cnf)
    val goals = DeniedGoal(Or(q, r), cnf)

    def check(clauses: Vector[InitialClause], rule: InitialRule, side: Side,
              guard: Set[SelectorLiteral], units: Set[Literal]): Unit = {
      assert(clauses.size == units.size)
      assert(clauses.toSet == units.map(l => InitialClause(Split(side, guard, Set(l)), rule)))
    }

    assert(cnf.atomNames == Vector("p", "q", "r"))
    check(heads, Head, Side.Out, Set(-7), Set(1, 2))
    check(bodies, DeniedBody, Side.In, Set(7), Set(-3, -1))
    check(inputs, Input, Side.In, Set.empty, Set(3, -2))
    check(goals, DeniedGoal, Side.Out, Set.empty, Set(-2, -3))
  }

  test("an empty CNF and a CNF containing the empty clause are distinct") {
    val cnf = Clausification()
    val top = Const(true)
    val bottom = Const(false)
    assert(Input(top, cnf).isEmpty && DeniedGoal(bottom, cnf).isEmpty)
    assert(Input(bottom, cnf).map(_.split) == Vector(Split(Side.In, Set.empty, Set.empty)))
    assert(DeniedGoal(top, cnf).map(_.split) == Vector(Split(Side.Out, Set.empty, Set.empty)))
    val norm = Norm(top, bottom)
    assert(Head(norm, 1, cnf).map(_.split) == Vector(Split(Side.Out, Set(-1), Set.empty)))
    assert(DeniedBody(norm, 1, cnf).map(_.split) == Vector(Split(Side.In, Set(1), Set.empty)))
  }

  test("split proof construction preserves premise order and admits an empty input with a guarded witness") {
    val cnf = Clausification()
    val first = Step.initial(Head(Norm(Const(true), p), 1, cnf).head, "n", Set(1))
    val second = Step.initial(Head(Norm(Const(true), Not(p)), 2, cnf).head, "m", Set(2))
    val (split, rule) = Resolution(second.split, first.split, -1, OutOperator.Out1).get
    val witness = Step.derived(split, rule, Vector((1, second), (0, first)))
    assert(witness.parents == Vector(1, 0) && witness.support == Set(1, 2))
    assert(witness.split.outputWitness && !witness.split.empty)

    val input = Input(Const(false), cnf).head
    val pending = Step.initial(input, "i")
    val admitted = Step.admit(pending, (2, witness))
    assert(pending.admissionWitness.isEmpty && pending.support.isEmpty)
    assert(admitted.source.contains("i") && admitted.parents.isEmpty)
    assert(admitted.admissionWitness.contains(2) && admitted.support == Set(1, 2))
    intercept[IllegalArgumentException](Step.admit(pending, (0, first)))
    intercept[IllegalArgumentException](Step.admit(first, (2, witness)))

    val output = Throughput(input, Logic(OutOperator.Out1, throughput = true)).get
    val copy = Step.throughput(output, "i")
    assert(copy.rule == Throughput && copy.source.contains("i") && copy.parents.isEmpty)
    assert(copy.split.outputWitness && copy.admissionWitness.isEmpty)
  }

  test("alternative witnesses admit the original input independently and cannot replace an existing witness") {
    val cnf = Clausification()
    val pending = Step.initial(Input(Const(false), cnf).head, "i")
    val first = Step.initial(Head(Norm(p, Const(false)), 1, cnf).head, "n", Set(1))
    val second = Step.initial(Head(Norm(q, Const(false)), 2, cnf).head, "m", Set(2))
    val admitted = Step.admit(pending, (0, first))
    assert(admitted.support == Set(1))
    intercept[IllegalArgumentException](Step.admit(admitted, (1, second)))
    assert(Step.admit(pending, (1, second)).support == Set(2))
  }

  test("the search records names, parents and norm supports for multi-clause sources") {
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
}
