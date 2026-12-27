package org.leoprover.iotta

import leo.modules.input.TPTPParser
import org.leoprover.iotta.tstp.TSTP
import org.leoprover.iotta.prover.{CredulousProof, Feasibility, Prover, Rule, SkepticalProof}
import org.scalatest.funsuite.AnyFunSuite

import scala.io.Source
import scala.util.Using

class RegressionSpec extends AnyFunSuite:
  private def problem(operator: Int, body: String, throughput: Boolean = false): Problem =
    val declaration = "tff(l,logic,$$iol == [$$operator == $$out" + operator +
      ", $$throughput == $" + throughput + "])."
    Using.resource(Source.fromString(declaration + "\n" + body))(NXFInputProcessing.apply)

  private def check(p: Problem, expected: Boolean): Unit =
    for sos <- Seq(true, false) do
      val goal = p.goals.head
      val proof = Prover.prove(p, goal, sos)
      assert(proof.nonEmpty == expected)
      proof.foreach { result =>
        val text = TSTP.unconstrained(p, goal, result, "example.p")
        val parsed = Using.resource(Source.fromString(text))(s => TPTPParser.problem(s))
        assert(parsed.formulas.last.pretty.contains("$false"))
      }

  test("only throughput can detach an input fact without norms"):
    val body = "tff(h,hypothesis,a). tff(g,conjecture,a)."
    check(problem(3, body), false)
    check(problem(3, body, throughput = true), true)

  test("inconsistent input still requires an output witness"):
    val body = "tff(h,hypothesis,$false). tff(g,conjecture,p)."
    check(problem(1, body), false)
    check(problem(1, "tff(n,axiom,{$$norm} @ (b,p))." + body), true)

  test("reuse permits a second detachment"):
    val body = """tff(n,axiom,{$$norm} @ (a,b)).
                 |tff(m,axiom,{$$norm} @ (b,c)).
                 |tff(h,hypothesis,a). tff(g,conjecture,c).""".stripMargin
    check(problem(1, body), false)
    check(problem(3, body), true)

  test("case with throughput materializes a norm"):
    val body = "tff(n,axiom,{$$norm} @ (a,x)). tff(g,conjecture,(a => x))."
    check(problem(2, body), false)
    check(problem(2, body, throughput = true), true)

  private def constrained(body: String, constraint: String, mode: String, op: Int = 1, through: Boolean = false) =
    val decl = "tff(l,logic,$$iol == [$$constrained == $$" + mode + ", $$constraints == [" +
      constraint + "], $$operator == $$out" + op + ", $$throughput == $" + through + "])."
    Using.resource(Source.fromString(decl + body))(NXFInputProcessing.apply)

  test("logic records the operator, throughput and mode independently of option order"):
    def read(options: String): Logic =
      val text = "tff(l,logic,$$iol == [$$operator == $$out3" + options + "]). tff(g,conjecture,p)."
      Using.resource(Source.fromString(text))(NXFInputProcessing.apply).logic.value
    assert(read("") == Logic(OutOperator.Out3, false, OutputMode.Unconstrained))
    assert(read(",$$constrained == $$credulous").mode == OutputMode.Credulous(Vector.empty))
    assert(read(",$$constraints == [],$$constrained == $$skeptical").mode == OutputMode.Skeptical(Vector.empty))
    assert(read(",$$constraints == [p],$$throughput == $true,$$constrained == $$skeptical") ==
      Logic(OutOperator.Out3, true, OutputMode.Skeptical(Vector(Formula.Atom("p")))))
    intercept[IllegalArgumentException](read(",$$constraints == [p]"))

  test("case resolution has a typed rule and retains its TSTP inference name"):
    val p = problem(2, """tff(n,axiom,{$$norm} @ (a,x)). tff(m,axiom,{$$norm} @ (b,x)).
                         |tff(i,hypothesis,a | b). tff(g,conjecture,x).""".stripMargin)
    for sos <- Seq(true, false) do
      val proof = Prover.prove(p, p.goals.head, sos).get
      assert(proof.steps.exists(_.rule == Rule.CaseResolution))
      assert(TSTP.unconstrained(p, p.goals.head, proof, "case.p").contains("inference(iotta_case_resolution,"))

  test("credulous admission keeps incomparable witnesses and their norm supports"):
    val body = """tff(n,axiom,{$$norm} @ ($true,p & q)).
                 |tff(m,axiom,{$$norm} @ ($true,q)). tff(g,conjecture,q).""".stripMargin
    val p = constrained(body, "~p", "credulous")
    for sos <- Seq(true, false) do
      val proof = Prover.decide(p, p.goals.head, sos).get.asInstanceOf[CredulousProof]
      assert(proof.terminal.support == Set(2))
      assert(proof.certificate.retained == Set(2) && proof.certificate.verifies(p))

  test("an empty input source inherits the required output witness support"):
    val body = """tff(h,hypothesis,$false). tff(n,axiom,{$$norm} @ (a,p)). tff(g,conjecture,p)."""
    val p = constrained(body, "~p", "credulous")
    for sos <- Seq(true, false) do
      assert(Prover.decide(p, p.goals.head, sos).isEmpty)
      val ok = constrained(body, "", "credulous")
      val r = Prover.decide(ok, ok.goals.head, sos).get.asInstanceOf[CredulousProof].terminal
      assert(r.support == Set(1) && r.steps(r.witness).support == Set(1))

  test("skeptical proof uses Conflict, Extend and Deny"):
    val p = constrained("tff(n,axiom,{$$norm} @ ($true,p)). tff(m,axiom,{$$norm} @ ($true,q)). tff(g,conjecture,q).",
      "~p", "skeptical")
    for sos <- Seq(true, false) do
      val r = Prover.decide(p, p.goals.head, sos).get.asInstanceOf[SkepticalProof]
      val block = TSTP.apply(p, p.goals.head, r, "example.p")
      for rule <- Seq("iotta_conflict", "iotta_extend", "iotta_deny,") do assert(block.contains(rule))
      assert(r.steps(r.root).clause.isEmpty)

  test("no repairs and empty norm bases for all operators"):
    for op <- 1 to 4; through <- Seq(true, false); mode <- Seq("credulous", "skeptical"); sos <- Seq(true, false) do
      val p = constrained("tff(g,conjecture,p).", "$false", mode, op, through)
      assert(Prover.decide(p, p.goals.head, sos).isDefined == (mode == "skeptical"))
      val feasible = constrained("tff(g,conjecture,p).", "", mode, op, through)
      assert(Prover.decide(feasible, feasible.goals.head, sos).isEmpty)
      val tautology = Annotated("g", "$true", Formula.Const(true))
      assert(Prover.decide(feasible, tautology, sos).isDefined)

  test("omissions require a joint valuation only with Case, and reused heads constrain it"):
    val body = """tff(h,hypothesis,a | b). tff(n,axiom,{$$norm} @ (a,p)).
               |tff(m,axiom,{$$norm} @ (b,p)). tff(g,conjecture,p).""".stripMargin
    val p = constrained(body, "~p", "credulous")
    assert(Feasibility.find(p, Set(1, 2)).exists(_.verifies(p)))
    assert(Feasibility.find(constrained(body, "~p", "credulous", op = 2), Set(1, 2)).isEmpty)
    val chain = "tff(n,axiom,{$$norm} @ ($true,b)). tff(m,axiom,{$$norm} @ (b,p)). tff(g,conjecture,p)."
    val withoutReuse = constrained(chain, "~p", "credulous")
    assert(Feasibility.find(withoutReuse, Set(1, 2)).exists(_.verifies(withoutReuse)))
    assert(Feasibility.find(constrained(chain, "~p", "credulous", op = 3), Set(1, 2)).isEmpty)

  test("materialized output keeps the singleton support of its norm"):
    val body = "tff(n,axiom,{$$norm} @ (a,x)). tff(g,conjecture,a => x)."
    for op <- Seq(2, 4); sos <- Seq(true, false) do
      val p = constrained(body, "", "credulous", op, through = true)
      val c = Prover.decide(p, p.goals.head, sos).get.asInstanceOf[CredulousProof]
      assert(c.terminal.support == Set(1))
      val material = c.terminal.steps.find(_.rule == Rule.Materialize).get
      assert(material.support == Set(1) && material.parents.size == 2)
      val conflict = constrained(body, "a,~x", "credulous", op, through = true)
      assert(Prover.decide(conflict, conflict.goals.head, sos).isEmpty)
