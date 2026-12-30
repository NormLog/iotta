package org.leoprover.iotta

import leo.modules.input.TPTPParser
import org.leoprover.iotta.Formula.*
import org.leoprover.iotta.calculus.FeasibilityCertificate
import org.leoprover.iotta.prover.Prover
import org.leoprover.iotta.tstp.TSTP
import org.scalatest.funsuite.AnyFunSuite

import scala.io.Source
import scala.util.Using

/** Checks NXF syntax, clausification and certificate evaluation against the same truth tables. */
class FormulaSpec extends AnyFunSuite {
  private val p = Atom("p")
  private val q = Atom("q")

  private def read(text: String): Problem = Using.resource(Source.fromString(text))(NXFInputProcessing.apply)

  private def parseGoal(text: String): Formula = {
    read("tff(l,logic,$$iol == [$$operator == $$out1]). tff(g,conjecture," + text + ").").goals.head.value
  }

  test("derived connectives survive parsing and printing and have the correct truth tables") {
    // Truth values in (false,false), (false,true), (true,false), (true,true) order.
    val cases = Vector(
      ("=>", Implies(p, q), "1101"),
      ("<=", ReverseImplies(p, q), "1011"),
      ("<=>", Iff(p, q), "1001"),
      ("<~>", Xor(p, q), "0110"),
      ("~&", Nand(p, q), "1110"),
      ("~|", Nor(p, q), "1000")
    )
    val valuations = Vector(Set.empty[String], Set("q"), Set("p"), Set("p", "q"))
    for ((op, f, table) <- cases) {
      assert(parseGoal(s"(p $op q)") == f)
      assert(parseGoal(f.pretty) == f)
      for (neg <- Seq(false, true)) {
        val converter = Clausification()
        val clauses = converter.toCNF(f, neg)
        val constraint = if (neg) Not(f) else f
        val logic = Logic(OutOperator.Out1, false, OutputMode.Credulous(Vector(constraint)))
        val theory = Theory(Annotated("l", logic), Vector.empty, Vector.empty)
        for ((v, i) <- valuations.zipWithIndex) {
          val expected = (table(i) == '1') != neg
          val actual = clauses.forall(_.exists(lit => v(converter.atomNames(lit.abs - 1)) == (lit > 0)))
          assert(actual == expected, s"CNF of $constraint at $v")
          val cert = FeasibilityCertificate(Set.empty, Set.empty, v, Vector.empty)
          assert(cert.verifies(theory) == expected, s"certificate for $constraint at $v")
        }
      }
    }
  }

  test("logic specifications round-trip for every operator, throughput flag and mode") {
    val constraints = Vector(ReverseImplies(p, q), Not(Iff(q, p)), Const(true))
    val modes = Vector(OutputMode.Unconstrained, OutputMode.Credulous(Vector.empty),
      OutputMode.Skeptical(Vector.empty), OutputMode.Credulous(constraints), OutputMode.Skeptical(constraints))
    for (op <- OutOperator.values; through <- Seq(false, true); mode <- modes) {
      val logic = Logic(op, through, mode)
      assert(read(s"tff(l,logic,${logic.pretty}).").theory.logic.value == logic)
    }
  }

  test("quoted atom names round-trip and remain distinct from Boolean constants") {
    for (name <- Vector("two words", "a'b", "a\\b", "$true", "$false", "42", "X", "'quoted'")) {
      val f = Atom(name)
      assert(parseGoal(f.pretty) == f)
    }
    assert(parseGoal("$true") == Const(true))
    assert(parseGoal("$false") == Const(false))
  }

  test("a programmatic theory and goal generate NXF and TSTP from their values") {
    val logic = Logic(OutOperator.Out1, false)
    val norm = Norm(And(p, Not(q)), Implies(p, Xor(q, Atom("a'b"))))
    val theory = Theory(Annotated("l", logic), Vector(Annotated("n", norm)), Vector(Annotated("i", norm.body)))
    val goal = Annotated("g", norm.head)
    val text = s"""tff(l,logic,${logic.pretty}).
                  |tff(n,axiom,${norm.pretty}).
                  |tff(i,hypothesis,${norm.body.pretty}).
                  |tff(g,conjecture,${goal.value.pretty}).""".stripMargin
    val problem = read(text)
    assert(problem == Problem(theory, Vector(goal)))
    val proof = Prover.prove(theory, goal).get
    val block = TSTP(problem, proof, "programmatic.p")
    assert(block.contains(norm.pretty))
    assert(block.contains("conjecture," + norm.head.pretty))
    val parsed = Using.resource(Source.fromString(block))(TPTPParser.problem(_))
    assert(parsed.formulas.last.pretty.contains("$false"))
  }
}
