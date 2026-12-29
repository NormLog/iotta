package org.leoprover.iotta

import leo.modules.input.TPTPParser
import org.leoprover.iotta.tstp.TSTP
import org.leoprover.iotta.prover.*
import org.scalatest.funsuite.AnyFunSuite
import scala.io.Source
import scala.util.Using

/** Checks membership, feasibility and proof presentation with both SoS settings. */
class RegressionSpec extends AnyFunSuite {
  private def problem(operator: Int, body: String, throughput: Boolean = false): Problem = {
    val declaration = "tff(l,logic,$$iol == [$$operator == $$out" + operator +
      ", $$throughput == $" + throughput + "])."
    Using.resource(Source.fromString(declaration + "\n" + body))(NXFInputProcessing.apply)
  }

  private def check(p: Problem, expected: Boolean): Unit = {
    for (sos <- Seq(true, false)) {
      val goal = p.goals.head
      val proof = Prover.prove(p.theory, goal, sos)
      assert(proof.nonEmpty == expected)
      proof.foreach { result =>
        val text = TSTP(p, result, "example.p")
        val parsed = Using.resource(Source.fromString(text))(s => TPTPParser.problem(s))
        assert(parsed.formulas.last.pretty.contains("$false"))
      }
    }
  }

  test("only throughput can detach an input fact without norms") {
    val body = "tff(h,hypothesis,a). tff(g,conjecture,a)."
    check(problem(3, body), false)
    check(problem(3, body, throughput = true), true)
  }

  test("a split refutation alone cannot be rendered as a membership proof") {
    assertTypeError("""
      def render(p: Problem, r: Refutation): String = TSTP(p, r, "example.p")
    """)
  }

  test("unconstrained proofs report the norms used in the derivation despite empty support") {
    val p = problem(1, """tff(unused,axiom,{$$norm} @ ($true,q)).
                         |tff(n,axiom,{$$norm} @ ($true,p)). tff(g,conjecture,p).""".stripMargin)
    for (sos <- Seq(true, false)) {
      val proof = Prover.prove(p.theory, p.goals.head, sos).get.asInstanceOf[UnconstrainedProof]
      assert(proof.derivation.support.isEmpty)
      assert(proof.derivation.usedNorms == Set(2))
      val tautology = Annotated("t", Formula.Const(true))
      val direct = Prover.prove(p.theory, tautology, sos).get.asInstanceOf[UnconstrainedProof]
      assert(direct.derivation.usedNorms.isEmpty)
      assert(direct.derivation.witness == direct.derivation.root)
      assert(direct.derivation.reachableSteps == Vector(direct.derivation.root))
    }
  }

  test("inconsistent input still requires an output witness") {
    val body = "tff(h,hypothesis,$false). tff(g,conjecture,p)."
    check(problem(1, body), false)
    check(problem(1, "tff(n,axiom,{$$norm} @ (b,p))." + body), true)
  }

  test("reuse permits a second detachment") {
    val body = """tff(n,axiom,{$$norm} @ (a,b)).
                 |tff(m,axiom,{$$norm} @ (b,c)).
                 |tff(h,hypothesis,a). tff(g,conjecture,c).""".stripMargin
    check(problem(1, body), false)
    check(problem(3, body), true)
  }

  test("case with throughput materializes a norm") {
    val body = "tff(n,axiom,{$$norm} @ (a,x)). tff(g,conjecture,(a => x))."
    check(problem(2, body), false)
    check(problem(2, body, throughput = true), true)
  }

  private def constrained(body: String, constraint: String, mode: String, op: Int = 1, through: Boolean = false) = {
    val decl = "tff(l,logic,$$iol == [$$constrained == $$" + mode + ", $$constraints == [" +
      constraint + "], $$operator == $$out" + op + ", $$throughput == $" + through + "])."
    Using.resource(Source.fromString(decl + body))(NXFInputProcessing.apply)
  }

  test("logic records the operator, throughput and mode independently of option order") {
    def read(options: String): Logic = {
      val text = "tff(l,logic,$$iol == [$$operator == $$out3" + options + "]). tff(g,conjecture,p)."
      Using.resource(Source.fromString(text))(NXFInputProcessing.apply).theory.logic.value
    }
    assert(read("") == Logic(OutOperator.Out3, false, OutputMode.Unconstrained))
    assert(read(",$$constrained == $$credulous").mode == OutputMode.Credulous(Vector.empty))
    assert(read(",$$constraints == [],$$constrained == $$skeptical").mode == OutputMode.Skeptical(Vector.empty))
    assert(read(",$$constraints == [p],$$throughput == $true,$$constrained == $$skeptical") ==
      Logic(OutOperator.Out3, true, OutputMode.Skeptical(Vector(Formula.Atom("p")))))
    intercept[IllegalArgumentException](read(",$$constraints == [p]"))
  }

  test("case resolution has a typed rule and retains its TSTP inference name") {
    val p = problem(2, """tff(n,axiom,{$$norm} @ (a,x)). tff(m,axiom,{$$norm} @ (b,x)).
                         |tff(i,hypothesis,a | b). tff(g,conjecture,x).""".stripMargin)
    for (sos <- Seq(true, false)) {
      val proof = Prover.prove(p.theory, p.goals.head, sos).get
      val r = proof.asInstanceOf[UnconstrainedProof].derivation
      assert(r.steps.exists(_.rule == CaseResolution))
      assert(r.usedNorms == Set(1, 2))
      assert(TSTP(p, proof, "case.p").contains("inference(iotta_case_resolution,[status(thm)],"))
    }
  }

  test("credulous admission keeps incomparable witnesses and their norm supports") {
    val body = """tff(n,axiom,{$$norm} @ ($true,p & q)).
                 |tff(m,axiom,{$$norm} @ ($true,q)). tff(g,conjecture,q).""".stripMargin
    val p = constrained(body, "~p", "credulous")
    for (sos <- Seq(true, false)) {
      val proof = Prover.prove(p.theory, p.goals.head, sos).get.asInstanceOf[CredulousProof]
      assert(proof.derivation.support == Set(2))
      assert(proof.derivation.usedNorms == Set(2))
      assert(proof.certificate.retained == Set(2) && proof.certificate.verifies(p.theory))
    }
  }

  test("an empty input source inherits the required output witness support") {
    val body = """tff(h,hypothesis,$false). tff(n,axiom,{$$norm} @ (a,p)). tff(g,conjecture,p)."""
    val p = constrained(body, "~p", "credulous")
    val plain = problem(1, body)
    for (sos <- Seq(true, false)) {
      val u = Prover.prove(plain.theory, plain.goals.head, sos).get.asInstanceOf[UnconstrainedProof].derivation
      assert(u.steps(u.root).parents.isEmpty && u.steps(u.root).admissionWitness.contains(u.witness))
      assert(u.reachableSteps.contains(u.witness))
      assert(u.support.isEmpty && u.usedNorms == Set(1))
      assert(Prover.prove(p.theory, p.goals.head, sos).isEmpty)
      val ok = constrained(body, "", "credulous")
      val r = Prover.prove(ok.theory, ok.goals.head, sos).get.asInstanceOf[CredulousProof].derivation
      assert(r.support == Set(1) && r.steps(r.witness).support == Set(1))
      assert(r.usedNorms == Set(1))
    }
  }

  test("indexed TSTP names the admission witness and cites it once in either premise role") {
    val norm = "tff(n,axiom,{$$norm} @ (a,p)). tff(g,conjecture,p)."
    val annotation = """inference\((\w+),\[admission_witness\((d\d+)\)\],\[([^\]]+)\]\)""".r
    for (independent <- Seq(true, false); sos <- Seq(true, false)) {
      val input = if (independent) "$false" else "a"
      val p = constrained(norm + s" tff(h,hypothesis,$input).", "", "credulous")
      val proof = Prover.prove(p.theory, p.goals.head, sos).get
      val block = TSTP(p, proof, "witness.p")
      val parsed = Using.resource(Source.fromString(block))(TPTPParser.problem(_))
      val annotations = annotation.findAllMatchIn(block).toVector
      assert(annotations.size == 1)
      val m = annotations.head
      val witness = m.group(2)
      val parents = m.group(3).split(",").toVector
      assert(parsed.formulas.exists(_.name == witness))
      assert(parents.count(_ == witness) == 1)
      if (independent) {
        assert(m.group(1) == Input.pretty && parents == Vector("src_0", "src_2", witness))
      } else {
        assert(m.group(1) == SelectorResolution.pretty && parents.size == 2)
      }
    }
  }

  test("reuse and materialization cite the logic declaration in both TSTP encodings") {
    val chain = "tff(n,axiom,{$$norm} @ (a,b)). tff(m,axiom,{$$norm} @ (b,c)). " +
      "tff(i,hypothesis,a). tff(g,conjecture,c)."
    val implication = "tff(n,axiom,{$$norm} @ (a,x)). tff(g,conjecture,a => x)."
    val cases = Seq((chain, 3, false, Reuse), (implication, 2, true, Materialization))
    for ((body, op, through, rule) <- cases;
         p <- Seq(problem(op, body, through), constrained(body, "", "credulous", op, through))) {
      val proof = Prover.prove(p.theory, p.goals.head).get
      val block = TSTP(p, proof, "logic.p")
      assert(block.contains(s"inference(${rule.pretty},[],[src_0,"))
    }
  }

  test("skeptical proof uses Conflict, Extend and Deny") {
    val p = constrained("tff(n,axiom,{$$norm} @ ($true,p)). tff(m,axiom,{$$norm} @ ($true,q)). tff(g,conjecture,q).",
      "~p", "skeptical")
    for (sos <- Seq(true, false)) {
      val r = Prover.prove(p.theory, p.goals.head, sos).get.asInstanceOf[SkepticalProof]
      val block = TSTP(p, r, "example.p")
      for (rule <- Seq("iotta_conflict", "iotta_extend", "iotta_deny,")) assert(block.contains(rule))
      val denials = block.linesIterator.filter(_.contains("inference(iotta_denied_goal,")).toVector
      assert(denials.exists(line => line.contains("io_indexed(io_goal,") && line.contains("[src_0,src_3]")))
      assert(denials.exists(line => line.contains("io_indexed(io_conflict,") && line.contains("[src_0]")))
      assert(block.contains("inference(iotta_out_resolution,[],"))
      assert(block.contains("inference(resolution,[status(thm)],"))
      val extensions = block.linesIterator.filter(_.contains("inference(iotta_extend,")).toVector
      assert(extensions.nonEmpty && extensions.forall(_.contains(",denial]")))
      assert(r.steps(r.root).clause.isEmpty)
    }
  }

  test("skeptical reachability skips unused clauses and visits a shared premise once") {
    val p = constrained("""tff(n,axiom,{$$norm} @ ($true,p)). tff(m,axiom,{$$norm} @ ($true,q)).
                          |tff(k,axiom,{$$norm} @ ($true,r)). tff(g,conjecture,q & r).""".stripMargin,
      "~p", "skeptical")
    val proof = Prover.prove(p.theory, p.goals.head).get.asInstanceOf[SkepticalProof]
    val reachable = proof.reachableSteps
    val resolutions = reachable.map(proof.steps).collect {
      case BooleanStep(_, BooleanInference.ByResolution(left, right, _)) => (left, right)
    }
    val parents = resolutions.flatMap((left, right) => Vector(left, right))
    assert(parents.distinct.size < parents.size)
    assert(reachable == (parents :+ proof.root).distinct.sorted)
    val extended = proof.copy(steps = proof.steps :+ proof.steps.head)
    assert(extended.reachableSteps == reachable)
  }

  test("no repairs and empty norm bases for all operators") {
    for (op <- 1 to 4; through <- Seq(true, false); mode <- Seq("credulous", "skeptical"); sos <- Seq(true, false)) {
      val p = constrained("tff(g,conjecture,p).", "$false", mode, op, through)
      assert(Prover.prove(p.theory, p.goals.head, sos).isDefined == (mode == "skeptical"))
      val feasible = constrained("tff(g,conjecture,p).", "", mode, op, through)
      assert(Prover.prove(feasible.theory, feasible.goals.head, sos).isEmpty)
      val tautology = Annotated("g", Formula.Const(true))
      assert(Prover.prove(feasible.theory, tautology, sos).isDefined)
    }
  }

  test("certificate search accepts exactly the one-based norm indices of the theory") {
    val theory = constrained("tff(n,axiom,{$$norm} @ ($true,p)).", "", "credulous").theory
    assert(FeasibilitySearch.find(theory, Set(1)).exists(_.verifies(theory)))
    for (i <- Seq(-1, 0, 2)) {
      val error = intercept[IllegalArgumentException](FeasibilitySearch.find(theory, Set(1, i)))
      assert(error.getMessage.contains(s"norm index $i"))
    }
    val empty = theory.copy(norms = Vector.empty)
    assert(FeasibilitySearch.find(empty, Set.empty).exists(_.verifies(empty)))
    intercept[IllegalArgumentException](FeasibilitySearch.find(empty, Set(1)))
  }

  test("omissions require a joint valuation only with Case, and reused heads constrain it") {
    val body = """tff(h,hypothesis,a | b). tff(n,axiom,{$$norm} @ (a,p)).
               |tff(m,axiom,{$$norm} @ (b,p)). tff(g,conjecture,p).""".stripMargin
    val p = constrained(body, "~p", "credulous")
    assert(FeasibilitySearch.find(p.theory, Set(1, 2)).exists(_.verifies(p.theory)))
    assert(FeasibilitySearch.find(constrained(body, "~p", "credulous", op = 2).theory, Set(1, 2)).isEmpty)
    val chain = "tff(n,axiom,{$$norm} @ ($true,b)). tff(m,axiom,{$$norm} @ (b,p)). tff(g,conjecture,p)."
    val withoutReuse = constrained(chain, "~p", "credulous")
    assert(FeasibilitySearch.find(withoutReuse.theory, Set(1, 2)).exists(_.verifies(withoutReuse.theory)))
    assert(FeasibilitySearch.find(constrained(chain, "~p", "credulous", op = 3).theory, Set(1, 2)).isEmpty)
  }

  test("materialized output keeps the singleton support of its norm") {
    val body = "tff(n,axiom,{$$norm} @ (a,x)). tff(g,conjecture,a => x)."
    for (op <- Seq(2, 4); sos <- Seq(true, false)) {
      val p = constrained(body, "", "credulous", op, through = true)
      val c = Prover.prove(p.theory, p.goals.head, sos).get.asInstanceOf[CredulousProof]
      assert(c.derivation.support == Set(1) && c.derivation.usedNorms == Set(1))
      assert(TSTP(p, c, "example.p").contains("inference(resolution,[status(thm)],"))
      val material = c.derivation.steps.find(_.rule == Materialization).get
      assert(material.support == Set(1) && material.parents.size == 2)
      val conflict = constrained(body, "a,~x", "credulous", op, through = true)
      assert(Prover.prove(conflict.theory, conflict.goals.head, sos).isEmpty)
    }
  }

  test("a theory without conjectures accepts independent queries") {
    val p = problem(1, "tff(n,axiom,{$$norm} @ ($true,p)).")
    assert(p.goals.isEmpty)
    val positive = Annotated("g1", Formula.Atom("p"))
    val negative = Annotated("g2", Formula.Atom("q"))
    assert(Prover.prove(p.theory, positive).nonEmpty)
    assert(Prover.prove(p.theory, negative).isEmpty)
  }

  test("TSTP renders the proved conjecture and rejects a different theory in every output mode") {
    assertTypeError("""
      def render(p: Problem, proof: MembershipProof): String = TSTP(p, p.goals.head, proof, "example.p")
    """)
    val body = """tff(n,axiom,{$$norm} @ ($true,p)).
                 |tff(other,conjecture,q). tff(g,conjecture,p | q).""".stripMargin
    val problems = Seq(problem(1, body), constrained(body, "", "credulous"), constrained(body, "", "skeptical"))
    for (p <- problems; sos <- Seq(true, false)) {
      val goal = p.goals.last
      val proof = Prover.prove(p.theory, goal, sos).get
      assert(proof.theory == p.theory && proof.goal == goal)
      val block = TSTP(p, proof, "example.p")
      assert(block.startsWith("% SZS output start Refutation for example.p#g\n"))
      assert(block.contains(",conjecture,(p | q),file('example.p',g)"))
      assert(!block.contains(",conjecture,q,"))
      val different = p.copy(theory = p.theory.copy(norms = Vector.empty))
      intercept[IllegalArgumentException](TSTP(different, proof, "other.p"))
    }
  }

  test("a skeptical proof closed by Conflict alone retains the queried goal") {
    val p = constrained("tff(g1,conjecture,p). tff(g2,conjecture,q).", "$false", "skeptical")
    for (sos <- Seq(true, false); goal <- p.goals) {
      val proof = Prover.prove(p.theory, goal, sos).get.asInstanceOf[SkepticalProof]
      assert(proof.steps(proof.root).rule == Conflict)
      assert(proof.goal == goal)
      val block = TSTP(p, proof, "conflict.p")
      assert(block.contains(s",conjecture,${goal.value.pretty},file('conflict.p',${goal.name})"))
    }
  }

  test("an external goal has fresh proof symbols and no spurious file reference") {
    val p = problem(1, "tff(g,conjecture,a).")
    val atom = Formula.Atom("io_out_1")
    val goal = Annotated("g", Formula.Or(atom, Formula.Not(atom)))
    val proof = Prover.prove(p.theory, goal).get
    val text = TSTP(p, proof, "input.p")
    assert(text.contains(s",conjecture,${goal.value.pretty})."))
    assert(text.contains("io_x_out_1"))
    assert(!text.contains("file('input.p',g)"))
    val parsed = Using.resource(Source.fromString(text))(TPTPParser.problem(_))
    assert(parsed.formulas.last.pretty.contains("$false"))
  }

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
    check(problem(1, "tff(i,hypothesis,$false). tff(g,conjecture,p).", throughput = true), true)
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

  test("Boolean resolution checks the signed pivot and can derive the empty clause") {
    val left = Set(1, -2)
    val right = Set(2, 3)
    assert(BooleanResolution(left, right, -2).contains(Set(1, 3)))
    assert(BooleanResolution(right, left, 2).contains(Set(1, 3)))
    assert(BooleanResolution(left, right, 2).isEmpty)
    assert(BooleanResolution(left, right, 1).isEmpty)
    assert(BooleanResolution(Set(-1), Set(1), -1).contains(Set.empty))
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
