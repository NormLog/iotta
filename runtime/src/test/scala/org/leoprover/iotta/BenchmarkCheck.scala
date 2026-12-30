package org.leoprover.iotta

import java.nio.file.{Files, Path}
import scala.collection.mutable
import scala.io.Source
import scala.jdk.CollectionConverters.*
import scala.util.Using
import leo.modules.input.TPTPParser
import org.leoprover.iotta.calculus.*
import org.leoprover.iotta.calculus.BooleanInference.*
import org.leoprover.iotta.prover.Prover
import org.leoprover.iotta.tstp.TSTP

/** Checks annotated NXF benchmarks with both set-of-support settings. */
object BenchmarkCheck {
  private def checkSplit(theory: Theory, r: Refutation, indexed: Boolean): Unit = {
    val norms = theory.norms.zipWithIndex.map((n, i) => n.name -> (i + 1)).toMap
    def initial(i: StepIndex): InitialClause = {
      val step = r.steps(i)
      require(step.source.isDefined && step.parents.isEmpty)
      step.rule match {
        case rule: InitialRule => InitialClause(step.split, rule)
        case _ => throw IllegalArgumentException(s"Expected an initial clause at step $i")
      }
    }

    // Throughput cites a declaration, even when no input step was recorded.
    lazy val inputs = {
      val cnf = Clausification()
      r.atoms.foreach(name => cnf.toCNF(Formula.Atom(name), neg = false))
      theory.inputs.map(in => in.name -> Input(in.value, cnf)).toMap
    }

    val root = r.steps(r.root).split
    require(root.empty)
    val todo = mutable.Stack(r.root)
    val visited = mutable.Set.empty[StepIndex]
    val used = Set.newBuilder[NormIndex]
    while (todo.nonEmpty) {
      val i = todo.pop()
      if (visited.add(i)) {
        val step = r.steps(i)
        val s = step.split
        val emptyInput = s.side == Side.In && s.empty
        require(step.admissionWitness.isDefined == emptyInput)
        step.admissionWitness.foreach { w =>
          require(r.steps(w).split.side == Side.Out && r.steps(w).split.active && w == r.witness)
        }
        val parents = step.parents ++ step.admissionWitness
        require(parents.forall(_ < i))
        val sources = step.rule match {
          case Head | DeniedBody =>
            val norm = norms(step.source.get)
            used += norm
            if (indexed) Set(norm) else Set.empty[NormIndex]
          case _ => Set.empty[NormIndex]
        }
        val support = sources ++ step.parents.flatMap(j => r.steps(j).support)
        require(step.support == support ++ step.admissionWitness.toSet.flatMap(j => r.steps(j).support))
        val logic = theory.logic.value
        step.rule match {
          case Reuse =>
            require(step.parents.size == 1 && step.source.isEmpty)
            require(Reuse(initial(step.parents.head), logic).contains(s))
          case Throughput =>
            require(step.parents.isEmpty)
            require(inputs(step.source.get).exists(input => Throughput(input, logic).contains(s)))
          case Materialization =>
            require(step.parents.size == 2 && step.source.isEmpty)
            val body = initial(step.parents.head)
            val head = initial(step.parents.last)
            require(r.steps(step.parents.head).source == r.steps(step.parents.last).source)
            require(Materialization(body, head, logic).contains(s))
          case rule if rule.isResolution =>
            require(step.parents.size == 2 && step.source.isEmpty)
            val left = r.steps(step.parents.head).split
            val right = r.steps(step.parents.last).split
            require(left.pivots.exists { pivot =>
              Resolution(left, right, pivot, logic.operator).contains((s, rule))
            })
          case _ => ()
        }
        parents.foreach(todo.push)
      }
    }
    val expected = used.result()
    require(r.reachableSteps == visited.toVector.sorted)
    require(r.usedNorms == expected)
    require(r.support == (if (indexed) expected else Set.empty[NormIndex]))
  }

  private def checkProof(theory: Theory, proof: MembershipProof): Unit = proof match {
    case u: UnconstrainedProof =>
      require(theory.logic.value.mode == OutputMode.Unconstrained)
      checkSplit(theory, u.derivation, indexed = false)
    case c: CredulousProof =>
      require(theory.logic.value.mode.isInstanceOf[OutputMode.Credulous])
      checkSplit(theory, c.derivation, indexed = true)
      require(c.derivation.support == c.certificate.retained && c.certificate.verifies(theory))
    case s: SkepticalProof =>
      require(theory.logic.value.mode.isInstanceOf[OutputMode.Skeptical])
      for (step <- s.steps) {
        step.inference match {
          case ByExtend(c, i) =>
            require(c.retained(i) && c.verifies(theory))
            require(step.clause == ((1 to theory.norms.size).toSet -- c.retained) + i)
          case ByResolution(l, r, k) =>
            val a = s.steps(l).clause
            val b = s.steps(r).clause
            require(a(k) && b(-k) && step.clause == ((a - k) ++ (b - (-k))))
          case ByConflict(t) =>
            checkSplit(theory, t, indexed = true)
            require(step.clause == t.support.map(-_))
          case ByDeny(t) =>
            checkSplit(theory, t, indexed = true)
            require(step.clause == t.support.map(-_))
        }
      }
      require(s.steps(s.root).clause.isEmpty)
  }

  /** Check files with the given directory and filename prefix against their expected statuses. */
  def main(args: Array[String]): Unit = {
    require(args.length == 2, "BenchmarkCheck DIRECTORY FILENAME-PREFIX")
    val files = Using.resource(Files.list(Path.of(args(0)))) { paths =>
      paths.iterator.asScala.filter { p =>
        val name = p.getFileName.toString
        name.startsWith(args(1)) && name.endsWith(".p")
      }.toVector.sorted
    }
    require(files.nonEmpty, "No matching benchmark files")
    var decisions, proofs = 0
    for (path <- files) {
      val text = Files.readString(path)
      val header = text.linesIterator.find(_.startsWith("% Expected:")).get
      val expected = """(\w+)=(Theorem|CounterSatisfiable)""".r.findAllMatchIn(header)
        .map(m => m.group(1) -> m.group(2)).toMap
      val p = Using.resource(Source.fromString(text))(NXFInputProcessing.apply)
      require(expected.keySet == p.goals.map(_.name).toSet, path.toString)
      for (goal <- p.goals; sos <- Vector(true, false)) {
        val proof = Prover.prove(p.theory, goal, sos)
        require(proof.isDefined == (expected(goal.name) == "Theorem"), s"$path#${goal.name}, SoS=$sos")
        proof.foreach { result =>
          require(result.theory == p.theory && result.goal == goal, s"$path#${goal.name}, SoS=$sos")
          checkProof(p.theory, result)
          val block = TSTP(p, result, path.toString)
          val parsed = Using.resource(Source.fromString(block))(s => TPTPParser.problem(s))
          require(parsed.formulas.last.pretty.contains("$false"))
          proofs += 1
        }
        decisions += 1
      }
    }
    println(s"${files.size} files, $decisions decisions matched, $proofs TSTP refutations parsed.")
  }
}
