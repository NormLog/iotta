package org.leoprover.iotta

import java.nio.file.{Files, Path}
import scala.io.Source
import scala.jdk.CollectionConverters.*
import scala.util.Using
import leo.modules.input.TPTPParser
import org.leoprover.iotta.tstp.TSTP
import org.leoprover.iotta.prover.{BooleanRule, CredulousProof, Prover, Refutation, Rule, SkepticalProof}

/** Run a family of the annotated AI Act NXF problems in both search modes. */
object BenchmarkCheck:
  private def checkIndexed(p: Problem, r: Refutation): Unit =
    val norms = p.norms.zipWithIndex.map((n, i) => n.name -> (i + 1)).toMap
    val root = r.steps(r.root).split
    require(root.clause.isEmpty && root.guard.isEmpty)
    val todo = scala.collection.mutable.Stack(r.root)
    val visited = scala.collection.mutable.Set.empty[Int]
    while todo.nonEmpty do
      val i = todo.pop()
      if visited.add(i) then
        val step = r.steps(i)
        val s = step.split
        val emptyInput = s.input && s.guard.isEmpty && s.clause.isEmpty
        require(step.admissionWitness.isDefined == emptyInput)
        step.admissionWitness.foreach { w =>
          require(!r.steps(w).split.input && r.steps(w).split.clause.isEmpty && w == r.witness)
        }
        val parents = step.parents ++ step.admissionWitness
        require(parents.forall(_ < i))
        val sources = step.rule match
          case Rule.Head | Rule.DeniedBody => Set(norms(step.source.get))
          case _ => Set.empty[Int]
        require(step.support == sources ++ parents.flatMap(j => r.steps(j).support))
        parents.foreach(todo.push)

  def main(args: Array[String]): Unit =
    require(args.length == 2, "BenchmarkCheck DIRECTORY FILENAME-PREFIX")
    val files = Using.resource(Files.list(Path.of(args(0)))) { paths =>
      paths.iterator.asScala.filter { p =>
        val name = p.getFileName.toString
        name.startsWith(args(1)) && name.endsWith(".p")
      }.toVector.sorted
    }
    require(files.nonEmpty, "No matching benchmark files")
    var decisions, proofs = 0
    for path <- files do
      val text = Files.readString(path)
      val header = text.linesIterator.find(_.startsWith("% Expected:")).get
      val expected = """(\w+)=(Theorem|CounterSatisfiable)""".r.findAllMatchIn(header)
        .map(m => m.group(1) -> m.group(2)).toMap
      val p = Using.resource(Source.fromString(text))(NXFInputProcessing.apply)
      require(expected.keySet == p.goals.map(_.name).toSet, path.toString)
      for goal <- p.goals; sos <- Vector(true, false) do
        val proof = Prover.decide(p, goal, sos)
        require(proof.isDefined == (expected(goal.name) == "Theorem"), s"$path#${goal.name}, SoS=$sos")
        proof.foreach { result =>
          result match
            case c: CredulousProof =>
              checkIndexed(p, c.terminal)
              require(c.terminal.support == c.certificate.retained && c.certificate.verifies(p))
            case s: SkepticalProof =>
              for step <- s.steps do step.rule match
                case BooleanRule.Extend(c, i) =>
                  require(c.retained(i) && c.verifies(p))
                  require(step.clause == ((1 to p.norms.size).toSet -- c.retained) + i)
                case BooleanRule.Resolve(l, r, k) =>
                  val a = s.steps(l).clause
                  val b = s.steps(r).clause
                  require(a(k) && b(-k) && step.clause == ((a - k) ++ (b - (-k))))
                case BooleanRule.Conflict(t) =>
                  checkIndexed(p, t)
                  require(step.clause == t.support.map(-_))
                case BooleanRule.Deny(t) =>
                  checkIndexed(p, t)
                  require(step.clause == t.support.map(-_))
              require(s.steps(s.root).clause.isEmpty)
            case _: Refutation => ()
          val block = TSTP.apply(p, goal, result, path.toString)
          val parsed = Using.resource(Source.fromString(block))(s => TPTPParser.problem(s))
          require(parsed.formulas.last.pretty.contains("$false"))
          proofs += 1
        }
        decisions += 1
    println(s"${files.size} files, $decisions decisions matched, $proofs TSTP refutations parsed.")
