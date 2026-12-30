package org.leoprover.iotta

import java.util.concurrent.{Executors, TimeUnit}
import scala.io.Source
import scala.util.Using
import leo.modules.input.TPTPParser
import org.leoprover.iotta.NXFInputProcessing.Unsupported
import org.leoprover.iotta.prover.Prover
import org.leoprover.iotta.tstp.TSTP

/** Command-line application for a single NXF document or standard input. */
object Main {
  private val usage =
    """IOtta is a theorem prover for propositional input/output logic. It checks
      |whether each conjecture belongs to the output of the given norms and input.
      |
      |Usage
      |  iotta [options] FILE   Read a UTF-8 TPTP NXF problem from FILE.
      |  iotta [options] -      Read the problem from standard input.
      |
      |Options
      |  --proof                Print a TSTP refutation immediately after each
      |                         Theorem status.
      |  --sos                  Enable set-of-support search (default).
      |  --no-sos               Disable set-of-support search.
      |  --strategy age-size    Select a minimum-weight clause four times, then
      |                         the oldest clause. This is the only strategy.
      |  --timeout SECONDS      Limit wall-clock time for the whole file, including
      |                         I/O. Fractions are allowed. Default is 0 (unlimited).
      |                         Blocked standard output can delay timeout handling.
      |  --version              Show the IOtta version and exit.
      |  -h, --help             Show this help and exit.
      |
      |Multiple conjectures
      |  Supply at least one conjecture. IOtta checks them in declaration order,
      |  starting a fresh search for each against the same norms and input.
      |  Each result has the form "% SZS status STATUS for FILE#NAME" (stdin#NAME
      |  for standard input). There is no aggregate SZS status.
      |
      |SZS status          Exit code  Meaning
      |Theorem                     0  The conjecture belongs to the specified output.
      |CounterSatisfiable          0  The conjecture is outside the specified output.
      |Timeout                   124  The time limit expired during input or search.
      |Inappropriate               2  The problem uses an unsupported NXF construct.
      |InputError                  2  Invalid arguments or input, or an I/O error.
      |ResourceOut                 1  IOtta exhausted the call stack.
      |
      |One exit code applies to the whole file. If all conjectures are decided,
      |any combination of Theorem and CounterSatisfiable gives exit code 0.
      |A timeout ends the run with exit code 124. IOtta reports Timeout once for
      |the file during parsing, or for each pending conjecture during search.
      |Previously reported results remain valid.""".stripMargin

  /** Decide each conjecture, reporting SZS statuses and optional TSTP refutations.
    * The timeout covers the whole input file. A blocked write to standard output can
    * delay timeout handling because status and proof output share the timer's lock.
    */
  def main(args: Array[String]): Unit = {
    var file = ""
    var sos = true
    var proofs = false
    var seconds = 0.0
    // Synchronize timeout reports with the emission of complete proof blocks.
    val lock = new Object
    var remaining = Vector.empty[String]
    val timer = Executors.newSingleThreadScheduledExecutor((r: Runnable) => {
      val thread = new Thread(r)
      thread.setDaemon(true)
      thread
    })

    def parseOptions(): Boolean = {
      val it = args.iterator
      def value(): String = if (it.hasNext) it.next() else throw IllegalArgumentException("Missing option value")
      while (it.hasNext) {
        it.next() match {
          case "--help" | "-h" =>
            println(usage)
            return false
          case "--version" =>
            println(s"IOtta ${BuildInfo.version}")
            return false
          case "--sos" => sos = true
          case "--no-sos" => sos = false
          case "--proof" => proofs = true
          case "--strategy" => require(value() == "age-size", "Expected age-size")
          case "--timeout" =>
            seconds = value().toDouble
            require(seconds.isFinite && seconds >= 0, "Expected finite nonnegative seconds")
          case path if file.isEmpty && (!path.startsWith("-") || path == "-") => file = path
          case other => throw IllegalArgumentException(s"Unexpected argument $other")
        }
      }
      if (file.isEmpty) throw IllegalArgumentException(s"Missing input file.\n\n$usage")
      true
    }

    def startTimer(): Unit = {
      val expire: Runnable = () => lock.synchronized {
        remaining.foreach(n => println(s"% SZS status Timeout for $n"))
        if (remaining.nonEmpty) sys.exit(124)
      }
      timer.schedule(expire, (seconds * 1e9).toLong, TimeUnit.NANOSECONDS)
    }

    def run(problem: Problem, label: String): Unit = {
      require(problem.goals.nonEmpty, "Expected at least one conjecture")
      lock.synchronized { remaining = problem.goals.map(g => s"$label#${g.name}") }
      for (goal <- problem.goals) {
        val result = Prover.prove(problem.theory, goal, sos)
        val status = if (result.isDefined) "Theorem" else "CounterSatisfiable"
        val block = result.filter(_ => proofs).map(TSTP(problem, _, label))
        lock.synchronized {
          println(s"% SZS status $status for ${remaining.head}")
          block.foreach(println)
          remaining = remaining.tail
        }
      }
    }

    try {
      if (!parseOptions()) return
      val label = if (file == "-") "stdin" else file
      remaining = Vector(label)
      if (seconds > 0) startTimer()
      val problem = if (file == "-") NXFInputProcessing(Source.fromInputStream(System.in, "UTF-8"))
                    else Using.resource(Source.fromFile(file, "UTF-8"))(NXFInputProcessing.apply)
      run(problem, label)
    } catch {
      case e: Unsupported =>
        println(s"% SZS status Inappropriate for $file : ${e.getMessage}")
        sys.exit(2)
      case e: (IllegalArgumentException | java.io.IOException | TPTPParser.TPTPParseException) =>
        val target = if (file.isEmpty) "iotta" else file
        println(s"% SZS status InputError for $target : ${e.getMessage}")
        sys.exit(2)
      case _: StackOverflowError =>
        println(s"% SZS status ResourceOut for $file")
        sys.exit(1)
    } finally {
      timer.shutdownNow()
    }
  }
}
