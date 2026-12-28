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
  private val usage = "Usage: iotta [--strategy age-size] [--sos|--no-sos] [--proof] [--timeout SECONDS] FILE|-"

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
            println("Note: --timeout applies to the whole file. Blocked standard output can delay timeout handling.")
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
      require(file.nonEmpty, usage)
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
        println(s"% SZS status InputError for $file : ${e.getMessage}")
        sys.exit(2)
      case _: StackOverflowError =>
        println(s"% SZS status ResourceOut for $file")
        sys.exit(1)
    } finally {
      timer.shutdownNow()
    }
  }
}
