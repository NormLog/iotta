package org.leoprover.iotta

import java.util.concurrent.{Executors, TimeUnit}
import scala.io.Source
import scala.util.Using
import leo.modules.input.TPTPParser
import org.leoprover.iotta.NXFInputProcessing.Unsupported
import org.leoprover.iotta.tstp.TSTP
import org.leoprover.iotta.prover.Prover

object Main:
  private val usage = "Usage: iotta [--strategy age-size] [--sos|--no-sos] [--proof] [--timeout SECONDS] FILE|-"
  def main(args: Array[String]): Unit =
    var file = ""
    var sos = true
    var proofs = false
    var seconds = 0.0
    val lock = new Object
    var remaining = Vector.empty[String]
    val timer = Executors.newSingleThreadScheduledExecutor((r: Runnable) =>
      val thread = new Thread(r)
      thread.setDaemon(true)
      thread
    )
    try
      val it = args.iterator
      def value() = if it.hasNext then it.next() else throw IllegalArgumentException("Missing option value")
      while it.hasNext do it.next() match
        case "--help" | "-h" => println(usage); return
        case "--sos" => sos = true
        case "--no-sos" => sos = false
        case "--proof" => proofs = true
        case "--strategy" => require(value() == "age-size","Expected age-size")
        case "--timeout" =>
          seconds = value().toDouble
          require(seconds.isFinite && seconds >= 0,"Expected finite nonnegative seconds")
        case path if file.isEmpty && (!path.startsWith("-") || path == "-") => file = path
        case other => throw IllegalArgumentException(s"Unexpected argument $other")
      require(file.nonEmpty, usage)
      val label = if file == "-" then "stdin" else file
      remaining = Vector(label)
      if seconds > 0 then
        val expire: Runnable = () => lock.synchronized {
          remaining.foreach(n => println(s"% SZS status Timeout for $n"))
          if remaining.nonEmpty then sys.exit(124)
        }
        timer.schedule(expire, (seconds * 1e9).toLong, TimeUnit.NANOSECONDS)
      val p = if file == "-" then NXFInputProcessing.apply(Source.fromInputStream(System.in, "UTF-8"))
              else Using.resource(Source.fromFile(file,"UTF-8"))(NXFInputProcessing.apply)
      lock.synchronized { remaining = p.goals.map(g => s"$label#${g.name}") }
      for goal <- p.goals do
        val result = Prover.decide(p, goal, sos)
        val status = if result.isDefined then "Theorem" else "CounterSatisfiable"
        val block = result.filter(_ => proofs).map(TSTP.apply(p, goal, _, label))
        lock.synchronized {
          println(s"% SZS status $status for ${remaining.head}")
          block.foreach(println)
          remaining = remaining.tail
        }
    catch
      case e: Unsupported => println(s"% SZS status Inappropriate for $file : ${e.getMessage}"); sys.exit(2)
      case e: (IllegalArgumentException | java.io.IOException | TPTPParser.TPTPParseException) =>
        println(s"% SZS status InputError for $file : ${e.getMessage}"); sys.exit(2)
      case _: StackOverflowError => println(s"% SZS status ResourceOut for $file"); sys.exit(1)
    finally timer.shutdownNow()
