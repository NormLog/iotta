package org.leoprover.iotta.prover

import org.leoprover.iotta.Formula.*
import org.leoprover.iotta.{Clausification, Formula, OutputMode, Problem}

/** Norm indices start at one. A valuation lists its true atoms, with all others false. */
case class Feasibility(retained: Set[Int], selected: Set[Int], output: Set[String],
                       omittedModels: Vector[Set[String]]):
  def verifies(p: Problem): Boolean =
    val indices = (1 to p.norms.size).toSet
    if !selected.subsetOf(retained) || !retained.subsetOf(indices) then return false
    val checks = Feasibility.conditions(p, retained, selected)
    val valuations = output +: omittedModels
    def eval(f: Formula, v: Set[String]): Boolean = f match
      case Const(x) => x
      case Atom(n) => v(n)
      case Not(a) => !eval(a, v)
      case And(a, b) => eval(a, v) && eval(b, v)
      case Or(a, b) => eval(a, v) || eval(b, v)
    checks.size == valuations.size && checks.zip(valuations).forall((fs, v) => fs.forall(eval(_, v)))

object Feasibility:
  /** The output valuation comes first, then one joint omission valuation (Case)
    * or one per omitted index in increasing order. E = R has no omission test. */
  private def conditions(p: Problem, r: Set[Int], e: Set[Int]): Vector[Vector[Formula]] =
    def norm(i: Int) = p.norms(i - 1).value
    val input = p.inputs.map(_.value)
    val heads = e.toVector.sorted.map(i => norm(i)._2)
    val logic = p.logic.value
    val constraints = logic.mode match
      case OutputMode.Unconstrained => Vector.empty
      case OutputMode.Credulous(cs) => cs
      case OutputMode.Skeptical(cs) => cs
    val background = if logic.throughput then input else Vector.empty
    val material = if logic.operator.cases && logic.throughput then r.toVector.sorted.map { i =>
      val (a, x) = norm(i)
      Or(Not(a), x)
    } else Vector.empty
    val output = background ++ material ++ heads ++ constraints
    val omitted = (r -- e).toVector.sorted.map(i => Not(norm(i)._1))
    val j = if logic.operator.reuse then input ++ heads else input
    val tests = if omitted.isEmpty then Vector.empty else if logic.operator.cases then Vector(j ++ omitted)
                else omitted.map(j :+ _)
    output +: tests

  private def model(fs: Vector[Formula]): Option[Set[String]] =
    val converter = Clausification()
    val clauses = fs.iterator.flatMap(converter.cnf(_, false)).toSet
    def search(rest: Set[Set[Int]], positive: Set[Int]): Option[Set[Int]] =
      if rest.isEmpty then Some(positive)
      else if rest.contains(Set.empty[Int]) then None
      else
        val shortest = rest.minBy(_.size)
        val lit = shortest.head
        def assign(l: Int) =
          search(rest.collect { case c if !c(l) => c - (-l) }, if l > 0 then positive + l else positive)
        val first = assign(lit)
        if shortest.size == 1 then first else first.orElse(assign(-lit))
    search(clauses, Set.empty).map(v => converter.atomNames.iterator.zipWithIndex.collect { case (n, i) if v(i + 1) => n }.toSet)

  private def checkSelection(p: Problem, retained: Set[Int], selected: Set[Int]): Option[Feasibility] =
    val valuations = Vector.newBuilder[Set[String]]
    val ok = conditions(p, retained, selected).forall { fs =>
      model(fs).exists { valuation =>
        valuations += valuation
        true
      }
    }
    Option.when(ok) {
      val vs = valuations.result()
      Feasibility(retained, selected, vs.head, vs.tail)
    }

  /** One check of E per turn, rotating among pending retained sets T. */
  private[iotta] class Searches(p: Problem):
    private val pending = scala.collection.mutable.Queue.empty[(Set[Int], Iterator[Set[Int]])]
    def schedule(t: Set[Int]): Unit =
      pending.enqueue((t, (t.size to 0 by -1).iterator.flatMap(size => t.subsets(size))))
    def hasWork: Boolean = pending.nonEmpty
    def advance(): Option[Feasibility] =
      val (t, selections) = pending.dequeue()
      val result = checkSelection(p, t, selections.next())
      if result.isEmpty && selections.hasNext then pending.enqueue((t, selections))
      result

  def find(p: Problem, retained: Set[Int]): Option[Feasibility] =
    val searches = Searches(p)
    searches.schedule(retained)
    var result = Option.empty[Feasibility]
    while searches.hasWork && result.isEmpty do result = searches.advance()
    result
