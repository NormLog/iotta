package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.Formula.*
import scala.collection.mutable

/** A certificate that the output of the retained norms is consistent with the constraints.
  * Selected norms supply heads. Omission models justify the remaining retained norms.
  * Each valuation lists its true atoms, with all other atoms false.
  */
case class Feasibility(retained: Set[NormIndex], selected: Set[NormIndex], output: Set[String],
                       omittedModels: Vector[Set[String]]) {
  /** Check the index bounds and evaluate every required formula in the supplied valuations. */
  def verifies(theory: Theory): Boolean = {
    val indices = (1 to theory.norms.size).toSet
    if (!selected.subsetOf(retained) || !retained.subsetOf(indices)) return false
    val checks = Feasibility.conditions(theory, retained, selected)
    val valuations = output +: omittedModels
    def eval(f: Formula, v: Set[String]): Boolean = f match {
      case Const(x) => x
      case Atom(n) => v(n)
      case Not(a) => !eval(a, v)
      case And(a, b) => eval(a, v) && eval(b, v)
      case Or(a, b) => eval(a, v) || eval(b, v)
      case Implies(a, b) => !eval(a, v) || eval(b, v)
      case ReverseImplies(a, b) => !eval(b, v) || eval(a, v)
      case Iff(a, b) => eval(a, v) == eval(b, v)
      case Xor(a, b) => eval(a, v) != eval(b, v)
      case Nand(a, b) => !(eval(a, v) && eval(b, v))
      case Nor(a, b) => !(eval(a, v) || eval(b, v))
    }
    checks.size == valuations.size && checks.zip(valuations).forall((fs, v) => fs.forall(eval(_, v)))
  }
}

/** Constructs feasibility certificates by enumerating selections of retained norms. */
object Feasibility {
  /** The output valuation comes first, then one joint omission valuation with Case
    * or one per omitted index in increasing order otherwise.
    */
  private def conditions(theory: Theory, retained: Set[NormIndex],
                         selected: Set[NormIndex]): Vector[Vector[Formula]] = {
    def norm(i: NormIndex): Norm = theory.norms(i - 1).value
    val input = theory.inputs.map(_.value)
    val heads = selected.toVector.sorted.map(i => norm(i).head)
    val logic = theory.logic.value
    val constraints = logic.mode match {
      case OutputMode.Unconstrained => Vector.empty
      case OutputMode.Credulous(cs) => cs
      case OutputMode.Skeptical(cs) => cs
    }
    val background = if (logic.throughput) input else Vector.empty
    val material = if (logic.operator.cases && logic.throughput) {
      retained.toVector.sorted.map { i =>
        val n = norm(i)
        Implies(n.body, n.head)
      }
    } else Vector.empty
    val output = background ++ material ++ heads ++ constraints
    val omitted = (retained -- selected).toVector.sorted.map(i => Not(norm(i).body))
    val context = if (logic.operator.reuse) input ++ heads else input
    val tests = if (omitted.isEmpty) Vector.empty
                else if (logic.operator.cases) Vector(context ++ omitted)
                else omitted.map(context :+ _)
    output +: tests
  }

  private def model(fs: Vector[Formula]): Option[Set[String]] = {
    val converter = Clausification()
    val clauses = fs.iterator.flatMap(converter.toCNF(_, neg = false)).toSet

    def search(rest: Set[Set[Literal]], positive: Set[AtomId]): Option[Set[AtomId]] = {
      if (rest.isEmpty) return Some(positive)
      if (rest.contains(Set.empty[Literal])) return None
      val shortest = rest.minBy(_.size)
      val lit = shortest.head

      def assign(l: Literal): Option[Set[AtomId]] = {
        val remaining = rest.collect { case c if !c(l) => c - (-l) }
        search(remaining, if (l > 0) positive + l else positive)
      }

      val first = assign(lit)
      if (shortest.size == 1) first else first.orElse(assign(-lit))
    }

    search(clauses, Set.empty).map(converter.decodeValuation)
  }

  private def checkSelection(theory: Theory, retained: Set[NormIndex],
                             selected: Set[NormIndex]): Option[Feasibility] = {
    val valuations = Vector.newBuilder[Set[String]]
    val ok = conditions(theory, retained, selected).forall { fs =>
      model(fs).exists { valuation =>
        valuations += valuation
        true
      }
    }
    Option.when(ok) {
      val vs = valuations.result()
      Feasibility(retained, selected, vs.head, vs.tail)
    }
  }

  /** Interleaves feasibility checks for several retained norm sets. */
  private[prover] class Searches(theory: Theory) {
    // Each queue entry stores the retained norms and their remaining selections.
    private val pending = mutable.Queue.empty[(Set[NormIndex], Iterator[Set[NormIndex]])]

    /** Consider larger selections first, including the empty selection last. */
    def schedule(retained: Set[NormIndex]): Unit = {
      val selections = (retained.size to 0 by -1).iterator.flatMap(size => retained.subsets(size))
      pending.enqueue((retained, selections))
    }

    /** Whether any retained set still has an unchecked selection. */
    def hasWork: Boolean = pending.nonEmpty

    /** Check one selection and requeue the search if more alternatives remain. */
    def advance(): Option[Feasibility] = {
      val (retained, selections) = pending.dequeue()
      val result = checkSelection(theory, retained, selections.next())
      if (result.isEmpty && selections.hasNext) pending.enqueue((retained, selections))
      result
    }
  }

  /** Return a certificate for the retained norm indices if one exists. */
  def find(theory: Theory, retained: Set[NormIndex]): Option[Feasibility] = {
    val searches = Searches(theory)
    searches.schedule(retained)
    var result = Option.empty[Feasibility]
    while (searches.hasWork && result.isEmpty) result = searches.advance()
    result
  }
}
