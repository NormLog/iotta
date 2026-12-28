package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.leoprover.iotta.Formula.*

/** A certificate that the output of the retained norms is consistent with the constraints.
  * Selected norms supply heads. Omission models justify the remaining retained norms.
  * Each valuation lists its true atoms, with all other atoms false.
  */
case class FeasibilityCertificate(retained: Set[NormIndex], selected: Set[NormIndex], output: Set[String],
                                 omittedModels: Vector[Set[String]]) {
  /** Check the index bounds and evaluate every required formula in the supplied valuations. */
  def verifies(theory: Theory): Boolean = {
    val indices = (1 to theory.norms.size).toSet
    if (!selected.subsetOf(retained) || !retained.subsetOf(indices)) return false
    val checks = FeasibilityCertificate.conditions(theory, retained, selected)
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
object FeasibilityCertificate {
  /** The output valuation comes first, then one joint omission valuation with Case
    * or one per omitted index in increasing order otherwise.
    */
  private[prover] def conditions(theory: Theory, retained: Set[NormIndex],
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
    val material = if (Materialization.enabled(logic)) {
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

  /** Return a certificate for the retained norm indices if one exists.
    * @throws IllegalArgumentException if a retained index is outside the range `1 to theory.norms.size`.
    */
  def find(theory: Theory, retained: Set[NormIndex]): Option[FeasibilityCertificate] = {
    retained.foreach { i =>
      require(i >= 1 && i <= theory.norms.size,
        s"Invalid retained norm index $i (one-based indexing, norm count ${theory.norms.size})")
    }
    val search = FeasibilitySearch(theory)
    search.schedule(retained)
    var result = Option.empty[FeasibilityCertificate]
    while (search.hasWork && result.isEmpty) result = search.advance()
    result
  }
}
