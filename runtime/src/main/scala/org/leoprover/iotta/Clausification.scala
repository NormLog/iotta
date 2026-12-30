package org.leoprover.iotta

import scala.collection.mutable
import org.leoprover.iotta.Formula.*

/** Converts propositional formulas to clauses with a shared atom numbering per instance. */
final class Clausification {
  // Insertion order determines the inverse map from indices to names.
  private val atoms = mutable.LinkedHashMap.empty[String, AtomId]
  private val empty = Set.empty[Literal]

  private def taut(c: Set[Literal]): Boolean = c.exists(i => c(-i))

  /** Snapshot of atom names, with the name for index i at position i - 1. */
  def atomNames: Vector[String] = atoms.keysIterator.toVector

  /** Return the names of the atoms assigned true by this valuation. */
  def decodeValuation(positive: Set[AtomId]): Set[String] = {
    atoms.iterator.collect { case (name, id) if positive(id) => name }.toSet
  }

  /** Compute the CNF of f, or of its negation if neg is set. */
  def toCNF(f: Formula, neg: Boolean): Set[Set[Literal]] = {
    def merge(a: Formula, b: Formula, conjunction: Boolean): Set[Set[Literal]] = {
      val x = toCNF(a, neg)
      val y = toCNF(b, neg)
      if (conjunction != neg) x ++ y
      else for (l <- x; r <- y; c = l ++ r if !taut(c)) yield c
    }

    f match {
      case Const(v) => if (v != neg) Set.empty else Set(empty)
      case Atom(n) =>
        val id = atoms.getOrElseUpdate(n, atoms.size + 1)
        Set(Set(if (neg) -id else id))
      case Not(a) => toCNF(a, !neg)
      case And(a, b) => merge(a, b, true)
      case Or(a, b) => merge(a, b, false)
      case Implies(a, b) => merge(Not(a), b, conjunction = false)
      case ReverseImplies(a, b) => merge(Not(b), a, conjunction = false)
      case Iff(a, b) => merge(Implies(a, b), Implies(b, a), conjunction = true)
      case Xor(a, b) => toCNF(Iff(a, b), !neg)
      case Nand(a, b) => toCNF(And(a, b), !neg)
      case Nor(a, b) => toCNF(Or(a, b), !neg)
    }
  }
}
