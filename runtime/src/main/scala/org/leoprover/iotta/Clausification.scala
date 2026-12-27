package org.leoprover.iotta

import scala.collection.mutable

import org.leoprover.iotta.Formula.*

class Clausification {
  private val atoms: mutable.Map[String, Int] = mutable.LinkedHashMap.empty[String, Int]
  private val empty = Set.empty[Int]

  @inline private def taut(c: Set[Int]) = c.exists(i => c(-i))
  
  def atomNames: Vector[String] = atoms.keys.toVector

  def cnf(f: Formula, neg: Boolean): Set[Set[Int]] = {
    def merge(a: Formula, b: Formula, conjunction: Boolean) = {
      val x = cnf(a, neg)
      val y = cnf(b, neg)
      if conjunction != neg then x ++ y
      else for l <- x; r <- y; c = l ++ r if !taut(c) yield c
    }

    f match
      case Const(v) => if v != neg then Set.empty else Set(empty)
      case Atom(n) =>
        val id = atoms.getOrElseUpdate(n, atoms.size + 1)
        Set(Set(if neg then -id else id))
      case Not(a) => cnf(a, !neg)
      case And(a, b) => merge(a, b, true)
      case Or(a, b) => merge(a, b, false)
  }
}