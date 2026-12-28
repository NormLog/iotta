package org.leoprover.iotta

import leo.datastructures.{Pretty, TPTP}

/** One-based index of an atom in a clausification. */
type AtomId = Int

/** A nonzero signed atom index. Its absolute value is a one-based atom identifier.
  * A negative value denotes negation. Both signs must be representable as Int.
  */
type Literal = Int

/** One-based position of a norm in the theory's declaration order. */
type NormIndex = Int

/** A named NXF declaration. Its text is obtained from the value's pretty printer. */
case class Annotated[+A <: Pretty](name: String, value: A)

/** Propositional NXF syntax. Atom names are stored without TPTP quoting. */
enum Formula extends Pretty {
  case Const(value: Boolean)
  case Atom(name: String)
  case Not(a: Formula)
  case And(a: Formula, b: Formula)
  case Or(a: Formula, b: Formula)
  case Implies(a: Formula, b: Formula)
  case ReverseImplies(a: Formula, b: Formula)
  case Iff(a: Formula, b: Formula)
  case Xor(a: Formula, b: Formula)
  case Nand(a: Formula, b: Formula)
  case Nor(a: Formula, b: Formula)

  /** Print a TPTP formula preserving its connectives and grouping. */
  override def pretty: String = this match {
    case Const(true) => "$true"
    case Const(false) => "$false"
    case Atom(name) => TPTP.convertStringToAtomicWord(name)
    case Not(a) => s"~ (${a.pretty})"
    case And(a, b) => s"(${a.pretty} & ${b.pretty})"
    case Or(a, b) => s"(${a.pretty} | ${b.pretty})"
    case Implies(a, b) => s"(${a.pretty} => ${b.pretty})"
    case ReverseImplies(a, b) => s"(${a.pretty} <= ${b.pretty})"
    case Iff(a, b) => s"(${a.pretty} <=> ${b.pretty})"
    case Xor(a, b) => s"(${a.pretty} <~> ${b.pretty})"
    case Nand(a, b) => s"(${a.pretty} ~& ${b.pretty})"
    case Nor(a, b) => s"(${a.pretty} ~| ${b.pretty})"
  }
}

/** A conditional norm with a propositional body and head. */
case class Norm(body: Formula, head: Formula) extends Pretty {
  /** Render the NXF norm application in body–head order. */
  override def pretty: String = "{$$norm} @ (" + body.pretty + ", " + head.pretty + ")"
}

/** The four output operators, classified by reasoning by cases and reuse of heads. */
enum OutOperator(val cases: Boolean, val reuse: Boolean) {
  case Out1 extends OutOperator(cases = false, reuse = false)
  case Out2 extends OutOperator(cases = true, reuse = false)
  case Out3 extends OutOperator(cases = false, reuse = true)
  case Out4 extends OutOperator(cases = true, reuse = true)
}

/** Membership in the full output, in some repair, or in every repair. */
enum OutputMode {
  case Unconstrained
  case Credulous(constraints: Vector[Formula])
  case Skeptical(constraints: Vector[Formula])
}

/** The output operator, throughput flag and interpretation of constraints. */
case class Logic(operator: OutOperator, throughput: Boolean, mode: OutputMode = OutputMode.Unconstrained) extends Pretty {
  /** Render the NXF logic specification with explicit throughput and any constraints. */
  override def pretty: String = {
    val op = operator match {
      case OutOperator.Out1 => "$$out1"
      case OutOperator.Out2 => "$$out2"
      case OutOperator.Out3 => "$$out3"
      case OutOperator.Out4 => "$$out4"
    }
    def constrained(kind: String, constraints: Vector[Formula]): String = {
      val formulas = constraints.iterator.map(_.pretty).mkString("[", ", ", "]")
      ", $$constrained == " + kind + ", $$constraints == " + formulas
    }
    val options = mode match {
      case OutputMode.Unconstrained => ""
      case OutputMode.Credulous(cs) => constrained("$$credulous", cs)
      case OutputMode.Skeptical(cs) => constrained("$$skeptical", cs)
    }
    "$$iol == [$$operator == " + op + ", $$throughput == $" + throughput + options + "]"
  }
}

/** A reasoning context shared by queries, with norms in declaration order. */
case class Theory(logic: Annotated[Logic], norms: Vector[Annotated[Norm]], inputs: Vector[Annotated[Formula]])

/** An NXF document with a theory and its conjectures in source order. */
case class Problem(theory: Theory, goals: Vector[Annotated[Formula]])
