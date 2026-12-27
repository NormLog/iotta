package org.leoprover.iotta

/** One-based index of an atom in a clausification. */
type AtomId = Int

/** A signed atom index. A negative value denotes negation. */
type Literal = Int

/** One-based position of a norm in the theory's declaration order. */
type NormIndex = Int

/** A declaration with its NXF name, formula text and internal representation. */
case class Annotated[A](name: String, text: String, value: A)

/** Propositional syntax after elimination of derived connectives. */
enum Formula {
  case Const(value: Boolean)
  case Atom(name: String)
  case Not(a: Formula)
  case And(a: Formula, b: Formula)
  case Or(a: Formula, b: Formula)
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
case class Logic(operator: OutOperator, throughput: Boolean, mode: OutputMode = OutputMode.Unconstrained)

/** A reasoning context shared by queries. Each norm pairs its body with its head. */
case class Theory(logic: Annotated[Logic], norms: Vector[Annotated[(Formula, Formula)]],
                  inputs: Vector[Annotated[Formula]])

/** An NXF document with a theory and its conjectures in source order. */
case class Problem(theory: Theory, goals: Vector[Annotated[Formula]])
