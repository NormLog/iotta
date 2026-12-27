package org.leoprover.iotta


case class Annotated[A](name: String, text: String, value: A)

enum Formula {
  case Const(value: Boolean)
  case Atom(name: String)
  case Not(a: Formula)
  case And(a: Formula, b: Formula)
  case Or(a: Formula, b: Formula)
}

enum OutOperator(val cases: Boolean, val reuse: Boolean) {
  case Out1 extends OutOperator(cases = false, reuse = false)
  case Out2 extends OutOperator(cases = true, reuse = false)
  case Out3 extends OutOperator(cases = false, reuse = true)
  case Out4 extends OutOperator(cases = true, reuse = true)
}

enum OutputMode {
  case Unconstrained
  case Credulous(constraints: Vector[Formula])
  case Skeptical(constraints: Vector[Formula])
}

case class Logic(operator: OutOperator, throughput: Boolean, mode: OutputMode = OutputMode.Unconstrained)

case class Problem(logic: Annotated[Logic], norms: Vector[Annotated[(Formula, Formula)]],
                   inputs: Vector[Annotated[Formula]], goals: Vector[Annotated[Formula]])
