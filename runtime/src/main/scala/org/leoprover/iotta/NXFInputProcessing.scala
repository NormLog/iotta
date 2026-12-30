package org.leoprover.iotta

import scala.collection.mutable
import scala.io.Source

import leo.datastructures.TPTP
import leo.datastructures.TPTP.TFF
import leo.modules.input.TPTPParser

import Formula.*

/** Reads the propositional I/O fragment of NXF and translates it to library types. */
object NXFInputProcessing {

  /** The input uses a construct outside the supported fragment. */
  final class Unsupported(message: String) extends IllegalArgumentException(message)

  /** Parse all declarations. A theory with no conjectures can be queried separately.
    * Warn on stderr if a type declaration shares its name with a logical declaration.
    */
  final def apply(source: Source): Problem = {
    val norms = Vector.newBuilder[Annotated[Norm]]
    val inputs = Vector.newBuilder[Annotated[Formula]]
    val goals = Vector.newBuilder[Annotated[Formula]]
    val rolesByName = mutable.LinkedHashMap.empty[String, mutable.Set[String]]
    var logic = Option.empty[Annotated[Logic]]

    def addLogical(name: String, role: String, f: TFF.Formula): Unit = {
      role match {
        case "logic" =>
          require(logic.isEmpty, "Multiple logic declarations")
          logic = Some(Annotated(name, readLogic(f)))
        case "axiom" => f match {
          case TFF.NonclassicalPolyaryFormula(TFF.NonclassicalLongOperator("$$norm", None, Seq()), Seq(a, x)) =>
            norms += Annotated(name, Norm(formula(a), formula(x)))
          case _ => throw Unsupported("Expected a norm")
        }
        case "hypothesis" => inputs += Annotated(name, formula(f))
        case "conjecture" => goals += Annotated(name, formula(f))
        case _ => throw Unsupported(s"Unsupported role $role")
      }
    }

    TPTPParser.foreachEntry(source) {
      case TPTP.CommentEntry(_) => ()
      case TPTP.IncludeEntry(_, _) => throw Unsupported("Includes are unsupported")
      case TPTP.FormulaEntry(entry) =>
        val roles = rolesByName.getOrElseUpdate(entry.name, mutable.Set.empty[String])
        require(roles.add(entry.role), s"Duplicate ${entry.role} name: ${entry.name}")
        entry match {
          case TPTP.TFFAnnotated(name, role, TFF.Logical(f), _) => addLogical(name, role, f)
          case TPTP.TFFAnnotated(_, "type", TFF.Typing(_, typ), _) if typ.pretty == "$o" => ()
          case _ => throw Unsupported("Expected propositional NXF")
        }
    }
    val declaration = logic.getOrElse(throw IllegalArgumentException("Expected a logic declaration"))
    // Type declarations are discarded before TSTP source references are generated.
    for ((name, roles) <- rolesByName if roles.contains("type") && roles.size > 1) {
      Console.err.println(s"Warning: Type declaration '$name' shares its name with another declaration. " +
        "TSTP source references may be ambiguous.")
    }
    Problem(Theory(declaration, norms.result(), inputs.result()), goals.result())
  }

  /** Translate a propositional TFF formula without changing its connectives. */
  final def formula(f: TFF.Formula): Formula = f match {
    case TFF.AtomicFormula("$true", Seq()) => Const(true)
    case TFF.AtomicFormula("$false", Seq()) => Const(false)
    case TFF.AtomicFormula(a, Seq()) if !a.startsWith("$") =>
      // The parser retains outer quotes and already unescapes their contents.
      Atom(if (a.startsWith("'")) a.tail.init else a)
    case TFF.UnaryFormula(_, a) => Not(formula(a))
    case TFF.BinaryFormula(op, a, b) =>
      val x = formula(a)
      val y = formula(b)
      op match {
        case TFF.& => And(x, y)
        case TFF.| => Or(x, y)
        case TFF.Impl => Implies(x, y)
        case TFF.<= => ReverseImplies(x, y)
        case TFF.<=> => Iff(x, y)
        case TFF.<~> => Xor(x, y)
        case TFF.~& => Nand(x, y)
        case TFF.~| => Nor(x, y)
      }
    case _ => throw Unsupported(s"Expected propositional formula: ${f.pretty}")
  }

  /** Decode the I/O logic declaration independently of the order of its options. */
  final def readLogic(f: TFF.Formula): Logic = f match {
    case TFF.MetaIdentity(TFF.AtomicTerm("$$iol", Seq()), TFF.Tuple(opts)) =>
      val seen = mutable.Set.empty[String]
      var operator = Option.empty[OutOperator]
      var throughput = false
      var constrained = Option.empty[Vector[Formula] => OutputMode]
      var constraints = Vector.empty[Formula]
      opts.foreach {
        case TFF.FormulaTerm(TFF.MetaIdentity(TFF.AtomicTerm(k, Seq()), TFF.AtomicTerm(v, Seq()))) =>
          require(seen.add(k), s"Duplicate option $k")
          (k, v) match {
            case ("$$operator", "$$out1") => operator = Some(OutOperator.Out1)
            case ("$$operator", "$$out2") => operator = Some(OutOperator.Out2)
            case ("$$operator", "$$out3") => operator = Some(OutOperator.Out3)
            case ("$$operator", "$$out4") => operator = Some(OutOperator.Out4)
            case ("$$throughput", "$true" | "$false") => throughput = v == "$true"
            case ("$$constrained", "$$credulous") => constrained = Some(OutputMode.Credulous.apply)
            case ("$$constrained", "$$skeptical") => constrained = Some(OutputMode.Skeptical.apply)
            case _ => throw Unsupported(s"Unsupported option $k = $v")
          }
        case TFF.FormulaTerm(TFF.MetaIdentity(TFF.AtomicTerm("$$constraints", Seq()), TFF.Tuple(fs))) =>
          require(seen.add("$$constraints"), "Duplicate constraints")
          constraints = fs.iterator.map {
            case TFF.FormulaTerm(f) => formula(f)
            case TFF.AtomicTerm(n, Seq()) => formula(TFF.AtomicFormula(n, Seq()))
            case other => throw Unsupported(s"Expected propositional constraint: ${other.pretty}")
          }.toVector
        case other => throw Unsupported(s"Unsupported option: ${other.pretty}")
      }
      require(constrained.nonEmpty || !seen("$$constraints"), "$$constraints requires $$constrained")
      val mode = constrained.fold[OutputMode](OutputMode.Unconstrained)(build => build(constraints))
      Logic(operator.getOrElse(throw IllegalArgumentException("Expected an operator")), throughput, mode)
    case _ => throw Unsupported("Expected $$iol declaration")
  }
}
