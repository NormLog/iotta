package net.aurelee.iotta

enum Rule:
  case Head, DeniedBody, Input, DeniedGoal
  case Reuse, ThroughputInput, Materialize
  case OutResolution, InResolution, CaseResolution, SelectorResolution

  def isResolution: Boolean = this match
    case OutResolution | InResolution | CaseResolution | SelectorResolution => true
    case Head | DeniedBody | Input | DeniedGoal | Reuse | ThroughputInput | Materialize => false

case class Split(input: Boolean, guard: Set[Int], clause: Set[Int])
case class Step(split: Split, rule: Rule, parents: Vector[Int], source: Option[String], marked: Boolean,
                support: Set[Int] = Set.empty, admissionWitness: Option[Int] = None)
sealed trait MembershipProof
case class Refutation(steps: Vector[Step], root: Int, witness: Int, selectors: Int, atoms: Vector[String])
  extends MembershipProof:
  def support: Set[Int] = steps(root).support

case class CredulousProof(terminal: Refutation, certificate: Feasibility) extends MembershipProof
enum BooleanRule:
  case Conflict(terminal: Refutation)
  case Deny(terminal: Refutation)
  case Extend(certificate: Feasibility, index: Int)
  case Resolve(left: Int, right: Int, pivot: Int)

case class BooleanStep(clause: Set[Int], rule: BooleanRule, marked: Boolean)
case class SkepticalProof(steps: Vector[BooleanStep], root: Int) extends MembershipProof
