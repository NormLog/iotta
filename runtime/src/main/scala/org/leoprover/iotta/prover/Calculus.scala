package org.leoprover.iotta.prover

import leo.datastructures.Pretty

enum Rule extends Pretty {
  case Head, DeniedBody, Input, DeniedGoal
  case Reuse, ThroughputInput, Materialize
  case OutResolution, InResolution, CaseResolution, SelectorResolution

  def isResolution: Boolean = this match
    case OutResolution | InResolution | CaseResolution | SelectorResolution => true
    case Head | DeniedBody | Input | DeniedGoal | Reuse | ThroughputInput | Materialize => false

  override def pretty: String = this match
    case Rule.Head => "iotta_head"
    case Rule.DeniedBody => "iotta_denied_body"
    case Rule.Input => "iotta_input"
    case Rule.DeniedGoal => "iotta_denied_goal"
    case Rule.Reuse => "iotta_reuse"
    case Rule.ThroughputInput => "iotta_throughput_input"
    case Rule.Materialize => "iotta_materialize"
    case Rule.OutResolution => "iotta_out_resolution"
    case Rule.InResolution => "iotta_in_resolution"
    case Rule.CaseResolution => "iotta_case_resolution"
    case Rule.SelectorResolution => "iotta_selector_resolution"
}


case class Split(input: Boolean, guard: Set[Int], clause: Set[Int])
case class Step(split: Split, rule: Rule, parents: Vector[Int], source: Option[String], marked: Boolean,
                support: Set[Int] = Set.empty, admissionWitness: Option[Int] = None)

enum BooleanRule:
  case Conflict(terminal: Refutation)
  case Deny(terminal: Refutation)
  case Extend(certificate: Feasibility, index: Int)
  case Resolve(left: Int, right: Int, pivot: Int)
case class BooleanStep(clause: Set[Int], rule: BooleanRule, marked: Boolean)


sealed trait MembershipProof
case class Refutation(steps: Vector[Step], root: Int, witness: Int, selectors: Int, atoms: Vector[String])
  extends MembershipProof:
  def support: Set[Int] = steps(root).support
case class CredulousProof(terminal: Refutation, certificate: Feasibility) extends MembershipProof
case class SkepticalProof(steps: Vector[BooleanStep], root: Int) extends MembershipProof


