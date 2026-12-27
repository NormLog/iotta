package org.leoprover.iotta.tstp

import org.leoprover.iotta.prover.Rule
import org.leoprover.iotta.{Annotated, Formula, Problem}

/** Assigns proof-local identifiers to declarations and records their NXF provenance. */
private[tstp] final class TSTPSourceIndex(problem: Problem, goal: Annotated[Formula], file: String) {
  private val theory = problem.theory
  // Only the current conjecture belongs to this refutation.
  private val entries = Vector(theory.logic -> "logic") ++ theory.norms.map(_ -> "axiom") ++
    theory.inputs.map(_ -> "hypothesis") :+ (goal -> "conjecture")
  // Different TPTP roles may share a source name in the same file.
  private val ids = entries.zipWithIndex.map { case ((e, role), i) => (role, e.name) -> s"src_$i" }.toMap

  /** Proof identifier of the logic declaration. */
  val logic: String = ids(("logic", theory.logic.name))

  /** Proof identifier of the current goal. */
  val conjecture: String = ids(("conjecture", goal.name))

  /** Resolve a hypothesis name to its proof identifier. */
  def input(name: String): String = ids(("hypothesis", name))

  /** Resolve a norm name to its proof identifier. */
  def norm(name: String): String = ids(("axiom", name))

  /** Look up the declaration supplying an initial split clause. */
  def source(rule: Rule, name: String): String = rule match {
    case Rule.Input | Rule.ThroughputInput => input(name)
    case Rule.DeniedGoal => conjecture
    case Rule.Head | Rule.DeniedBody => norm(name)
    case _ => throw IllegalArgumentException(s"Derived rule $rule has no source declaration")
  }

  /** Render the selected proof identifiers in declaration order. */
  def declarations(used: Set[String]): Vector[String] = {
    val allNames = Vector(theory.logic.name) ++ theory.norms.map(_.name) ++
      theory.inputs.map(_.name) ++ problem.goals.map(_.name)
    val counts = allNames.groupMapReduce(identity)(_ => 1)(_ + _)

    def origin(role: String, name: String): String = {
      if (role == "conjecture" && !problem.goals.contains(goal)) return ""
      val path = TSTP.quote(file)
      val id = if (name.matches("[a-z][a-zA-Z0-9_]*|[0-9]+") || name.startsWith("'")) name else TSTP.quote(name)
      // A file-only reference avoids an ambiguous formula name.
      if (counts(name) == 1) s",file($path,$id)" else s",file($path)"
    }

    for ((e, role) <- entries; id = ids((role, e.name)) if used(id)) yield {
      s"tff($id,$role,${e.text}${origin(role, e.name)})."
    }
  }

  /** Render all sources for this conjecture. */
  def declarations: Vector[String] = declarations(ids.values.toSet)
}
