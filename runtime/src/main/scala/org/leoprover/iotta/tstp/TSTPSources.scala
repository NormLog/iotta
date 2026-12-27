package org.leoprover.iotta.tstp

import org.leoprover.iotta.prover.Rule
import org.leoprover.iotta.{Annotated, Formula, Problem}

protected[tstp] class TSTPSources(p: Problem, goal: Annotated[Formula], file: String):
  private val entries = Vector(p.logic -> "logic") ++ p.norms.map(_ -> "axiom") ++
    p.inputs.map(_ -> "hypothesis") :+ (goal -> "conjecture")
  private val ids: Map[(String, String), String] = entries.zipWithIndex.map { case ((e, role), i) => (role, e.name) -> s"src_$i" }.toMap
  
  val logic: String = ids(("logic", p.logic.name))
  val conjecture: String = ids(("conjecture", goal.name))
  
  def input(n: String): String = ids(("hypothesis", n))
  def norm(n: String): String = ids(("axiom", n))
  def source(rule: Rule, n: String): String = rule match
    case Rule.Input | Rule.ThroughputInput => input(n)
    case Rule.DeniedGoal => conjecture
    case _ => norm(n)

  

  def declarations(used: Set[String]): Vector[String] =
    def quote(s: String) = "'" + s.replace("\\","\\\\").replace("'","\\'") + "'"
    val allNames = Vector(p.logic.name) ++ p.norms.map(_.name) ++ p.inputs.map(_.name) ++ p.goals.map(_.name)
    val counts = allNames.groupMapReduce(identity)(_ => 1)(_ + _)
    for (e, role) <- entries if used(e.name) yield
      val name = if e.name.matches("[a-z][a-zA-Z0-9_]*|[0-9]+") || e.name.startsWith("'") then e.name else quote(e.name)
      // Some benchmark files reuse a name in different roles. Cite the file alone
      // in that case; the declaration retains its formula, role and unique proof ID.
      val ref = if counts(e.name) == 1 then s"file(${quote(file)},$name)" else s"file(${quote(file)})"
      s"tff(${ids((role, e.name))},$role,${e.text},$ref)."
  def declarations: Vector[String] = declarations(entries.map(_._1.name).toSet)
