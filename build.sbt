ThisBuild / scalaVersion := "3.9.0"
ThisBuild / scalacOptions += "-no-indent"
ThisBuild / organization := "org.leoprover"
ThisBuild / version := "1.0"

lazy val tptpParser = "io.github.leoprover" %% "scala-tptp-parser" % "1.8.0"

lazy val root = project.in(file(".")).aggregate(prover, runtime).settings(publish / skip := true)

lazy val prover = project.settings(
  name := "iotta-prover",
  libraryDependencies += tptpParser,

  Compile / sourceGenerators += Def.task {
    val file = (Compile / sourceManaged).value / "BuildInfo.scala"
    IO.write(file,
      s"""package org.leoprover.iotta
         |
         |private[iotta] object BuildInfo {
         |  val version: String = "${version.value}"
         |}
         |""".stripMargin)
    Seq(file)
  }.taskValue,

  Compile / mainClass := Some("org.leoprover.iotta.Main"),
  assembly / mainClass := (Compile / mainClass).value,
  assembly / assemblyOutputPath := target.value / "iotta.jar",
  nativeImageOptions ++= Seq("-cp", (Runtime / fullClasspath).value.files.mkString(java.io.File.pathSeparator))
).dependsOn(runtime).enablePlugins(NativeImagePlugin)

lazy val runtime = project.settings(
  name := "iotta-lib",
  libraryDependencies += tptpParser,
  libraryDependencies += "org.scalatest" %% "scalatest" % "3.2.20" % Test,
)
