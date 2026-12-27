ThisBuild / scalaVersion := "3.9.0"
ThisBuild / organization := "org.leoprover"
ThisBuild / version := "0.1.0"

lazy val root = project.in(file(".")).aggregate(prover, runtime).settings(publish / skip := true)

lazy val prover = project.settings(
  name := "iotta-prover",

  libraryDependencies += "io.github.leoprover" %% "scala-tptp-parser" % "1.8.0",

  Compile / mainClass := Some("net.aurelee.iotta.Main"),
  assembly / mainClass := (Compile / mainClass).value,
  assembly / assemblyJarName := "iotta.jar",
  nativeImageOptions ++= Seq("-cp", (Runtime / fullClasspath).value.files.mkString(java.io.File.pathSeparator))
).dependsOn(runtime).enablePlugins(NativeImagePlugin)

lazy val runtime = project.settings(
  name := "iotta-lib",
  libraryDependencies += "io.github.leoprover" %% "scala-tptp-parser" % "1.8.0",
  libraryDependencies += "org.scalatest" %% "scalatest" % "3.2.20" % Test,
)
