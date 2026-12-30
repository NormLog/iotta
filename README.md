IOtta
=====
*An automated theorem prover for propositional input/output logic*

IOtta uses split resolution to decide whether a conjecture $\varphi$ belongs to the output
$\mathrm{out}(N,I)$ of a set of norms $N$ given an input $I$. It supports all four standard
output operations, throughput, and credulous and skeptical reasoning under constraints.

## Install

With a JDK and sbt on your path, run `make` to build `bin/iotta` (tested with JDK 25).

- `make install` copies the executable to `~/bin` or the directory specified by `DESTDIR`.
- `make native` builds `bin/iotta-native` using GraalVM Native Image and a C compiler.
- `make test` runs the regression tests.

## Usage

`bin/iotta [options] FILE` reads a UTF-8 problem in propositional TPTP NXF. Use `-` for
standard input.

Save the following problem as `receipt.p`.

```tptp
tff(io, logic,      $$iol == [$$operator == $$out3]).
tff(n1, axiom,      {$$norm} @ (paid, issue_receipt)).
tff(n2, axiom,      {$$norm} @ (issue_receipt, send_receipt)).
tff(i,  hypothesis, paid).
tff(g1, conjecture, send_receipt).
tff(g2, conjecture, paid).
```

`bin/iotta receipt.p` reports one SZS status per conjecture and exits with code `0`
because it decided both conjectures.

```text
% SZS status Theorem for receipt.p#g1
% SZS status CounterSatisfiable for receipt.p#g2
```

Under `$$out3` the head of `n1` can activate `n2`. Thus `send_receipt` belongs to the
output. Adding `$$throughput == $true` to the logic specification also puts `paid`
in the output.

### TPTP NXF input format

IOtta reads declarations of the form `tff(name, role, content).` Names must be unique
within each role. A problem contains exactly one `logic` declaration for `$$iol`.

- Each `axiom` represents one norm `{$$norm} @ (body, head)`. Use `$true` as the body of an unconditional norm.
- The `hypothesis` declarations form the input. Without hypotheses the input is empty.
- Each `conjecture` is a separate query. The CLI requires at least one conjecture.

Norm bodies and heads, hypotheses, conjectures and constraints are propositional formulas.
Use atoms such as `paid` or `'order received'`, the constants `$true` and `$false`, and
the connectives `~`, `&`, `|`, `=>`, `<=`, `<=>`, `<~>`, `~&` and `~|`.
Type declarations such as `tff(paid_type, type, paid: $o).` are optional. Includes are unsupported.

The logic specification has the form `$$iol == [parameter == value, ...]`.
Parameters may occur in any order, each at most once.

| Parameter | Accepted values and meaning | Default |
|---|---|---|
| `$$operator` | `$$out1` (simple-minded), `$$out2` (reasoning by cases), `$$out3` (reuse), `$$out4` (both cases and reuse) | Required |
| `$$throughput` | `$true` includes the input in the output. `$false` disables throughput. | `$false` |
| `$$constrained` | `$$credulous` requires membership in the output of some repair, `$$skeptical` in that of every repair. | Unconstrained |
| `$$constraints` | A list of formulas that must be jointly consistent with the output. Requires `$$constrained`. | `[]` |

A *repair* is an inclusion-maximal subset of the norms whose output is consistent
with the constraints. Even an empty constraint list requires a consistent output
in constrained mode. If there are no repairs, every skeptical query succeeds and
every credulous query fails.

For a credulous query, replace the `logic` declaration in `receipt.p` with the following one.

```tptp
tff(io, logic, $$iol == [
    $$operator    == $$out3,
    $$constrained == $$credulous,
    $$constraints == [~send_receipt]
]).
```

The repairs are `{n1}` and `{n2}`. Only `{n1}` yields `issue_receipt`, so the additional
conjecture `tff(g3, conjecture, issue_receipt).` succeeds under `$$credulous` and
fails under `$$skeptical`.

### Command-line options

| Option | Effect |
|---|---|
| `--proof` | Print a [TSTP refutation](PROOFS.md) immediately after each `Theorem` status. |
| `--timeout SECONDS` | Limit wall-clock time for the whole file, including I/O. Fractions are allowed. Default is `0` (unlimited). |
| `--sos`, `--no-sos` | Enable or disable set-of-support search (on by default). |
| `--strategy age-size` | Select four minimum-weight clauses, then the oldest (only strategy). |
| `--version` | Show the IOtta version and exit. No input file is required. |
| `-h`, `--help` | Show usage. |

### Multiple conjectures, SZS statuses and exit codes

IOtta checks conjectures one at a time in declaration order. Each search starts
from the same logic, norms and input. Derived clauses are local to that search.
IOtta prints `% SZS status STATUS for FILE#NAME` for each result, using
`stdin#NAME` for standard input. There is no aggregate SZS status.

**One exit code applies to the whole file.** If IOtta decides all conjectures,
it exits with `0` for any combination of `Theorem` and `CounterSatisfiable`.

| SZS status | Exit code | Meaning |
|---|---:|---|
| `Theorem` | `0` | The conjecture belongs to the specified output. |
| `CounterSatisfiable` | `0` | The conjecture is outside the specified output. |
| `Timeout` | `124` | The time limit expired during input or search. |
| `Inappropriate` | `2` | The problem uses an unsupported NXF construct. |
| `InputError` | `2` | Invalid arguments or input, or an I/O error. |
| `ResourceOut` | `1` | IOtta exhausted the call stack. |

All conjectures share the time limit. If it expires during parsing, IOtta reports
`Timeout` once for the file. During search, it reports `Timeout` for the current
conjecture and each remaining conjecture. Earlier results remain valid, and the
process exits with `124` in either case. Blocked output can delay timeout handling.

## Scala library

Run `sbt runtime/publishLocal` in the IOtta directory and add the following to your project's `build.sbt`.

```scala
scalaVersion := "3.9.0"
libraryDependencies += "org.leoprover" %% "iotta-lib" % "0.1.0"
```

Save this example as `src/main/scala/Check.scala`. Place `receipt.p` in your project
directory and run `sbt "run receipt.p"` there.

```scala
import org.leoprover.iotta.*
import org.leoprover.iotta.prover.Prover
import org.leoprover.iotta.tstp.TSTP
import scala.io.Source
import scala.util.Using

@main def check(file: String): Unit = {
  val problem = Using.resource(Source.fromFile(file, "UTF-8"))(NXFInputProcessing.apply)
  for (goal <- problem.goals) {
    Prover.prove(problem.theory, goal) match {
      case Some(proof) => println(TSTP(problem, proof, file))
      case None => println(goal.name + " is outside the output.")
    }
  }
}
```

`Prover.prove(theory, goal, sos = true)` returns `Option[MembershipProof]` and leaves
timeout handling to the caller. The package `org.leoprover.iotta.calculus` defines
the inference rules, proof types and feasibility certificates.

A `Theory` contains the logic, norms and inputs.
You can parse a file without conjectures and supply a goal such as
`Annotated("g3", Formula.Atom("issue_receipt"))` directly.

To check feasibility, import `org.leoprover.iotta.prover.FeasibilitySearch` and call
`FeasibilitySearch.find(theory, retained)`. The argument `retained` is a
`Set[NormIndex]`. Norms are numbered from 1 in declaration order. The method
returns `Some(certificate)` if the retained norms are feasible and `None` otherwise.

Run `sbt runtime/doc` in the IOtta directory to generate the API documentation.

## License

Copyright © 2026 Alexander Steen. IOtta is distributed under the [MIT License](LICENSE).
