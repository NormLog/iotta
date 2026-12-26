# IOtta for Scala

IOtta decides propositional I/O membership for out1–out4 and their throughput variants. It uses tagged split resolution and age/size selection. Set-of-support is enabled by default. For constrained output it uses norm-indexed split resolution for both credulous (full join) and skeptical (full meet) membership.

## Build and run

From this directory, with sbt and a JDK on PATH:

```sh
make
bin/iotta --sos --proof ../benchmarks/ai-act/core-23-out2-through-ordinary.p
bin/iotta --no-sos --timeout 10 ../benchmarks/ai-act/core-23-out4-plain-ordinary.p
make native
bin/iotta-native --help
```

The build pins Scala 3.9.0 and scala-tptp-parser 1.8.0. The JVM launcher bundles its dependencies. The native target uses sbt-native-image and requires a supported GraalVM toolchain and C compiler. The build was exercised on Linux with JDK 25. `make install DESTDIR=/path/to/bin` installs the JVM launcher.

Use a file path or `-` for UTF-8 NXF input. Each conjecture receives an SZS status. `--proof` emits a TSTP refutation for each theorem. A positive fractional `--timeout` limits the entire file, including input and proof output, after CLI startup. Exit codes are 0 for a completed decision, 124 for timeout, 2 for invalid or unsupported input, and 1 for exhausted stack space.

## Constrained output

The NXF logic declaration selects the mode and supplies the constraint formulas. For example, the following instance has a single repair. It keeps the second norm, so its skeptical output contains `q`.

```tptp
tff(l,logic,$$iol == [$$operator == $$out1, $$constrained == $$skeptical,
                      $$constraints == [~p]]).
tff(n,axiom,{$$norm} @ ($true,p)).
tff(m,axiom,{$$norm} @ ($true,q)).
tff(g,conjecture,q).
```

Use `$$credulous` for membership in some repair. The constraint list defaults to empty. An empty list still requires a consistent output. Omit both `$$constrained` and `$$constraints` for unconstrained output. If there are no repairs, every skeptical query succeeds and every credulous query fails.

Indexed resolution carries the original norm indices through each inference, including the output witness required to admit an empty input clause. A credulous proof contains a goal derivation and a feasibility certificate for its support. A skeptical proof resolves clauses supplied by Conflict, Extend and Deny. Certificates contain the retained and selected indices and Boolean valuations, with omitted atoms false. Certificate search can enumerate exponentially many norm sets. Both SoS settings and the file-wide timeout apply to constrained queries.

## Prover API

The `prover` subproject contains the search loops and their problem and proof types. The `runtime` subproject depends on `prover` and provides NXF parsing, TSTP rendering and the CLI. The example uses `runtime` to read a file. Each call to `decide` creates fresh search state.

`problem.logic` is an `Annotated[Logic]` carrying the declaration name, its text and its parsed value. The value holds the operator, throughput flag and output mode. The modes are `Unconstrained`, `Credulous(constraints)` and `Skeptical(constraints)`. Split proof steps identify their inference by a `Rule` enum value.

```scala
import net.aurelee.iotta.{Nxf, Prover}
import scala.io.Source
import scala.util.Using

val problem = Using.resource(Source.fromFile("problem.p", "UTF-8"))(Nxf.read)
val result = Prover.decide(problem, problem.goals.head, sos = true)
```

`Some(proof)` establishes membership. Its type is `Refutation`, `CredulousProof` or `SkepticalProof`, according to the declared mode. The original `Prover.prove` entry point returns a `Refutation` for unconstrained problems. `None` denotes completed negative search. The wall-clock timeout belongs to the executable.

## Differential checks

`make test` builds the JVM launcher, runs the API and proof-format regressions, and compares the unconstrained benchmark conjectures with the sibling Python executable and the expected SZS statuses in each problem, in both SoS modes. To run the same checks on a native build, use `python3 compare.py bin/iotta-native`. The comparison requires Python 3.10+.

To check a generated AI Act constrained corpus, pass the directory containing the NXF files to the benchmark runner:

```sh
sbt 'runtime/Test/runMain net.aurelee.iotta.BenchmarkCheck "/path/to/generated/rio" constrained-'
```

It compares each conjecture with the file's expected SZS status in both SoS modes, checks feasibility certificates and Boolean proof steps, and parses the emitted TSTP refutations. Use the prefix `core-` to run the unconstrained corpus.
