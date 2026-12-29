# TSTP proofs in IOtta

Run `bin/iotta --proof receipt.p` on the [README example](README.md#usage).
IOtta prints an SZS status for each conjecture and a TSTP refutation for each
theorem. The Scala call `TSTP(problem, proof, file)` returns the same refutation
block, including the SZS delimiters. The examples below are excerpts with line
breaks added for readability.

The logic declaration determines the proof format. For constrained output, a
*repair* is an inclusion-maximal subset of the norms whose output on the
given input is consistent with the constraints.

| Output mode | What the proof establishes | Encoding |
|---|---|---|
| Unconstrained | The conjecture belongs to the output. | [Split clauses in CNF](#unconstrained-output) |
| Credulous | Some repair yields the conjecture. | [Indexed derivation and feasibility certificate](#credulous-output) |
| Skeptical | Every repair yields the conjecture. | [Boolean refutation over retained norms](#skeptical-output) |

## Reading a refutation

Each block starts with `% SZS output start Refutation for FILE#GOAL` and ends
with the corresponding `% SZS output end Refutation` marker. An entry has the
form `language(name,role,formula,source).` The source is optional.
IOtta uses `tff` for NXF declarations,
`cnf` for clauses and `fof` for first-order formulas. To read a proof backwards,
start at the final `$false` and follow the parent names in each source of the
form `inference(rule,info,[parents])`. Premises precede their conclusions.
IOtta omits unused derivation steps.

- `src_0` names the logic declaration. Norms, hypotheses and the current conjecture
  follow in that order. Norm indices start at **one**, in declaration order.
  Unconstrained proofs omit unused norm and input declarations. Indexed proofs
  include the entire theory.
- `file('receipt.p',n1)` identifies a source declaration. If several logical
  declarations share a name, IOtta cites only the file. IOtta discards type
  declarations during parsing and warns on stderr if one shares a name with
  a logical declaration. A goal supplied through the API and absent from the
  document has no file reference.
- `c0`, `c1`, … are original split step identifiers and can have gaps. Indexed
  proofs use consecutive identifiers `d0`, `d1`, … across all embedded derivations,
  certificates and Boolean clauses. Identifiers are local to a block.
- Generated symbols normally start with `io_`. IOtta appends `x_` to the prefix
  until it is fresh for the problem and the current goal.

`status(thm)` marks a classical consequence of the displayed parents.
`status(cth)` marks the negation of the conjecture. IOtta-specific inferences
without a status require the rule interpretation given below. In particular,
a resolution step on encoded CNF clauses carries `status(thm)`, whereas a step
between first-order records of split clauses requires the split calculus.

## Split clauses and rules

Write $[G \mid C]_{\mathrm{in}}$ or $[G \mid C]_{\mathrm{out}}$ for a split clause.
$G$ is a disjunction of signed norm selectors and $C$ a propositional clause.
A split clause is *active* if $C$ is empty and *empty* if both components are
empty. An empty output split clause closes a derivation directly. An empty
input split clause requires an *output witness*, i.e. an active output split
clause. Its guard may be nonempty.

Let $(A_i,X_i)$ be norm $i$, with body $A_i$, head $X_i$ and selector $s_i$.
The table specifies the ordinary parents in their printed order. $L$ denotes
the logic declaration. Each clausification rule produces one split clause per
CNF clause of the indicated formula.

| Inference | Parents | Conclusion |
|---|---|---|
| `iotta_head` | $L$, norm $i$ | Output clause of $X_i$ guarded by $\neg s_i$. |
| `iotta_denied_body` | $L$, norm $i$ | Input clause of $\neg A_i$ guarded by $s_i$. |
| `iotta_input` | $L$, hypothesis | Unguarded input clause of the hypothesis. |
| `iotta_denied_goal` | $L$, `denial` for unconstrained output. See [indexed derivations](#indexed-derivations) for constrained output. | Unguarded output clause of the negated query. |
| `iotta_throughput_input` | $L$, hypothesis | With throughput, an unguarded output clause taken directly from the hypothesis. |
| `iotta_reuse` | $L$, initial head | Copy the head to the input side with its guard for `out3` and `out4`. |
| `iotta_materialize` | $L$, denied body, head of the same norm | Unguarded output clause of $A_i \Rightarrow X_i$ for `out2` and `out4` with throughput. |
| `iotta_out_resolution` | Two output clauses | Resolve on a propositional atom and take the union of the guards. |
| `iotta_in_resolution` | Two input clauses | As above on the input side, with at most one positive selector in the resulting guard. |
| `iotta_case_resolution` | Two input clauses | Input resolution with several positive selectors, for `out2` and `out4`. |
| `iotta_selector_resolution` | Two active clauses, possibly on different sides | Resolve their guards on a selector. The result is an active input clause. |

Resolution lists the left premise first. The pivot is implicit in the parents
and conclusion. An [admission witness](#admission-witnesses) can supply an
additional parent in an indexed proof.

## Unconstrained output

`negate_conjecture` derives `denial` from the conjecture. Comments give the
numbering of atoms and selectors. For example, atom 3 has distinct symbols
`io_in_3` and `io_out_3`, so complementary propositional literals on different
sides cannot resolve. Both sides use the same selector `io_s2` for norm 2.

An output split clause becomes the disjunction of its guard and its output
literals. An input split clause has the additional positive literal
`io_all_selected`. This *gate* ensures that even an empty input split clause
alone does not yield `$false`.

In `receipt.p`, `io_out_3` represents `send_receipt`. Resolving the second
norm's head with the negated goal produces the output witness `c9`.

```tptp
tff(denial,negated_conjecture,~ (send_receipt),
    inference(negate_conjecture,[status(cth)],[src_4])).
cnf(c3,plain,(~ io_s2 | io_out_3),inference(iotta_head,[],[src_0,src_2])).
cnf(c7,plain,(~ io_out_3),inference(iotta_denied_goal,[],[src_0,denial])).
cnf(c9,plain,(~ io_s2),inference(iotta_out_resolution,[status(thm)],[c3,c7])).
```

For an input root, `gate_def` defines the gate as the conjunction of **all**
selectors (`$true` for no norms). The witness guard contains only negative
selectors, so it contradicts that conjunction. Here `c9` serves both as a
selector-resolution premise and as the witness for `iotta_open_input`.
The empty input split clause `c12` encodes the gate, and `open_input`
derives its negation.

```tptp
fof(gate_def,definition,(io_all_selected <=> (io_s1 & io_s2)),introduced(definition)).
cnf(c11,plain,(io_all_selected | io_s2),
    inference(iotta_selector_resolution,[status(thm)],[c10,c8])).
cnf(c12,plain,(io_all_selected),
    inference(iotta_selector_resolution,[status(thm)],[c11,c9])).
cnf(open_input,plain,~ io_all_selected,
    inference(iotta_open_input,[status(thm)],[gate_def,c9])).
cnf(refutation,plain,$false,inference(resolution,[status(thm)],[c12,open_input])).
```

An empty output root already encodes `$false`. In this case IOtta omits the
gate definition and the two final inferences.

## Indexed derivations

Both constrained modes start with `iotta_deny_membership`. Its parents are the
logic declaration and the conjecture. Its conclusion `denial` is `~ io_member`,
where `io_member` stands for membership under the specified mode and constraints.

A split clause is recorded as a ground FOF atom `io_indexed(Q,K,D,G,C)`.

| Field | Meaning |
|---|---|
| `Q` | `io_goal` for the conjecture or `io_conflict` for the negation of the conjunction of the constraints. |
| `K` | Norm support of this derivation, a set of norm indices. |
| `D` | `io_input` or `io_output`. |
| `G` | List of signed selectors, e.g. `io_neg(io_n1)` for $\neg s_1$. |
| `C` | List of signed propositional atoms, e.g. `io_pos('io_atom_paid')` for `paid`. |

`io_nil` is the empty list and `io_cons(x,xs)` prepends `x` to `xs`.
Norm sets list `io_n1`, `io_n2`, … in increasing index order. `io_pos` and
`io_neg` encode the signs of both selector and propositional literals.

The **support** records which norms were used. A head or denied body of
norm $i$ contributes $\{i\}$. Other sources contribute the empty set.
Derived steps take the union of premise supports, including any admission
witness. The **guard** records which selector literals remain. Resolving
away a selector preserves its norm's contribution to the support.

For `io_goal`, `iotta_denied_goal` cites the logic and conjecture declarations.
For `io_conflict` it cites only the logic declaration and clausifies the
conjunction of the constraints. The empty conjunction is `$true`.

### Admission witnesses

For the credulous version of `receipt.p`, add `$$constrained == $$credulous`
and `$$constraints == [~send_receipt]` to the logic options. Replace the two
conjectures with `tff(g3,conjecture,issue_receipt).` The output witness `d4`
has guard $\neg s_1$. The input premise `d5` has guard $s_1$.

```tptp
fof(d4,plain,(io_indexed(io_goal,io_cons(io_n1,io_nil),io_output,
    io_cons(io_neg(io_n1),io_nil),io_nil)),inference(iotta_out_resolution,[],[d0,d3])).
fof(d5,plain,(io_indexed(io_goal,io_cons(io_n1,io_nil),io_input,
    io_cons(io_pos(io_n1),io_nil),io_nil)),inference(iotta_in_resolution,[],[d1,d2])).
fof(d6,plain,(io_indexed(io_goal,io_cons(io_n1,io_nil),io_input,io_nil,io_nil)),
    inference(iotta_selector_resolution,[admission_witness(d4)],[d5,d4])).
fof(d7,plain,(io_closed(io_goal,io_cons(io_n1,io_nil))),inference(iotta_close,[],[d6])).
```

The annotation `admission_witness(d4)` on `d6` identifies `d4` as the witness.
The identifier `d4` occurs **once** in the parent list. A witness that is already
a premise keeps its position. Otherwise IOtta appends it after the ordinary parents.
In a different proof, `inference(iotta_input,[admission_witness(d2)],[src_0,src_2,d2])`
admits an empty input from a hypothesis using the independent witness `d2`.

`iotta_close` takes the empty split clause as its sole parent and records
`io_closed(Q,K)`. For `io_goal`, $K$ suffices to derive the conjecture. For
`io_conflict`, the output of $K$ is inconsistent with the constraints.

### Feasibility certificates

`iotta_feas` records `io_feas(R,S,V,W)`. Its parents are the logic declaration,
all hypotheses in input order and the norms in $R$ in increasing index order.
$R$ is the retained norm set and $S \subseteq R$ selects the heads used in the
certificate. Each valuation lists its true atoms. All unlisted atoms are false.

- The output valuation $V$ satisfies the constraints and the heads selected by $S$.
  With throughput it also satisfies the input. For `out2` and `out4` with
  throughput it additionally satisfies $A_i \Rightarrow X_i$ for every $i \in R$.
- $W$ lists valuations for the omitted indices $R \setminus S$. Each satisfies
  the input and, with reuse, the heads selected by $S$. For `out1` and `out3`
  there is one valuation per omitted index, in increasing order, falsifying
  that norm's body. For `out2` and `out4` a single valuation falsifies all
  omitted bodies jointly. If $S=R$, $W$ is empty in every mode.

In the fourth argument, `io_nil` means no omission valuations, while
`io_cons(io_nil,io_nil)` means one valuation assigning every atom false.
The Scala method `certificate.verifies(theory)` checks feasibility of $R$ using
the supplied valuations. Maximality is a separate condition on repairs.

## Credulous output

In the example, `d7` establishes the goal with support $\{1\}$. The certificate
`d8` retains and selects norm 1. Its output valuation makes only `issue_receipt`
true. No omission valuations are needed.

```tptp
fof(d8,plain,(io_feas(io_cons(io_n1,io_nil),io_cons(io_n1,io_nil),
    io_cons('io_atom_issue_receipt',io_nil),io_nil)),inference(iotta_feas,[],[src_0,src_3,src_1])).
fof(d9,plain,(io_member),inference(iotta_cred,[],[d7,d8])).
fof(d10,plain,($false),inference(resolution,[status(thm)],[d9,denial])).
```

`iotta_cred` takes the closed goal derivation followed by the certificate for
the same set of norms ($R=K$). A feasible support extends to a repair, and
adding norms preserves the derivation. Thus `io_member` follows. Classical
resolution with `denial` closes the refutation.

## Skeptical output

Under `denial`, a counterexample would be a repair that fails to yield the
conjecture. The Boolean atom `io_u1` means that this candidate retains norm 1.
In general, $u_i$ denotes retention of norm $i$, independently of the selector
$s_i$ used inside a split derivation. Let $U$ be the set of all norm indices.

Each of the following CNF inferences cites the indicated evidence first and
`denial` second.

| Inference | Evidence | Boolean clause | Effect |
|---|---|---|---|
| `iotta_conflict` | `io_closed(io_conflict,K)` | $\bigvee_{i\in K}\neg u_i$ | Exclude every superset of a conflict. |
| `iotta_deny` | `io_closed(io_goal,K)` | $\bigvee_{i\in K}\neg u_i$ | Exclude every superset of a goal support. |
| `iotta_extend` | `io_feas(R,S,V,W)`, choosing $i\in R$ | $u_i \lor \bigvee_{j\in U\setminus R}u_j$ | Exclude subsets of $R$ that omit $i$, since they cannot be maximal. |

An empty disjunction is `$false`. Several `iotta_extend` steps may cite the
same certificate. In each such clause, $i$ is the only index from $R$.

For example, take `out1` with norms $(\top,p)$ and $(\top,q)$, no input,
constraint $\neg p$ and conjecture $q$. Certificate `d0` establishes feasibility
of $\{2\}$, so the empty set cannot be maximal. The closed derivations `d7`
and `d14` show that norm 2 yields $q$ and norm 1 causes a conflict, respectively.
The three resulting clauses exclude every candidate.

```tptp
cnf(d1,plain,(io_u1 | io_u2),inference(iotta_extend,[],[d0,denial])).
cnf(d8,plain,(~ io_u2),inference(iotta_deny,[],[d7,denial])).
cnf(d15,plain,(~ io_u1),inference(iotta_conflict,[],[d14,denial])).
cnf(d16,plain,(io_u1),inference(resolution,[status(thm)],[d8,d1])).
cnf(d17,plain,($false),inference(resolution,[status(thm)],[d16,d15])).
fof(d18,plain,($false),inference(iotta_skep,[],[d17])).
```

`resolution` is ordinary binary resolution on retention literals.
`iotta_skep` cites the resulting empty Boolean clause to conclude the
membership refutation.
