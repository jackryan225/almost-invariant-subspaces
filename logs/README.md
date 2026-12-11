# Build record

`clean-build.log` is the record of one run on 25 November 2026: this repository was copied to an empty folder and built
with Lean 4.34.1 and the pinned Mathlib. The machine name and the home folder are replaced by `<host>` and `<home>`.

| Step in the log | Command | Result |
|---|---|---|
| 0 | checksums of the source files | equal |
| 1 | `lake exe cache get && lake build` | exit 0 |
| 2 | `lake env lean Check/Axioms.lean` | 11 results, each with `propext`, `Classical.choice`, `Quot.sound` only |
| 3 | `lake env lean Check/AxiomsFull.lean` | 9 results, each with the same three axioms only |
| 4 | `lake build Challenge`, then `Check/SameStatement.lean` and `Check/SameStatementFull.lean` | each statement is equal to its proved twin, as terms; no `sorryAx` |
| 5 | `lake env lean Check/Contains.lean` | exit 0; 2 results with the same three axioms only |
| 6 | search for `sorry`, `native_decide` and `axiom` in the proof files | no line |
| 7 | `lake env leanchecker` on the ten proof modules | exit 0 |
| last | `lean4export`, then `lean4lean`, for the five single-orbit theorems and for the five theorems of the full statement | 53073 and 19247 declarations checked; the only axioms in the exports are the same three |

`leanchecker` comes with Lean and checks the compiled proofs again with the kernel. `lean4lean` is a kernel written in
Lean, a separate program.

## Remark B1 (the lower bound), added 25 November 2026

`b1-ci.log` is the record of the full check of this repository with the files of remark B1 (`KPLower/`,
`Challenge/StatementB1.lean`, `Check/AxiomsB1.lean`, `Check/SameStatementB1.lean`): checksums of the new files, `lake build`
(exit 0), the search for `sorry` (none), the axiom checks (the four theorems of B1 use `propext`, `Classical.choice`,
`Quot.sound` only), the same-statement checks, and `Check/Contains.lean`.

`b1-kernel.log` is the record of the kernel replays for B1: `leanchecker` on the eleven modules of B1 and its statement file
(0 failures), then `lean4export` and `lean4lean` for the four theorems of B1 (27809 declarations checked; the only axioms in
the export are the same three). The machine name and the home folder are replaced by `<host>` and `<home>`.

## 11 December 2026: `KPFull.SIUpperBounds`, `KPLattice` statements, new axiom checks

`dec11-ci.log` is the record of the full check on branch `char2-lower-bound-dec2026` (HEAD `0ee225c4` plus the working-tree
changes listed in the log, which are the commit that follows it): checksums of the new and changed Lean files, `lake build`
of all default targets (`AlmostInvariant`, `KPFull`, `KPLower`, `KPLattice`; 8953 jobs, exit 0), `lake build Challenge`
(exit 0), the search for `sorry`, `admit`, `native_decide` and `axiom` in the proof files (none), every `Check/Axioms*.lean`
file and `Check/Contains.lean`, and every `Check/SameStatement*.lean` file.

| File | Results | Each with `propext`, `Classical.choice`, `Quot.sound` only |
|---|---|---|
| `Check/Axioms.lean` | 11 | yes (one output line is wrapped) |
| `Check/AxiomsFull.lean` | 9 | yes |
| `Check/AxiomsB1.lean` | 4 | yes |
| `Check/AxiomsFullNew.lean` (Corollary 5.5, Theorem 6.3) | 8 | yes |
| `Check/AxiomsLowerNew.lean` (characteristic 2, Propositions 3.3, 6.1) | 12 | yes |
| `Check/AxiomsLattice.lean` (`KPLattice`) | 17 | yes |
| `Check/Contains.lean` | 2 | yes |

`Check/SameStatement.lean`, `Check/SameStatementFull.lean`, `Check/SameStatementB1.lean` and
`Check/SameStatementLattice.lean` all exit 0.

`dec11-kernel.log` is the record of the `leanchecker` kernel replays: the nine `KPLower` modules (including
`KPLower.Char2LowerBound` and `KPLower.PolishchukProps`), the four `KPLattice` modules (including `KPLattice.Statements`),
`KPFull.SIUpperBounds`, and `Challenge.StatementLattice`; each run has exit code 0. No `lean4lean` replay was run for these
modules. The machine name and the home folder are replaced by `<host>` and `<home>`.
