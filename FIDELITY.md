# Fidelity note: Theorem A of Kazhdan and Polishchuk against the Lean statements

Source: D. Kazhdan, A. Polishchuk, *Almost invariant subspaces and operators*, arXiv 2107.08085 (version 1 of
16 July 2021, the only version), Pure Appl. Math. Q. 19 (2023), 1975-1983. We read the arXiv PDF. Below, the clauses
of Theorem A are restated in our notation, not quoted.

Notation: `d(A, B) = dim A/(A ∩ B)`. In Lean, `(A y).submoduleOf (A x)` is `A_x ∩ A_y` as a subspace of `A_x`, so
`Module.rank K (A x ⧸ (A y).submoduleOf (A x))` is `d(A_x, A_y)`. `Module.rank` is a cardinal, so the dimension may be
infinite. `W.map (ρ g)` is `gW`.

## The Lean statements and their proofs

`Challenge/StatementFull.lean` imports Mathlib only and has five statements in the namespace `KPFull`, each with `sorry`.
(`Challenge/Statement.lean` has the five single-orbit statements of the first version of this repository; it is unchanged.)

| Id | Statement in `Challenge/StatementFull.lean` | Proved twin | File of the proof |
|---|---|---|---|
| S1 | `KPFull.kp_family_one_sided` | `KPFamilies.kp_family_one_sided` | `KPFull/Families.lean` |
| S2 | `KPFull.kp_family_finite_form` | `KPFullFinal.kp_family_finite_form` | `KPFull/FinalS2.lean` |
| S2' | `KPFull.kp_family_finite_form_sharp` | `KPFullFinal.kp_family_finite_form_sharp` | `KPFull/FinalS2.lean` |
| S3 | `KPFull.kp_single_orbit` | `KPFamilies.kp_single_orbit` | `KPFull/SingleOrbit.lean` |
| S4 | `KPFull.kp_family_canonical` | `KPFullFinal.kp_family_canonical` | `KPFull/FinalS2.lean` |

`Check/SameStatementFull.lean` checks for each line that the type of the statement and the type of the proved twin are equal
as Lean terms, up to the names of the universe parameters, and the kernel checks it again with an `example`.
`Check/AxiomsFull.lean` prints the axioms of each proved twin: `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`.
The proofs of S2, S2' and S4 use the theorems `KPFamilies.kp_family_export` and `KPFamilies.kp_family_export_linear` of
`KPFull/Families.lean`. They give the invariant `W` of S1 together with the first-order inequality (1) of `PROOF.md`,
Section 2. `KPFull/PartB.lean` (theorem `KPFull.PartB.partB`) turns that inequality into the finite sum of finite
intersections.

## 1. Theorem A, clause by clause

| # | Theorem A (restated) | Lean | Comparison |
|---|---|---|---|
| 1 | `V` is a vector space over a field `k` | `[DivisionRing K] [AddCommGroup V] [Module K V]` | **More general.** Every field is a division ring. The proof uses only the lattice of subspaces and the additivity of the dimension. |
| 2 | no condition on the dimension of `V` | no `FiniteDimensional`; dimensions are `Module.rank` | **Same.** |
| 3 | `X` is a collection of subspaces of `V` | a type `X` with `[MulAction G X]` and `A : X → Submodule K V` | **Equivalent.** From a collection: take `X` = the collection and `A` = the inclusion. From `A`: its image is a collection that `G` preserves, with the same hypotheses and conclusions. Repeated members change nothing, because `d(A_x, A_x) = 0`. |
| 4 | `G` is a group that acts linearly on `V` | `[Group G] (ρ : G →* (V ≃ₗ[K] V))` | **Same.** `G` can be finite or infinite, and the action need not be faithful. |
| 5 | `G` preserves the collection | `hA : ∀ g x, A (g • x) = (A x).map (ρ g)` | **Equivalent** (see row 3). |
| 6 | `r ≥ 1` | `(r : ℕ)` | **More general.** `r = 0` is allowed; then all members are equal. |
| 7 | `d(A_x, A_y) ≤ r` for all `x, y` | `hr : ∀ x y, Module.rank K (A x ⧸ (A y).submoduleOf (A x)) ≤ r` | **Same.** Both orders of `x, y` are in the hypothesis, as in the paper. |
| 8 | there is a `G`-invariant subspace `W` | `∃ W, ∀ g, W.map (ρ g) = W` | **Same.** |
| 9 | `W` is a finite sum of finite intersections of members | S2, S2', S4: `∃ S : Finset (Finset X), S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧ W = ⨆ s ∈ S, ⨅ x ∈ s, A x`, with `[Nonempty X]` | **Same in S2, S2', S4.** The sum has at least one summand, and each intersection has at least one member, so neither the empty sum `0` nor the empty intersection `V` is allowed. `[Nonempty X]` removes only the degenerate case `X = ∅`. **S1 and S3 do not ask for this clause.** |
| 10 | `d(W, A_x) ≤ r` | `∀ x, Module.rank K (W ⧸ (A x).submoduleOf W) ≤ r` | **Same**, for every `x`. |
| 11 | `d(A_x, W) ≤ r (r+1)^(r+1)` | S1, S3: `≤ r * (r + 1)`; S2: `≤ r ^ 2 * (r + 1)`; S2', S4: `≤ r * ∑ j ∈ Finset.Icc 1 r, ⌈((r : ℚ) + 1) / (j : ℚ)⌉₊` | **Smaller bound** in all forms: `r (r+1) ≤ r^2 (r+1) ≤ r (r+1)^(r+1)` for `r ≥ 1`, and `r K_r ≤ r^2 (r+1)` because `K_r ≤ r (r+1)`. Same side as in the paper. |

Two remarks on the printed statement. In the proof of the paper, one case gives `r (r+1)^r` and the other case gives
`r (r+1)^(r+1)`; the theorem states the larger one. In one case the paper first gets `W` as a sum of possibly infinitely
many intersections and then reduces it to a finite sum. The Lean statements ask for the finite sum directly.

## 2. The conjecture after Theorem A

The paper conjectures that the bound `r (r+1)^(r+1)` can be improved to a polynomial, possibly linear, function of `r`,
at least when `G` is finite.

| Part | Status here |
|---|---|
| polynomial, in the exact form of Theorem A | **Proved in Lean** for every group: S2 (`r^2 (r+1)`), S2' and S4 (`r K_r`). On paper (not in Lean): `r K_r = O(r^2 log r)`, because `K_r ≤ r (1 + 1/2 + ... + 1/r + 1)`. |
| polynomial, without the form of `W` | **Proved in Lean**: S1 (`r (r+1)`). |
| possibly linear, in the one-sided form of Theorem A | **False over every division ring, proved in Lean** (remark B1; section 7 below): for each prime power `q`, there is one orbit of a finite group with `r = q` and `d(A_x, W) = q^2 = r^2` when `2 ≠ 0` (`KPB1.kp_one_sided_not_linear`), and with `r = 2q` and `d(A_x, W) = 2q^2 = r^2/2` when `2 = 0` (`KPB1.kp_one_sided_not_linear_any`, `KPB1.kp_one_sided_not_linear_zmod_two`), for every invariant `W` with `d(W, A_x) ≤ r`. |
| linear, for the total error `δ = d(A_x, W) + d(W, A_x)` | Different statement, not in the paper. With any invariant `W`: true for families with `3r` (B3), and `2r` is false for families (B3). With `W` of the form of Theorem A: false, the total error can be at least `c r log r / log log r` (B4, paper); the matching upper bounds `2r − 1 + r (1 + ⌊log₂ 2r⌋)` for families and `(1 + o(1)) r log r / log log r` for finite orbits are **proved in Lean** (section 10). |

## 3. Lemma 2.1 and Theorem B

- **Lemma 2.1** (almost invariant operators `T : V → V'`). The printed hypothesis is `rk(gTg^{-1} − g) ≤ r`. This is a
  misprint: the proof uses `rk(gTg^{-1} − T) ≤ r`. The proof applies Theorem A to one orbit, the graphs of the
  operators `gTg^{-1}` in `V ⊕ V'`, and `V` can have any dimension. Lemma 2.1 is not stated or proved in this repository.
- **Theorem B** (Galois descent). Here a finite Galois group acts on `V_0 ⊗_k E` by `E`-semilinear maps. A linear
  statement over `k` would give bounds that depend on the degree `[E : k]`. S4 is the form that avoids this: it is stated
  over `E`, and every semilinear bijection that permutes the members acts on the lattice of `E`-subspaces. Theorem B is not
  stated or proved in this repository.

## 4. The Question of Section 3

The paper asks whether the explicit subspace `A_0` of its formula (3) satisfies a polynomial bound. Statement 4 of the
single-orbit case (`question_negative_complex` in `Challenge/Statement.lean`) shows in Lean that it does not, already for
`r = 1`. The new statements do not change this.

## 5. Summary

- **More general than the paper:** a division ring instead of a field (row 1); `r = 0` (row 6); the bound (row 11); in S4,
  invariance under every lattice automorphism that permutes the members, which covers semilinear actions.
- **Less general than the paper:** S1 and S3 do not give the form of `W` (row 9). S2, S2' and S4 assume `X ≠ ∅`
  (degenerate case only).
- **Equal:** any group, any dimension, families with any number of orbits, the same sides of both bounds, the same
  quantifiers (one `W` for all `x`, both bounds for every `x`).

Against the first version of this repository: its section "Relation to the original statement" listed four
restrictions (one orbit; `W` a minimizer; only a total error below `4r` for families; finite dimension for the one-sided
form). S1, S2, S2', S3 and S4 remove all four. `KPContains.almost_invariant_one_sided` (`Check/Contains.lean`) derives
the one-sided single-orbit statement `almost_invariant_one_sided` of `Challenge/Statement.lean` from S3.

## 6. What is machine-checked

Machine-checked (standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

- **Core subspace and submodule theorems:** S1, S2, S2', S3, S4, the theorems listed in `README.md` under "More Lean theorems", and the five single-orbit statements of `Challenge/Statement.lean` (checked by `Check/Axioms*.lean`, `Check/SameStatement*.lean`, and replayed in `leanchecker` / `lean4lean`; records in `logs/`).
- **Remark B1 (`KPLower/`, section 7):** the `2 ≠ 0` quadratic lower bound (`Challenge/StatementB1.lean`, checked by `Check/AxiomsB1.lean`, `Check/SameStatementB1.lean`, `leanchecker`, and `lean4lean`), and the characteristic-2 / characteristic-free quadratic lower bound in `KPLower/Char2LowerBound.lean` (axioms checked in CI by `Check/AxiomsLowerNew.lean`; `leanchecker` replay in `logs/dec11-kernel.log`; no `Challenge/` twin or `lean4lean` log).
- **Abstract finite-rank modular lattices (`KPLattice/`, section 8):** all theorems, with Mathlib-only statements in `Challenge/StatementLattice.lean` (checked by `Check/SameStatementLattice.lean` and `Check/AxiomsLattice.lean` in CI; `leanchecker` replay in `logs/dec11-kernel.log`; no `lean4lean` log).
- **Propositions 3.4 and 7.1 of the joint paper (`KPLower/PolishchukProps.lean`, section 9):** axioms checked in CI by `Check/AxiomsLowerNew.lean`; `leanchecker` replay in `logs/dec11-kernel.log`.
- **Corollary 5.5 and Theorem 6.3 of the joint paper (`KPFull/SIUpperBounds.lean`, section 10):** axioms checked in CI by `Check/AxiomsFullNew.lean`; `leanchecker` replay in `logs/dec11-kernel.log`.

Not machine-checked: B3, B5 and the lower bound of B4 in `REMARKS.md`, and the statements about Lemma 2.1 and Theorem B above.
(B2 is Proposition 3.4, section 9; the upper bounds of B4 are section 10.)

## 7. Remark B1 against the Lean statements

`Challenge/StatementB1.lean` (Mathlib only) states B1 and three consequences in the namespace `KPLower`; the proved twins
are `KPB1.*` in `KPLower/`. `Check/SameStatementB1.lean` checks that the types are equal as terms, and
`Check/AxiomsB1.lean` prints the axioms.

| # | B1 (`REMARKS.md`) | Lean (`KPLower.kp_one_sided_lower_bound`) | Comparison |
|---|---|---|---|
| 1 | `q` a prime power | `(q : ℕ) (hq : IsPrimePow q)` | **Same.** |
| 2 | a complex vector space | any division ring `K` with `(2 : K) ≠ 0`; `V` finite-dimensional | **More general** (contains `ℂ`). Characteristic 2 is proved separately in `KPLower/Char2LowerBound.lean` (see below). |
| 3 | a finite group acting linearly | `∃ (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (V ≃ₗ[K] V))` | **Same.** |
| 4 | one orbit with `d(A_x, A_y) ≤ r := q` | `∀ g, Module.rank K (A ⧸ (A.map (ρ g)).submoduleOf A) ≤ q` | **Same** as the hypothesis `hr` of S3 with `r = q` (one orbit: `d(gA, hA) = d(A, g⁻¹hA)`). |
| 5 | every invariant `W` with `d(W, A_x) ≤ r` | `∀ W, (∀ g, W.map (ρ g) = W) → Module.rank K (W ⧸ A.submoduleOf W) ≤ q → ...` | **Same** as the first two clauses of the conclusion of S3. |
| 6 | has `d(A_x, W) = q^2` | `Module.rank K (A ⧸ W.submoduleOf A) = (q ^ 2 : ℕ)` | **Same** (equality, as printed). |

The consequences: `KPLower.kp_one_sided_bound_ge_sq` takes as hypothesis the statement S3 with `f r` in place of
`r (r + 1)`, restricted to finite groups and finite-dimensional spaces over `K`, and concludes `q^2 ≤ f q` for every prime
power `q`; `KPLower.kp_one_sided_not_linear` says that no `f r = a r + b` satisfies this hypothesis. Restricting the
hypothesis to finite groups and finite dimension makes these negative statements stronger. The universes: `V` lies in the
universe of `K`, and `G : Type`.

### Characteristic 2 and characteristic-free theorems (`KPLower/Char2LowerBound.lean`)

Commit `9571f956` adds `KPLower/Char2LowerBound.lean`, closing the characteristic-2 case by replacing scalar coordinates
with two-dimensional stalks `K^2` on `P = PG(2, F_q)` and replacing sign changes with the finite wreath product
`(P → Perm (Fin 3)) ⋊ GL_3(F_q)`, where `Perm (Fin 3) ≅ GL_2(F_2)` acts on `K^2` via the three nonzero vectors of `F_2^2`
(a group action precisely when `(2 : K) = 0`). Each line gives a `2q`-almost-invariant subspace of dimension `2q^2`, the
only invariant subspaces are `0` and `V`, and `d(V, A) = 2(q + 1) > 2q`.

| Proved theorem in `KPLower/Char2LowerBound.lean` | Content |
|---|---|
| `KPB1.kp_one_sided_lower_bound_char2` | Over every division ring `K` with `(2 : K) = 0` and every prime power `q`, a finite group and finite-dimensional `V` with `d(A, gA) ≤ 2q` where every invariant `W` with `d(W, A) ≤ 2q` has `d(A, W) = 2q^2`. |
| `KPB1.kp_one_sided_bound_ge_sq_char2` | In characteristic 2, every valid second bound `f` in S3 satisfies `2q^2 ≤ f (2q)` for every prime power `q`. |
| `KPB1.kp_one_sided_lower_bound_any` | Characteristic-free: over every division ring `K` and every prime power `q`, there are `q ≤ r ≤ 2q` and `r^2 ≤ 2d` witnessing the quadratic one-sided lower bound. |
| `KPB1.kp_one_sided_bound_quadratic_any` | Over every division ring `K`, every valid second bound `f` in S3 satisfies `r^2 ≤ 2 f r` for some `q ≤ r ≤ 2q` (every prime power `q`). |
| `KPB1.kp_one_sided_not_linear_any` | No linear bound `a r + b` exists in S3 over any division ring `K`, already for finite groups and finite-dimensional spaces. |
| `KPB1.kp_one_sided_not_linear_zmod_two` | Specialization of `kp_one_sided_not_linear_any` to `F_2 = ZMod 2`. |

All six theorems depend only on `propext`, `Classical.choice`, and `Quot.sound` (`Check/AxiomsLowerNew.lean`, run in CI).
They do not have Mathlib-only twins in `Challenge/StatementB1.lean`; their statements use Mathlib definitions only.

## 8. Abstract finite-rank modular lattices (`KPLattice/`)

The folder `KPLattice/` formalizes the theorems for an abstract lattice `L` with a least element and an integer-valued
rank function `ρ : L → ℕ` satisfying `KPLattice.IsRankFn ρ` (`ρ ⊥ = 0`, strictly monotone, `+1` on covers, and the
valuation identity `ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y`), from which modularity and invariance of `ρ` under every order
automorphism are proved in Lean.

| File | Proved declarations | Content |
|---|---|---|
| `KPLattice/FiniteRank.lean` | `KPLattice.family_one_sided`, `KPLattice.single_orbit_one_sided`, `KPLattice.single_orbit_total`, `KPLattice.finite_group_total` | S1 (`r` and `r (r + 1)`), S3, single-orbit total distance `≤ 2r` for any group, and `|G| δ(a, w) ≤ 2 ∑_g d(a, g a)` for finite groups. |
| `KPLattice/PartBLattice.lean` | `KPLattice.family_finite_form`, `KPLattice.family_finite_form_cubic`, `KPLattice.family_canonical` | S2' (`r` and `r K_r`), S2 (`r` and `r^2 (r + 1)`), and S4 (canonical invariance under all order automorphisms permuting the members), in a bounded lattice. |

These files are built by CI and depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Mathlib-only statements.** `IsRankFn` and `KPFull.PartB.Kr` are definitions of ours, so `Challenge/StatementLattice.lean`
(namespace `KPLatticeStatement`) restates the theorems with `IsRankFn ρ` unfolded into its four fields and `K_r` written
as `∑ j ∈ Finset.Icc 1 r, ⌈((r : ℚ) + 1) / (j : ℚ)⌉₊` (the same expression as in S2'). The proved twins `KPLattice.Plain.*`
(`KPLattice/Statements.lean`) apply the theorems above to `⟨h0, hmono, hcov, hval⟩ : IsRankFn ρ` and rewrite with
`KPFull.PartB.Kr_eq_ceil`.

| Statement in `Challenge/StatementLattice.lean` | Proved twin | Derived from |
|---|---|---|
| `KPLatticeStatement.isModularLattice` | `KPLattice.Plain.isModularLattice` | `KPLattice.IsRankFn.isModularLattice` |
| `KPLatticeStatement.family_one_sided` | `KPLattice.Plain.family_one_sided` | `KPLattice.family_one_sided` (S1) |
| `KPLatticeStatement.single_orbit_one_sided` | `KPLattice.Plain.single_orbit_one_sided` | `KPLattice.single_orbit_one_sided` (S3) |
| `KPLatticeStatement.single_orbit_total` | `KPLattice.Plain.single_orbit_total` | `KPLattice.single_orbit_total` |
| `KPLatticeStatement.finite_group_total` | `KPLattice.Plain.finite_group_total` | `KPLattice.finite_group_total` |
| `KPLatticeStatement.family_finite_form` | `KPLattice.Plain.family_finite_form` | `KPLattice.family_finite_form` (S2') |
| `KPLatticeStatement.family_finite_form_cubic` | `KPLattice.Plain.family_finite_form_cubic` | `KPLattice.family_finite_form_cubic` (S2) |
| `KPLatticeStatement.family_canonical` | `KPLattice.Plain.family_canonical` | `KPLattice.family_canonical` (S4) |

`Check/SameStatementLattice.lean` checks that each statement and its twin are the same term (and again by the kernel),
and `Check/AxiomsLattice.lean` prints the axioms of the 17 theorems (the nine with `IsRankFn` and the eight twins).

## 9. Propositions 3.4 and 7.1 of the joint paper (`KPLower/PolishchukProps.lean`)

| Joint paper | Lean | Comparison |
|---|---|---|
| Prop. 3.4, complex representations of `GL_d(F_2)` ⋉ signs, `r = 2^(d−2)`: every subspace is at total distance `≥ 2r − 1` from some member | `prop_3_3_a` (division ring, `2 ≠ 0`), `prop_3_3_a_complex` | **More general** (any division ring with `2 ≠ 0`); every `W`, invariant or not. |
| Prop. 3.4, permutation module: invariant subspaces and their distances | `prop_3_3_b` (characteristic 0), `prop_3_3_b_complex` | **More general** (any division ring of characteristic 0). |
| Prop. 7.1, `r = 2`, every `A_m` has defect `≥ t − 1`, an invariant `X` at total distance 2 | `prop_6_1` (any field with `H ≤ Kˣ`, `|H| > t(t−1)`), `prop_6_1_complex` | **More general** (any such field). |

`Check/AxiomsLowerNew.lean` prints the axioms of the six theorems (three standard axioms). There is no `Challenge/` twin.

## 10. Corollary 5.5 and Theorem 6.3 of the joint paper (`KPFull/SIUpperBounds.lean`)

Numbering of the compiled joint paper (`almost_invariant_combined.pdf`): Corollary 5.5 is `cor:si-total-upper`, Theorem
6.3 is `thm:si-single-orbit-upper`.

| Joint paper | Lean | Comparison |
|---|---|---|
| Cor. 5.5: modular lattice, nonempty family, `d(a_x, a_y) ≤ r`, `r ≥ 1`; `H`-fixed finite join of finite meets `D` with `δ(D, a_x) ≤ 2r − 1 + r(1 + ⌊log₂ 2r⌋)` | `si_total_upper_canonical` (vector spaces, `D` fixed by every lattice automorphism permuting the members), `si_total_upper` (linear group actions), `si_total_upper_lattice` (submodule lattices of modules over any ring, lengths, any group of lattice automorphisms) | **Same bound**, split as `d(D, a_x) ≤ 2r − 1` and `d(a_x, D) ≤ r (1 + Nat.log 2 (2r))`, plus the sum; `Nat.log 2 n = ⌊log₂ n⌋` (`natLog_two_eq_floor_logb`). `r = 0` allowed. The lattice is a lattice of submodules, not an arbitrary modular lattice. |
| Thm. 6.3: `G` arbitrary, linear or semilinear action, finite orbit `G·A`, `d(A, gA) ≤ r`, `r ≥ 2`; for every `θ ∈ (0,1)` a `G`-invariant SI subspace `W` with `d(W, A) ≤ r/θ`, `d(A, W) ≤ r ⌈log(1 + r/(1−θ))/log(1/θ)⌉` | `si_single_orbit_upper` (linear), `si_single_orbit_upper_lattice` (lattice automorphisms: semilinear; modules over any ring) | **Same bounds** (`d(W, A) ≤ ⌊r/θ⌋₊`, equivalent for an integer); `r ≥ 2` not needed. `W = ∑_{s ∈ S} ⋂_{g ∈ s} gA`, `S` finite nonempty, each `s` nonempty. `W` is invariant under the whole group (the paper's `∑_C g_C J` with a choice of `g_C` is replaced by the sum of all finite intersections of members inside the maximizer, which is invariant). |
| Thm. 6.3, "in particular `δ(A, W) ≤ (1 + o(1)) r log r / log log r`" | `si_single_orbit_upper_asymptotic` | **Same**, as: for every `ε > 0` there is `r₀` such that for every `r ≥ r₀` and every such orbit, `δ(A, W) ≤ (1 + ε) r log r / log log r`. The proof takes `θ = (log r)^{−1/(1+ε/2)}` instead of the paper's `(log log r)^2 / log r`. |

`Check/AxiomsFullNew.lean` prints the axioms of the eight theorems (three standard axioms). There is no `Challenge/` twin.
