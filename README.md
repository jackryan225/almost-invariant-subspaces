# Almost invariant subspaces are close to invariant subspaces, in Lean 4

**Machine-checked proofs of Theorem A of Kazhdan and Polishchuk in its original form, for every group and every dimension,
with the bound `r (r+1)^(r+1)` replaced by `r^2 (r+1)`, and of the single-orbit case with a linear bound. A
machine-checked lower bound shows that over every division ring (of any characteristic, including `F_2`), the one-sided
bound cannot be linear: it is at least `r^2` for every prime power `r` when `2 ≠ 0`, and at least `r^2/2` for `r = 2q`
(`q` a prime power) when `2 = 0`.**
Published on 25 November 2026 (preprint, not yet peer reviewed). Joint paper with Alexander Polishchuk: *Almost Invariant Elements in Modular Lattices and Subspaces*, [arXiv:2612.00906](https://arxiv.org/abs/2612.00906) (1 December 2026). All main theorems below are machine-checked in Lean 4 with Mathlib (CI passing; standard axioms only).

Orchestrated and formally verified by Jack Ryan in collaboration with Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Astra, and Gemini 4 Neon.

## The full original statement (families, sums of intersections, polynomial bound)

### Terms

- `K` is a division ring. Every field is a division ring. `V` is a vector space over `K`. Its dimension can be infinite.
- For two subspaces `A` and `B` of `V`, put `d(A, B) = dim A/(A ∩ B)`. This number measures the part of `A` that is
  outside `B`. In general `d(A, B)` and `d(B, A)` are different. The *total error* is `δ(A, B) = d(A, B) + d(B, A)`.
- A group `G` *acts linearly* on `V`: each element `g` is an invertible linear map of `V`, and `(gh)v = g(hv)`.
- A *family* is a set `X` on which `G` acts, with a subspace `A_x` of `V` for each `x` in `X`, such that `A_{gx} = g A_x`.
  The members `A_x` are the subspaces of the family. A family can have several orbits. A collection of subspaces that `G`
  maps to itself is a family (take `X` = the collection). The single-orbit case below is the family of all `gA`.
- A subspace `W` is *invariant* if `gW = W` for every `g` in `G`.
- A *finite sum of finite intersections of members* is a subspace `∑_{s ∈ S} ⋂_{x ∈ s} A_x`, where `S` is a finite
  nonempty set of finite nonempty subsets of `X`.
- `K_r = ∑_{j=1}^{r} ⌈(r+1)/j⌉`. Lean proves `K_r ≤ r (r+1)` (`KPFull/PartB.lean`, line 231). On paper, not in Lean:
  `(r+1) H_r ≤ K_r ≤ r (H_r + 1)` with `H_r = 1 + 1/2 + ... + 1/r`. So `K_r = O(r log r)`, and the bound `r K_r` is
  `O(r^2 log r)`. Examples: `K_1 = 2`, `K_2 = 5`, `K_3 = 8`, `K_10 = 37`.

### Theorem A and the conjecture

D. Kazhdan and A. Polishchuk, *Almost invariant subspaces and operators*, arXiv 2107.08085 (one version, July 2021),
Pure Appl. Math. Q. 19 (2023), 1975-1983. Their Theorem A says the following (restated in the terms above).

**Theorem A.** Let a group `G` act linearly on a vector space `V` over a field. Let `(A_x)` be a family with
`d(A_x, A_y) ≤ r` for all `x` and `y` in `X`, where `r ≥ 1` is an integer. Then there is an invariant subspace `W` that is a
finite sum of finite intersections of members, such that

    d(W, A_x) ≤ r     and     d(A_x, W) ≤ r (r+1)^(r+1)     for every x.

There is no condition on the group or on the dimension. Their theorem gives an explicit bound for a theorem of F. Wagner. After stating Theorem A, they wrote: "We conjecture that it should be possible to improve the bound `r (r + 1)^(r + 1)` to a polynomial (possibly linear) function of `r`, at least in the case when `G` is finite."

### What is proved in Lean

`Challenge/StatementFull.lean` imports Mathlib only and uses no definition of ours. It states five theorems, with `sorry`
in place of each proof. Each statement has a proved twin in the folder `KPFull/`.

- `Check/SameStatementFull.lean` checks that each statement and its proved twin have the same type, as terms.
- `Check/AxiomsFull.lean` prints the axioms of each proved theorem. For each one the output is `propext`,
  `Classical.choice` and `Quot.sound`, the three standard axioms of Lean and Mathlib.

| Statement in `Challenge/StatementFull.lean` | Proved theorem | Content |
|---|---|---|
| `KPFull.kp_family_one_sided` (S1) | `KPFamilies.kp_family_one_sided` | There is an invariant `W` with `d(W, A_x) ≤ r` and `d(A_x, W) ≤ r (r+1)` for every `x`. |
| `KPFull.kp_family_finite_form` (S2) | `KPFullFinal.kp_family_finite_form` | As S1, and `W` is a finite sum of finite intersections of members. The bounds are `r` and `r^2 (r+1)`. This is Theorem A with `r^2 (r+1)` in place of `r (r+1)^(r+1)`. |
| `KPFull.kp_family_finite_form_sharp` (S2') | `KPFullFinal.kp_family_finite_form_sharp` | As S2 with the bound `r K_r`. |
| `KPFull.kp_single_orbit` (S3) | `KPFamilies.kp_single_orbit` | One orbit: the family of all `gA`. If `d(A, gA) ≤ r` for every `g`, there is an invariant `W` with `d(W, A) ≤ r` and `d(A, W) ≤ r (r+1)`. |
| `KPFull.kp_family_canonical` (S4) | `KPFullFinal.kp_family_canonical` | No group is given. There is a finite sum of finite intersections of members `W` with the bounds `r` and `r K_r`, and every order automorphism of the lattice of subspaces that permutes the members maps `W` to itself. |

The conditions in all five statements:

- `K` is any division ring, `G` is any group and `X` is any set with an action of `G`. Nothing is finite.
- `V` can have infinite dimension. Each dimension is `Module.rank`, a cardinal number.
- `r ≥ 0` is an integer.
- S2, S2' and S4 assume that `X` is not empty. For an empty `X` the statement of Theorem A is degenerate.

S4 contains S2'. A linear or semilinear bijection of `V` that permutes the members gives such a lattice automorphism.
So S4 also applies to semilinear actions, for example to a Galois group that acts on `V_0 ⊗_k E`.

More Lean theorems. They have no twin in the challenge file.

- `KPFamilies.kp_family_one_sided_module`: S1 for submodules of a module over any ring, with the length of a module in
  place of the dimension.
- `KPFamilies.kp_family_lattice`: the same for a group that acts by order automorphisms of the lattice of submodules.
- `KPFullFinal.kp_family_finite_form_lattice`: S2' for modules over any ring and a group of lattice automorphisms.
- `KPFull.PartB.partB`: the step from a subspace `W` with the two bounds of S1 and the descent property of `PROOF.md`,
  Section 3, to a finite sum of finite intersections of members, for modules over any ring.
- `KPContains.almost_invariant_one_sided` (in `Check/Contains.lean`): the statement `almost_invariant_one_sided` of
  `Challenge/Statement.lean` (statement 2 of the single-orbit case below), derived from S3. S3 has no condition on the
  dimension and no condition on the group.

### The lower bound: the one-sided bound needs order `r^2` (remark B1, in Lean)

`Challenge/StatementB1.lean` imports Mathlib only and states four theorems in the namespace `KPLower`, with `sorry` in
place of each proof. The proved twins are in the folder `KPLower/` (namespace `KPB1`). `Check/SameStatementB1.lean` checks
that each statement and its twin have the same type, as terms, and `Check/AxiomsB1.lean` prints their axioms (`propext`,
`Classical.choice`, `Quot.sound`).

| Statement in `Challenge/StatementB1.lean` | Proved theorem | Content |
|---|---|---|
| `KPLower.kp_one_sided_lower_bound` | `KPB1.kp_one_sided_lower_bound` | For every division ring `K` with `2 ≠ 0` and every prime power `q`, there are a finite group, a finite-dimensional space `V` and a subspace `A` with `d(A, gA) ≤ q` for every `g`, such that every invariant `W` with `d(W, A) ≤ q` has `d(A, W) = q^2`. |
| `KPLower.kp_one_sided_bound_ge_sq` | `KPB1.kp_one_sided_bound_ge_sq` | If S3 holds with a function `f(r)` in place of `r (r+1)` (for all finite groups and finite-dimensional spaces over `K`), then `f(q) ≥ q^2` for every prime power `q`. |
| `KPLower.kp_one_sided_not_linear` | `KPB1.kp_one_sided_not_linear` | There are no constants `a` and `b` such that S3 holds with `a r + b` in place of `r (r+1)`. |
| `KPLower.kp_one_sided_not_linear_complex` | `KPB1.kp_one_sided_not_linear_complex` | The same over `ℂ`. |

The quantities are those of S3: the hypothesis `d(A, gA) ≤ r` and the two bounds `d(W, A) ≤ r` and `d(A, W)` are the same
Lean terms as in S3. The example is the one of the remark, with the plane written as `ℙ F ((Fin 2 → F) × F)` for the field `F` with `q`
elements: `V = K^P` for the set `P` of its `q^2 + q + 1` points, `A` = the functions that vanish on the `q + 1` points of
the line `ℙ F (Fin 2 → F)`, and the group is the semidirect product of the sign changes `P → ℤˣ` with all `F`-linear
automorphisms of `F^3`, acting by signed permutations of the coordinates. The proof of `d(A, gA) ≤ q`: two planes through
`0` in `F^3` meet in a line, so two lines of the projective plane meet. The proof that `W = 0`: a sign change isolates the
coordinates of every vector of `W` (here `2 ≠ 0` is used), and `GL_3` is transitive on the points, so `W = 0` or `W = V`,
and `d(V, A) = q + 1 > q`.

The scalars above: every division ring with `2 ≠ 0`, so `ℂ` (as in the remark) and every field of characteristic other than 2.
So in S1 and S3 the bound `r (r+1)` is optimal up to the factor `(r+1)/r` for every prime power `r` when `2 ≠ 0`.

**Characteristic 2 and characteristic-free refutation (in Lean, added 11 December 2026, commit `9571f956`).**
When `2 = 0`, coordinate sign changes are trivial, and for `q = 2` over `F_2` the scalar example gives only `3`
(exact computation, `REMARKS.md`, B1). The file `KPLower/Char2LowerBound.lean` closes characteristic 2 over every
division ring with `2 = 0` (including `F_2`) by replacing scalar coordinates `K` with two-dimensional stalks `K^2`
(`V = P → K^2`, `A` = functions vanishing on a line of `PG(2, F_q)`) and replacing sign changes by
`GL_2(F_2) ≅ S_3 = Perm (Fin 3)` acting through the three nonzero vectors `(1,0)`, `(0,1)`, `(1,1)` of `F_2^2`
(a group action precisely when `2 = 0`). The finite wreath product `G = (P → Perm (Fin 3)) ⋊ GL_3(F_q)` leaves only
`0` and `V` invariant; `A` is `2q`-almost-invariant, `d(V, A) = 2(q+1) > 2q`, and `d(A, 0) = 2q^2 = r^2 / 2` for
`r = 2q`. Combining both cases removes the hypothesis `(2 : K) ≠ 0`:

- `KPB1.kp_one_sided_lower_bound_char2`: for every division ring with `2 = 0` and every prime power `q`, a finite group
  and finite-dimensional space with `d(A, gA) ≤ 2q` where every invariant `W` with `d(W, A) ≤ 2q` has `d(A, W) = 2q^2`.
- `KPB1.kp_one_sided_bound_ge_sq_char2`: in characteristic 2, every valid second bound `f` in S3 satisfies `2q^2 ≤ f(2q)`
  for every prime power `q`.
- `KPB1.kp_one_sided_lower_bound_any` and `KPB1.kp_one_sided_bound_quadratic_any`: characteristic-free quadratic lower
  bound (`q ≤ r ≤ 2q` and `r^2 ≤ 2 f(r)`) over every division ring `K`.
- `KPB1.kp_one_sided_not_linear_any` and `KPB1.kp_one_sided_not_linear_zmod_two`: no linear bound `a r + b` in S3 over
  any division ring `K` (in particular over `F_2 = ZMod 2`), already for finite groups and finite-dimensional spaces.

`KPLower/Char2LowerBound.lean` is imported by `KPLower.lean`, built by `lake build`, and depends only on the three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`): `Check/AxiomsLowerNew.lean` prints them for all six
theorems and CI fails on `sorryAx`, `ofReduceBool` or `trustCompiler`. The module is replayed by `leanchecker` in
`logs/dec11-kernel.log`. It has no Mathlib-only twin in `Challenge/StatementB1.lean` and no `lean4lean` replay log.

### Propositions 3.4 and 7.1 of the joint paper (in Lean, added 11 December 2026)

`KPLower/PolishchukProps.lean` (namespace `KPLower.PolishchukProps`) formalizes two propositions of the joint paper
with A. Polishchuk (`almost_invariant_combined.tex`):

- **Proposition 3.4 (sharpness of `2r − 1`)**, `r = 2^(d−2)`, `d ≥ 2`, `Ω = F_2^d \ {0}`.
  `prop_3_3_a` (any division ring with `2 ≠ 0`) and `prop_3_3_a_complex`: for the signed action of
  `(Ω → ℤˣ) ⋊ GL_d(F_2)` on `K^Ω`, the orbit of `A_λ` has `4r − 1` members at mutual distance `r`, and *every*
  subspace `W` has `max_λ δ(A_λ, W) ≥ 2r − 1`. `prop_3_3_b` (characteristic 0) and `prop_3_3_b_complex`: for the
  permutation action of `GL_d(F_2)`, the invariant subspaces are exactly `0`, `K·1`, the augmentation hyperplane and
  `V`, at total distances `2r − 1`, `2r`, `2r + 1`, `2r` from `A_H`. (This is remark B2, now in Lean.)
- **Proposition 7.1 (failure of all order-statistic subspaces `A_m` for `r = 2`)**, `t ≥ 3`. `prop_6_1` (any field
  with a finite subgroup `H ≤ Kˣ` of order `> t(t − 1)`) and `prop_6_1_complex`: for `G = H × C_t` on a
  `2t`-dimensional `V`, `d(A, gA) ≤ 2`, every `A_m` has `max(d(A, A_m), d(A_m, A)) ≥ t − 1` and `δ(A, A_m) ≥ t`, while
  an invariant `X` has `d(A, X) = d(X, A) = 1`.

The six theorems are axiom-checked by `Check/AxiomsLowerNew.lean` (three standard axioms only) and the module is
replayed by `leanchecker` (`logs/dec11-kernel.log`).

### Upper bounds with the form of Theorem A for the total error (in Lean, added 11 December 2026)

`KPFull/SIUpperBounds.lean` (namespace `KPFull.SIUpperBounds`) proves the two upper bounds of the joint paper for
invariant *SI subspaces* (finite sums of finite intersections of members), with the constants of the paper:

- **Corollary 5.5** (total distance with the Theorem A form). `si_total_upper` (linear actions, S2' notation),
  `si_total_upper_canonical` (fixed by every lattice automorphism permuting the members: the group `H` of the paper) and
  `si_total_upper_lattice` (modules over any ring, lengths, any group of lattice automorphisms, so semilinear actions):
  for every nonempty family with `d(A_x, A_y) ≤ r` there is an invariant finite sum of finite nonempty intersections
  `W` with `d(W, A_x) ≤ 2r − 1`, `d(A_x, W) ≤ r (1 + ⌊log₂ 2r⌋)`, hence
  `δ(W, A_x) ≤ 2r − 1 + r (1 + ⌊log₂ 2r⌋)` for every `x` (`⌊log₂ n⌋` is `Nat.log 2 n`,
  `natLog_two_eq_floor_logb`). Any group, any dimension, any division ring; `r = 0` included.
- **Theorem 6.3** (matching upper bound for finite orbits). `si_single_orbit_upper` (linear actions) and
  `si_single_orbit_upper_lattice` (lattice automorphisms, any ring): if the orbit `G·A` is finite and `d(A, gA) ≤ r`,
  then for every `θ ∈ (0, 1)` some `G`-invariant SI subspace `W = ∑_{s ∈ S} ⋂_{g ∈ s} gA` has `d(W, A) ≤ ⌊r/θ⌋` and
  `d(A, W) ≤ r ⌈log(1 + r/(1−θ)) / log(1/θ)⌉`. `si_single_orbit_upper_asymptotic`: for every `ε > 0` there is `r₀`
  with `δ(A, W) ≤ (1 + ε) r log r / log log r` for all `r ≥ r₀` (the `(1 + o(1))` form).

The eight theorems are axiom-checked by `Check/AxiomsFullNew.lean` and the module is replayed by `leanchecker`
(`logs/dec11-kernel.log`). The lower bound `c r log r / log log r` (Theorem 6.2 of the joint paper, B4) remains a paper
proof.

### The same theorems for modular lattices of finite rank (in Lean, added 26 November 2026)

The folder `KPLattice/` proves the theorems for an abstract lattice. Setting: a lattice `L` with a least element, a
group `G` that acts by order automorphisms (`act : G →* (L ≃o L)`), and a rank function `ρ : L → ℕ`
(`KPLattice.IsRankFn ρ`: `ρ ⊥ = 0`, strictly monotone, `+1` on a cover, and `ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y`). In a
modular lattice of finite length, `x ↦ ℓ[⊥, x]` (the length of the interval) is such a rank function. That classical
fact is the hypothesis here; it is not formalized. From `IsRankFn ρ` Lean proves that the lattice is modular and that
every order automorphism keeps `ρ`. Write `d(x, y) = ρ x − ρ (x ⊓ y)`. No finiteness of `G` is assumed, except in
`finite_group_total`.

- `KPLattice/FiniteRank.lean`: `family_one_sided` (S1; families, one-sided bounds `r` and `r (r + 1)`),
  `single_orbit_one_sided` (S3), `single_orbit_total` (one orbit, any group, total error at most `2 r`),
  `finite_group_total` (one orbit of a finite group, `|G| δ(a, w) ≤ 2 ∑_g d(a, g a)`).
- `KPLattice/PartBLattice.lean` (bounded lattice): `family_finite_form` (S2'; `W` is a finite join of finite meets of
  members, fixed by the group, with `d(W, a_x) ≤ r` and `d(a_x, W) ≤ r K_r`), `family_finite_form_cubic` (S2; the
  bound `r^2 (r + 1)`), `family_canonical` (S4; `W` fixed by every order automorphism of `L` that permutes the members).

Each of these depends only on the axioms `propext`, `Classical.choice`, `Quot.sound`.

**Mathlib-only statements (added 11 December 2026).** `Challenge/StatementLattice.lean` imports Mathlib only and states
eight theorems (namespace `KPLatticeStatement`) without proofs: `isModularLattice`, `family_one_sided`,
`single_orbit_one_sided`, `single_orbit_total`, `finite_group_total`, `family_finite_form`, `family_finite_form_cubic`,
`family_canonical`. There `IsRankFn ρ` is written out as four hypotheses (`ρ ⊥ = 0`, `StrictMono ρ`, `+1` on covers,
the valuation identity) and `K_r` as `∑_{j=1}^{r} ⌈(r+1)/j⌉`. The proved twins are `KPLattice.Plain.*` in
`KPLattice/Statements.lean`, derived from the theorems above. `Check/SameStatementLattice.lean` checks that each pair is
the same term, and `Check/AxiomsLattice.lean` prints the axioms of the nine `IsRankFn` theorems
(`IsRankFn.isModularLattice`, `IsRankFn.map_orderIso` and the seven above) and of the eight twins: 17 results, each with
the three standard axioms only. CI runs both checks, and `leanchecker` replays the four `KPLattice` modules
(`logs/dec11-kernel.log`).

### Remarks on paper (not in Lean)

These results are not theorems of the Lean files. Remark B1 is now in Lean (section above); `REMARKS.md` keeps its paper
proof. `REMARKS.md` has each statement, its proof or a reference to it, and
the list of checks. "Paper proof" means a proof written by one model and read line by line by at least one other agent.

- **B2. Total error `2r − 1` for one orbit.** For `r = 2^(k−2)` there is one orbit of `GL_k(F_2)` where every subspace has
  total error at least `2r − 1` to some member. So statement 1 of the single-orbit case is optimal. Paper proof, read by
  two agents. **Now in Lean** as Proposition 3.4 of the joint paper (`KPLower/PolishchukProps.lean`, section above).
- **B3. Total error for families.** Some invariant `W` has `δ(A_x, W) ≤ 3r` for every `x`. The constant 3 cannot be
  replaced by 2. Paper proof of `3r`, read line by line by a second agent. Two finite examples have the ratio
  `2 + 2/17475` (paper, read line by line) and `2.021` (exact integer computation, two independent programs).
- **B4. Total error with the form of Theorem A.** For some single orbits of finite groups, every invariant finite sum of
  finite intersections of members has total error at least `c r log r / log log r` from some member, with a constant
  `c > 0`. Paper proof, two blind checks by two other models, exact checks for small cases. In the other direction, for every
  family there is an invariant finite sum of finite intersections with total error at most
  `2r − 1 + r (1 + ⌊log₂ 2r⌋)` from every member (**now in Lean**, Corollary 5.5, `KPFull/SIUpperBounds.lean`). For one
  orbit of a finite group the best bound is of order `r log r / log log r`: the upper bound
  `(1 + o(1)) r log r / log log r` (**now in Lean**, Theorem 6.3, `KPFull/SIUpperBounds.lean`, for every finite orbit of
  any group). The lower bound `c r log r / log log r` is still a paper proof.
- **B5. The minimizer of the proof need not have the form of Theorem A.** For three members in `k^5` and also for an orbit
  of the Klein four group in `k^7`, the minimizer is not a finite sum of finite intersections of members. This is why
  the proof of S2 passes from `W` to a smaller subspace. Paper proof and exact computation over small fields.

### Relation to the paper of Kazhdan and Polishchuk, clause by clause

`FIDELITY.md` has the full comparison. In short, for Theorem A:

| Clause of Theorem A | Here | Comparison |
|---|---|---|
| a vector space over a field | a vector space over a division ring | more general |
| no condition on the dimension | no condition on the dimension | same |
| a collection of subspaces that `G` preserves | a `G`-set `X` and `A : X → Submodule K V` with `A(gx) = g A_x` | equivalent |
| any group, acting linearly | any group, a homomorphism `G → (V ≃ₗ[K] V)` | same |
| `r ≥ 1` | `r ≥ 0` | more general |
| `d(A_x, A_y) ≤ r` for all `x`, `y` | the same | same |
| `W` is invariant | the same | same |
| `W` is a finite sum of finite intersections of members | S2, S2', S4: the same, with at least one summand and no empty intersection; S1 and S3 do not ask for it | same in S2, S2', S4 |
| `d(W, A_x) ≤ r` | the same, for every `x` | same |
| `d(A_x, W) ≤ r (r+1)^(r+1)` | S2: `r^2 (r+1)`; S2' and S4: `r K_r`; S1 and S3: `r (r+1)` | smaller bound |

The conjecture after Theorem A has two parts.

- *Polynomial.* This part holds, for every group and not only for finite groups, in the exact form of Theorem A: S2 gives
  `r^2 (r+1)`, and S2' gives `r K_r`, which is `O(r^2 log r)` (a paper estimate of `K_r`, see Terms).
- *Possibly linear.* This part is false in the one-sided form of Theorem A, already for finite groups and one orbit,
  over every division ring of every characteristic: by B1 (in Lean: `KPB1.kp_one_sided_bound_ge_sq` and
  `KPB1.kp_one_sided_not_linear` for `2 ≠ 0`, plus `KPB1.kp_one_sided_bound_ge_sq_char2`,
  `KPB1.kp_one_sided_not_linear_any`, and `KPB1.kp_one_sided_not_linear_zmod_two` for characteristic 2 and all division
  rings), the second bound must be at least `r^2` for every prime power `r` when `2 ≠ 0` and at least `r^2/2` for
  `r = 2q` (`q` a prime power) when `2 = 0`. S1 shows that `r (r+1)` is enough when `W` can be any invariant subspace.
  With the form of Theorem A, the second bound lies between order `r^2` and `r K_r`.

For the total error `δ`, linear bounds exist when `W` can be any invariant subspace: `δ < 2r` for one orbit of a finite
group (statement 1 below) and `δ ≤ 3r` for families (B3). With the form of Theorem A, B4 shows that no linear bound for
`δ` exists.

**A misprint in Lemma 2.1.** The paper prints the hypothesis of Lemma 2.1 (almost invariant operators) as
`rk(gTg^{-1} − g) ≤ r`. The proof uses `rk(gTg^{-1} − T) ≤ r`. Lemma 2.1 is not formalized in this repository.

### How the proof works

`PROOF.md` has the proof in prose. Here is an outline.

1. Fix one member `A_*`. All members and all subspaces below are commensurable with `A_*`: both `d(S, A_*)` and
   `d(A_*, S)` are finite. For a probability measure `μ` with finite support on `X` and a level `t` with `0 < t < 1`, put
   `f(S) = E_μ [ d(A_y, S) + t (d(S, A_y) − d(A_y, S)) ]`. This function is submodular:
   `f(S ∩ T) + f(S + T) ≤ f(S) + f(T)`.
2. Choose `μ` such that the sum of the minimum values of `f` over many levels is nearly as large as possible. Then at some
   level `t` just above `r/(r+1)` there is only one near-minimizer `W`. Because the group permutes the members, the
   group also permutes the near-minimizers. So `W` is invariant.
3. Compare `f(W)` with `f(W + A_x)` and with `f(W ∩ A_x)`. This gives `(1 − t) d(A_x, W) ≤ r + τ` and
   `t d(W, A_x) ≤ r + τ` with a small `τ`, for every member `A_x`, also when `x` is outside the support of `μ`.
   With `t` just above `r/(r+1)` this gives `d(W, A_x) ≤ r` and `d(A_x, W) ≤ r (r+1)`. This is S1.
4. For S2, start with `L = A_x`. The first comparison of step 3 gives a member `A_y` such that the part of `L ∩ A_y`
   outside `W` is at most `r/(r+1)` times the part of `L` outside `W`. Replace `L` by `L ∩ A_y` and repeat. After at most
   `K_r` steps `L` lies in `W`, and each step removed at most `r` dimensions from `L`. The sum `D` of all finite
   intersections of members inside `W` is invariant, it is a finite sum, `d(D, A_x) ≤ r` and `d(A_x, D) ≤ r K_r`.

The main lemma for the polynomial bound is the contraction step of item 4: `KPFull.PartB.descent_of_first_order`
(`KPFull/PartB.lean`, line 492; the form used in the proof is `descent_of_export`, line 537). `docs/NOTE.pdf` explains
how it enters the proof, step by step, with the Lean name and line of each step, and gives the example for formula (3)
explicitly.

## The single-orbit case and the Section 3 question (all in Lean)

In statements 1 to 4 the group `G` is finite.

1. **Total error less than `2r`.** There is an invariant subspace `W` with

       dim A / (A ∩ W) + dim W / (A ∩ W) ≤ 2r (1 - 1/|G|) < 2r.

   This holds over every field and every division ring, and `V` can have infinite dimension.
2. **The form of Theorem A.** There is an invariant `W` with `dim W / (W ∩ A) ≤ r` and `dim A / (W ∩ A) ≤ r (r + 1)`
   (here `V` has finite dimension).
3. **Modules.** Statement 1 holds for submodules of a module over any ring, with the length of a module in place of the
   dimension. The proof uses only the lattice of submodules, so it also holds for semilinear actions (for example a Galois
   group, as in Theorem B of the paper).
4. **A question in the paper has a negative answer.** For finite `G` the paper proposes the explicit subspace
   `A₀ = ∑ A_S`, the sum over all sets `S` of more than half of the group, where `A_S` is the intersection of the `gA`
   with `g` in `S` (formula (3)). It asks whether `A₀` is near `A`, with a polynomial bound in `r`. It is not: for each
   `c` there is an example with `r = 1`, `A₀ = 0` and `dim A > c`. The example: the group `H` of the `2n`-th roots of unity
   acts on `ℂ^n` by `t·(x_1, ..., x_n) = (t x_1, t^2 x_2, ..., t^n x_n)`, and `A` is the hyperplane `x_1 + ... + x_n = 0`.
   Then `tA` is the kernel of `∑ t^(-i) x_i`, so `r = 1`; a set `S` with `|S| > |H|/2` has at least `n` elements, and `n`
   of these forms are linearly independent (Vandermonde), so `A₀ = 0`, while `dim A = n − 1`. Lean:
   `AlmostInvariant.question_negative` (`AlmostInvariant/Question.lean`, line 127, for any field) and
   `question_negative_complex` (line 151, with `n = c + 2`).

5. **All groups.** For every group `G`, finite or infinite, and `V` of finite dimension over a field, there is an invariant
   `W` with total error at most `2r`, and there is an invariant `W` with `dim W / (W ∩ A) ≤ r` and
   `dim A / (W ∩ A) ≤ r (r + 1)`. The bounds do not depend on the dimension of `V`.

### The main statement in Lean (`Challenge/Statement.lean`)

`Challenge/Statement.lean` imports Mathlib only and uses no definition of ours. It has the five statements. The first:

```lean
theorem almost_invariant {K V G : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Group G] [Finite G]
    (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V) (r : ℕ)
    (hr : ∀ g, Module.rank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ r) :
    ∃ W : Submodule K V, (∀ g, W.map (ρ g : V →ₗ[K] V) = W) ∧
      ∃ a b : ℕ, Module.rank K (A ⧸ W.submoduleOf A) = a ∧ Module.rank K (W ⧸ A.submoduleOf W) = b ∧
        a + b ≤ 2 * r ∧ (0 < r → a + b < 2 * r)
```

Here `A.map (ρ g)` is `gA`, and `B.submoduleOf A` is `A ∩ B` as a subspace of `A`, so `A ⧸ B.submoduleOf A` is
`A / (A ∩ B)`.

## The proof of the single-orbit case, in ten lines

For subspaces put `d(A, S) = dim A / (A ∩ S)` and `δ(A, S) = d(A, S) + d(S, A)`. Let

    f(S) = ∑ δ(gA, S),   the sum over all g in G.

- `f` is *submodular*: `f(S ∩ T) + f(S + T) ≤ f(S) + f(T)`. This follows from the rules of the dimension.
- `f(hS) = f(S)` for every `h` in `G`, because `h` permutes the subspaces `gA`.
- Let `m` be the least value of `f`. If `f(S) = f(T) = m`, then `f(S ∩ T) = m` by the first rule. So the subspaces with
  the least value are closed under intersections, and there is a smallest one, `W`.
- By the second rule `hW` also has the least value, so `W ⊆ hW` for every `h`. So `hW = W`: the subspace `W` is invariant.
- Then `|G| δ(A, W) = f(W) ≤ f(A) = ∑ δ(gA, A) ≤ 2r (|G| - 1)`, because the term for `g = 1` is `0`.

Statement 2 uses the same argument for `∑ (d(gA, S) + r d(S, gA))`.

An infinite group has no uniform mean, so statement 5 needs more work. In place of the mean over the group the proof uses a
probability measure with finite support for which the least value of the weighted sum is nearly as large as possible, and it
uses several weights at the same time. The file `AlmostInvariant/AllGroups.lean` has the details.

The method (take the smallest minimizer of an invariant submodular function) is standard. The claim here is the theorem.

## Earlier work and provenance

- F. O. Wagner, *Almost invariant families*, Bull. London Math. Soc. 30 (1998): existence of `W`, without a bound.
- D. Kazhdan, A. Polishchuk, cited above: the bound `r (r + 1)^(r + 1)`, the conjecture and the question.
- P. M. Neumann, *Permutation groups and close-knit families of sets*, Arch. Math. 67 (1996), 265-274. We know this
  paper from its review, zbMATH Zbl 0865.20004. By the review, Theorem 1.1 is about one set that each group element
  changes in at most `m` points: there is an invariant set within `2m − 1` of it, and this is best possible. This is the
  case of one orbit for sets. Theorem 3.4 has no group action: an infinite close-knit family of sets has some set within
  `2m − 1` of every member. The last section asks questions about families of subgroups and of vector subspaces. We do not
  claim an answer to these questions.
  The closing section of P. M. Neumann, Arch. Math. 67 (1996) 265-274, was available to us only through its zbMATH review.
- L. Brailovsky, D. V. Pasechnik, C. E. Praeger, Proc. Amer. Math. Soc. 123 (1995); G. M. Bergman, H. W. Lenstra,
  J. Algebra 127 (1989): the same problem for subsets of a set and for subgroups of a group. For subsets the bound is
  `2m − 1` (Neumann), the same as in statement 1.
- U. Dardano, D. Dikranjan, S. Rinauro, arXiv 1705.02954: a survey of inert subgroups. It states the theorem of Bergman
  and Lenstra with Neumann's bound `n^(n^n)`, and a version for abelian groups and groups of automorphisms.
- I. Ben Yaacov, F. O. Wagner, J. Symbolic Logic (2020), and C. Milliet, J. Algebra (2017): versions without bounds.
- M. Mastnak, M. Omladič, H. Radjavi, *Near-invariant subspaces for matrix groups are nearly invariant*,
  Linear Algebra Appl. 505 (2016), 269-281. To our knowledge this paper has the case `r = 1` for groups of matrices.
  We saw only summaries of it and did not read the full text.
- Papers on almost invariant half-spaces of operators on Banach spaces (A. I. Popov 2010; L. W. Marcoux, A. I. Popov,
  H. Radjavi 2013; A. I. Popov, A. Tcaciuc 2013; G. Sirotkin, B. Wallis 2016) study single operators and algebras of
  operators, without explicit bounds of this kind.
- N. Alon, B. Bukh, B. Sudakov, arXiv 0711.1604: universal sets. Remark B4 uses such sets.

Provenance. Single-orbit results: Claude. Full statement: GPT-6.2 Astra found the proof of the family theorem and of its
original form (the levels argument for one measure, the comparisons at the near-minimizer, and the descent to sums of
intersections); Claude agents checked that proof line by line with exact computations over `F_2` and `F_3` and formalized
it in Lean 4; Gemini 4 Neon and GPT-6.2 Astra ran blind checks of the lower bound in B4; Gemini 4 Neon ran a blind check
of the upper bound in B4 for one orbit; the examples in B3 come from GPT-6.2 Astra and a Claude agent.

We searched for an earlier proof: the papers that cite the paper of Kazhdan and Polishchuk, arXiv, zbMATH, Crossref,
OpenAlex, MathOverflow, Zenodo, GitHub (repositories, code, issues and pull requests), hexagonmath.org (full text), the
Kourovka Notebook, nilradical.ai, the Palomar registry, proofatlas.ai and vibemathed.com. We found none. A search cannot
prove that there is none. We could not read the full texts of Neumann (1996), Brailovsky, Pasechnik and Praeger (1995) and
Wagner (1998). If you know an earlier proof, please open an issue, and we will correct this page.

## What is not claimed

- A linear bound for `d(A_x, W)` in the one-sided form of Theorem A. It is false already for finite groups and one orbit
  over every division ring (B1, in Lean: `KPB1.kp_one_sided_not_linear` for `2 ≠ 0`, and
  `KPB1.kp_one_sided_not_linear_any` / `KPB1.kp_one_sided_not_linear_zmod_two` for all characteristics including
  characteristic 2). In S1 and S3, `r (r + 1)` is optimal up to the factor `(r + 1)/r` for every prime power `r` when
  `2 ≠ 0`, and up to a factor near 2 for `r = 2q` (`q` a prime power) when `2 = 0`. For values of `r` not of these forms
  we have no lower bound of this kind.
- The best constants in all cases. These ranges are known:
  - `d(A_x, W)` with `W` of the form of Theorem A: at least `r^2` for every prime power `r` (B1, in Lean), at most
    `r K_r = O(r^2 log r)`;
  - the total error for families with any invariant `W`: at least `2.021 r` in one example, at most `3r`;
  - the total error with `W` of the form of Theorem A: at least `c r log r / log log r` in some examples (paper), at
    most `2r − 1 + r (1 + ⌊log₂ 2r⌋) = O(r log r)` for families, and at most `(1 + o(1)) r log r / log log r` for one
    finite orbit (both upper bounds in Lean, `KPFull/SIUpperBounds.lean`; while for one orbit of a finite group with any
    invariant `W`, statement 1's `< 2r` bound is optimal by B2, in Lean as Proposition 3.4).
- For infinite groups, the Lean proof of the total-error bound `2r` in statement 5 of `Challenge/Statement.lean` assumes `V`
  of finite dimension (whereas S1, S2, S2', S3, S4, and statement 1 have no finite-dimension restriction).
- Lemma 2.1 (operators) and Theorem B (Galois descent) of the paper. They are not formalized directly here (S1, S3, and S4
  apply to semilinear actions via lattice automorphisms).
- The remarks B3, B5 and the lower half of B4. They are paper proofs / exact finite-field checks and are not checked by
  Lean. (B1, B2 = Proposition 3.4, and the two upper bounds of B4 = Corollary 5.5 and Theorem 6.3 are in Lean.)

## How to check it

```
lake exe cache get      # downloads compiled Mathlib
lake build              # builds the proof files of both parts (a few minutes)
lake env lean Check/Axioms.lean          # single-orbit results: propext, Classical.choice, Quot.sound
lake env lean Check/AxiomsFull.lean      # full statement: propext, Classical.choice, Quot.sound
lake build Challenge && lake env lean Check/SameStatement.lean && lake env lean Check/SameStatementFull.lean
lake env lean Check/Contains.lean        # statement 2 of the single-orbit case, derived from S3
lake env lean Check/AxiomsB1.lean        # remark B1: propext, Classical.choice, Quot.sound
lake env lean Check/SameStatementB1.lean # remark B1: the statements of Challenge/StatementB1.lean are the proved ones
lake env lean Check/AxiomsFullNew.lean   # Corollary 5.5 and Theorem 6.3 (KPFull/SIUpperBounds.lean): 8 results
lake env lean Check/AxiomsLowerNew.lean  # characteristic 2, Propositions 3.4 and 7.1 (KPLower): 12 results
lake env lean Check/AxiomsLattice.lean   # KPLattice: 17 results
lake env lean Check/SameStatementLattice.lean  # the statements of Challenge/StatementLattice.lean are the proved ones
lake env leanchecker KPFull.SIUpperBounds      # kernel replay (likewise for the KPLower and KPLattice modules)
```

The Lean version is in `lean-toolchain` (4.34.1) and Mathlib is pinned in `lake-manifest.json`. The workflow in
`.github/workflows/check.yml` runs these steps on each push. We also replayed the compiled proofs with `leanchecker`,
the separate kernel checker that comes with Lean, and the proofs of the full statement and of remark B1 also with
`lean4lean`. The records are in `logs/`. The records of 11 December 2026 (`logs/dec11-ci.log`,
`logs/dec11-kernel.log`) cover the full `lake build`, all `Check/` files and the `leanchecker` replay of every `KPLower`
and `KPLattice` module and of `KPFull.SIUpperBounds`; see `logs/README.md`.

| File | Content |
|---|---|
| `AlmostInvariant/Length.lean` | `d`, `δ`, the rules of the length, submodularity |
| `AlmostInvariant/Finite.lean` | the invariant smallest minimizer; statement 3 for automorphisms of the lattice of submodules |
| `AlmostInvariant/VectorSpace.lean` | statements 1 and 3 for linear actions |
| `AlmostInvariant/OneSided.lean` | statement 2, and a version for modular lattices with a rank function |
| `AlmostInvariant/Question.lean` | statement 4 |
| `AlmostInvariant/AllGroups.lean` | statement 5, and a version for modular lattices with a rank function |
| `Challenge/Statement.lean` | the five single-orbit statements, Mathlib only, without proofs |
| `KPFull/Families.lean` | S1 and its forms for modules and lattice automorphisms: the levels argument, the comparisons at the near-minimizer |
| `KPFull/PartB.lean` | from `W` to a finite sum of finite intersections, in at most `K_r` steps |
| `KPFull/FinalS2.lean` | S2, S2', S4, and the form of S2' for modules |
| `KPFull/SingleOrbit.lean` | S3, from S1 |
| `Challenge/StatementFull.lean` | the five statements of the full original statement, Mathlib only, without proofs |
| `Check/Axioms.lean`, `Check/SameStatement.lean` | the checks of the single-orbit statements |
| `Check/AxiomsFull.lean`, `Check/SameStatementFull.lean`, `Check/Contains.lean` | the checks of the full statement |
| `KPLower/Coord.lean` | remark B1: the coordinate subspaces `{f : f = 0 on X}` and the dimension `|Y \ X|` of their quotients |
| `KPLower/Plane.lean` | remark B1: the projective plane over the field with `q` elements; one line and its images under `GL_3` |
| `KPLower/Group.lean` | remark B1: the finite group of signed permutations of the points and its linear action |
| `KPLower/Invariant.lean` | remark B1: with `2 ≠ 0`, a subspace invariant under the sign changes and a transitive group is `0` or `V` |
| `KPLower/LowerBound.lean` | remark B1: `KPB1.kp_one_sided_lower_bound` |
| `KPLower/Corollaries.lean` | remark B1 (`2 ≠ 0`): every valid second bound is at least `q^2` for prime powers `q`; no linear bound |
| `KPLower/Char2LowerBound.lean` | remark B1 in characteristic 2 (`K^2` stalks with `(P → Perm (Fin 3)) ⋊ GL_3(F_q)`) and characteristic-free refutation of a linear bound (`KPB1.kp_one_sided_not_linear_any`, `KPB1.kp_one_sided_not_linear_zmod_two`) |
| `KPLower/PolishchukProps.lean` | Propositions 3.4 (sharpness of `2r − 1`; B2) and 7.1 (failure of all `A_m` for `r = 2`) of the joint paper |
| `Check/AxiomsLowerNew.lean` | the axioms of `KPLower/Char2LowerBound.lean` and `KPLower/PolishchukProps.lean` (12 theorems) |
| `KPFull/SIUpperBounds.lean` | Corollary 5.5 (`2r − 1 + r (1 + ⌊log₂ 2r⌋)` for families) and Theorem 6.3 (finite orbits, `(1 + o(1)) r log r / log log r`) of the joint paper |
| `Check/AxiomsFullNew.lean` | the axioms of `KPFull/SIUpperBounds.lean` (8 theorems) |
| `Challenge/StatementB1.lean` | the four `2 ≠ 0` statements of remark B1, Mathlib only, without proofs |
| `Check/AxiomsB1.lean`, `Check/SameStatementB1.lean` | the checks of `Challenge/StatementB1.lean` |
| `KPLattice/FiniteRank.lean` | abstract lattice with a rank function `IsRankFn ρ` (modular lattices of finite rank): `family_one_sided`, `single_orbit_one_sided`, `single_orbit_total`, `finite_group_total` |
| `KPLattice/PartBLattice.lean` | bounded lattice with a rank function: `family_finite_form` (`r K_r`), `family_finite_form_cubic` (`r^2 (r + 1)`), `family_canonical` |
| `KPLattice/Statements.lean` | the `KPLattice` theorems restated with Mathlib-only hypotheses (`KPLattice.Plain.*`) |
| `Challenge/StatementLattice.lean` | the eight lattice statements, Mathlib only, without proofs |
| `Check/AxiomsLattice.lean`, `Check/SameStatementLattice.lean` | the checks of `KPLattice` and of `Challenge/StatementLattice.lean` |
| `logs/` | build and kernel-replay records (`logs/README.md`; latest: `dec11-ci.log`, `dec11-kernel.log`) |
| `FIDELITY.md` | Theorem A against the Lean statements, clause by clause |
| `REMARKS.md` | the remarks B1 to B5 and their checks (B1 is also in Lean) |
| `PROOF.md` | the proof of the full statement in prose |
| `docs/NOTE.pdf`, `docs/NOTE.tex` | the main lemma and the order of the proof with Lean names and lines; the constant `K_r`; remark B1 in all characteristics; formula (3); `KPLattice/`; Propositions 3.4, 7.1; Corollary 5.5, Theorem 6.3 |

## Licence

Apache License 2.0, see `LICENSE`.
