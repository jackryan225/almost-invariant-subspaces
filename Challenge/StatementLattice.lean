import Mathlib

/-!
# The lattice theorems (`KPLattice`): the statements

This file imports Mathlib only and uses no definition of ours. Each proof is `sorry` here. The proofs are in the folder
`KPLattice` (namespace `KPLattice.Plain`, file `KPLattice/Statements.lean`, which derives them from `KPLattice.FiniteRank`
and `KPLattice.PartBLattice`). `Check/SameStatementLattice.lean` checks that each statement below and its proved twin are
the same term, and `Check/AxiomsLattice.lean` prints the axioms of each proved theorem.

Setting: a lattice `L` with least element `⊥` and a rank function `ρ : L → ℕ` (`ρ ⊥ = 0`, strictly monotone, `+1` on
each cover `x ⋖ y`, and `ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y`); for a modular lattice of finite length, `ρ x = ℓ[⊥, x]` is
one (Birkhoff; not formalized here). A group acts by order automorphisms, `act : G →* (L ≃o L)` (no finiteness of `G`
except in `finite_group_total`). The distance from `x` to `y` is `ρ x - ρ (x ⊓ y)`, written as `ρ x ≤ ρ (x ⊓ y) + r`.
For the forms with a finite join of finite meets (S2', S2, S4) `L` is bounded, and `S.sup (fun s => s.inf a)` is
`⨆_{s ∈ S} ⨅_{x ∈ s} a x`.
-/

namespace KPLatticeStatement

/-- **A lattice with a rank function is modular.** (`IsRankFn ρ`: `ρ ⊥ = 0`, `ρ` strictly monotone, `+1` on covers,
`ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y`.) -/
theorem isModularLattice {L : Type*} [Lattice L] [OrderBot L] (ρ : L → ℕ) (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ)
    (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1) (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) :
    IsModularLattice L := by
  sorry

/-- **(S1, lattice) Families, one-sided form, any group acting by order automorphisms.** If the group maps members to
members and `ρ (a x) ≤ ρ (a x ⊓ a y) + r` for all `x, y`, there is a fixed `w` with `ρ w ≤ ρ (w ⊓ a x) + r` and
`ρ (a x) ≤ ρ (a x ⊓ w) + r (r + 1)` for every `x`. -/
theorem family_one_sided {L G X : Type*} [Lattice L] [OrderBot L] [Group G] (act : G →* (L ≃o L)) (ρ : L → ℕ)
    (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : X → L)
    (ha : ∀ g x, ∃ y, act g (a x) = a y) (r : ℕ) (hr : ∀ x y, ρ (a x) ≤ ρ (a x ⊓ a y) + r) :
    ∃ w : L, (∀ g, act g w = w) ∧ ∀ x, ρ w ≤ ρ (w ⊓ a x) + r ∧ ρ (a x) ≤ ρ (a x ⊓ w) + r * (r + 1) := by
  sorry

/-- **(S3, lattice) One orbit, one-sided form, any group.** -/
theorem single_orbit_one_sided {L G : Type*} [Lattice L] [OrderBot L] [Group G] (act : G →* (L ≃o L)) (ρ : L → ℕ)
    (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : L) (r : ℕ)
    (hr : ∀ g, ρ a ≤ ρ (a ⊓ act g a) + r) :
    ∃ w : L, (∀ g, act g w = w) ∧ ρ w ≤ ρ (w ⊓ a) + r ∧ ρ a ≤ ρ (a ⊓ w) + r * (r + 1) := by
  sorry

/-- **One orbit, total error at most `2 r`, any group.** -/
theorem single_orbit_total {L G : Type*} [Lattice L] [OrderBot L] [Group G] (act : G →* (L ≃o L)) (ρ : L → ℕ)
    (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : L) (r : ℕ)
    (hr : ∀ g, ρ a ≤ ρ (a ⊓ act g a) + r) :
    ∃ w : L, (∀ g, act g w = w) ∧ ρ a + ρ w ≤ 2 * ρ (a ⊓ w) + 2 * r := by
  sorry

/-- **One orbit of a finite group**, summed form: `|G| δ(a, w) ≤ 2 ∑_g (ρ a - ρ (g a ⊓ a))`. -/
theorem finite_group_total {L G : Type*} [Lattice L] [OrderBot L] [Group G] [Fintype G] (act : G →* (L ≃o L))
    (ρ : L → ℕ) (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : L) :
    ∃ w : L, (∀ g, act g w = w) ∧
      (Fintype.card G : ℤ) * (((ρ a : ℤ) - ρ (w ⊓ a)) + ((ρ w : ℤ) - ρ (w ⊓ a))) ≤
        2 * ∑ g, ((ρ a : ℤ) - ρ (act g a ⊓ a)) := by
  sorry

/-- **(S2', lattice)** A fixed finite join of finite nonempty meets `W = ⨆_{s ∈ S} ⨅_{x ∈ s} a x` with
`ρ W ≤ ρ (W ⊓ a x) + r` and `ρ (a x) ≤ ρ (a x ⊓ W) + r K_r`, `K_r = ∑_{j=1}^r ⌈(r+1)/j⌉`. -/
theorem family_finite_form {L G X : Type*} [Lattice L] [BoundedOrder L] [Group G] [Nonempty X]
    (act : G →* (L ≃o L)) (ρ : L → ℕ) (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ)
    (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1) (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y)
    (a : X → L) (ha : ∀ g x, ∃ y, act g (a x) = a y) (r : ℕ) (hr : ∀ x y, ρ (a x) ≤ ρ (a x ⊓ a y) + r) :
    ∃ S : Finset (Finset X), S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧
      (∀ g, act g (S.sup (fun s => s.inf a)) = S.sup (fun s => s.inf a)) ∧
      ∀ x, ρ (S.sup (fun s => s.inf a)) ≤ ρ (S.sup (fun s => s.inf a) ⊓ a x) + r ∧
        ρ (a x) ≤ ρ (a x ⊓ S.sup (fun s => s.inf a)) +
          r * ∑ j ∈ Finset.Icc 1 r, ⌈((r : ℚ) + 1) / (j : ℚ)⌉₊ := by
  sorry

/-- **(S2, lattice)** The same with `r^2 (r + 1)`. -/
theorem family_finite_form_cubic {L G X : Type*} [Lattice L] [BoundedOrder L] [Group G] [Nonempty X]
    (act : G →* (L ≃o L)) (ρ : L → ℕ) (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ)
    (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1) (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y)
    (a : X → L) (ha : ∀ g x, ∃ y, act g (a x) = a y) (r : ℕ) (hr : ∀ x y, ρ (a x) ≤ ρ (a x ⊓ a y) + r) :
    ∃ S : Finset (Finset X), S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧
      (∀ g, act g (S.sup (fun s => s.inf a)) = S.sup (fun s => s.inf a)) ∧
      ∀ x, ρ (S.sup (fun s => s.inf a)) ≤ ρ (S.sup (fun s => s.inf a) ⊓ a x) + r ∧
        ρ (a x) ≤ ρ (a x ⊓ S.sup (fun s => s.inf a)) + r ^ 2 * (r + 1) := by
  sorry

/-- **(S4, lattice) Canonical form.** No group: `W` is fixed by every order automorphism of `L` that permutes the
members. -/
theorem family_canonical {L X : Type*} [Lattice L] [BoundedOrder L] [Nonempty X] (ρ : L → ℕ) (h0 : ρ ⊥ = 0)
    (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : X → L) (r : ℕ)
    (hr : ∀ x y, ρ (a x) ≤ ρ (a x ⊓ a y) + r) :
    ∃ S : Finset (Finset X), S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧
      (∀ φ : L ≃o L, (∀ x, ∃ y, φ (a x) = a y) → (∀ y, ∃ x, φ (a x) = a y) →
        φ (S.sup (fun s => s.inf a)) = S.sup (fun s => s.inf a)) ∧
      ∀ x, ρ (S.sup (fun s => s.inf a)) ≤ ρ (S.sup (fun s => s.inf a) ⊓ a x) + r ∧
        ρ (a x) ≤ ρ (a x ⊓ S.sup (fun s => s.inf a)) +
          r * ∑ j ∈ Finset.Icc 1 r, ⌈((r : ℚ) + 1) / (j : ℚ)⌉₊ := by
  sorry

end KPLatticeStatement
