import KPLattice.FiniteRank
import KPLattice.PartBLattice

/-!
# The `KPLattice` theorems with Mathlib-only statements

The theorems of `KPLattice/FiniteRank.lean` and `KPLattice/PartBLattice.lean` take the hypothesis `IsRankFn ρ` (a
structure of ours) and state the bound `r K_r` with `KPFull.PartB.Kr`. Here each one is restated with the four fields
of `IsRankFn ρ` as separate hypotheses (`h0`, `hmono`, `hcov`, `hval`) and with
`K_r = ∑_{j=1}^{r} ⌈(r + 1)/j⌉` written out, so that the statements use Mathlib only. `Challenge/StatementLattice.lean`
has the same statements without proofs; `Check/SameStatementLattice.lean` checks that each pair is the same term.
-/

namespace KPLattice.Plain

/-- **A lattice with a rank function is modular.** (`IsRankFn ρ`: `ρ ⊥ = 0`, `ρ` strictly monotone, `+1` on covers,
`ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y`.) -/
theorem isModularLattice {L : Type*} [Lattice L] [OrderBot L] (ρ : L → ℕ) (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ)
    (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1) (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) :
    IsModularLattice L := by
  exact KPLattice.IsRankFn.isModularLattice (⟨h0, hmono, @hcov, hval⟩ : KPLattice.IsRankFn ρ)

/-- **(S1, lattice) Families, one-sided form, any group acting by order automorphisms.** If the group maps members to
members and `ρ (a x) ≤ ρ (a x ⊓ a y) + r` for all `x, y`, there is a fixed `w` with `ρ w ≤ ρ (w ⊓ a x) + r` and
`ρ (a x) ≤ ρ (a x ⊓ w) + r (r + 1)` for every `x`. -/
theorem family_one_sided {L G X : Type*} [Lattice L] [OrderBot L] [Group G] (act : G →* (L ≃o L)) (ρ : L → ℕ)
    (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : X → L)
    (ha : ∀ g x, ∃ y, act g (a x) = a y) (r : ℕ) (hr : ∀ x y, ρ (a x) ≤ ρ (a x ⊓ a y) + r) :
    ∃ w : L, (∀ g, act g w = w) ∧ ∀ x, ρ w ≤ ρ (w ⊓ a x) + r ∧ ρ (a x) ≤ ρ (a x ⊓ w) + r * (r + 1) := by
  exact KPLattice.family_one_sided act (⟨h0, hmono, @hcov, hval⟩ : KPLattice.IsRankFn ρ) a ha r hr

/-- **(S3, lattice) One orbit, one-sided form, any group.** -/
theorem single_orbit_one_sided {L G : Type*} [Lattice L] [OrderBot L] [Group G] (act : G →* (L ≃o L)) (ρ : L → ℕ)
    (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : L) (r : ℕ)
    (hr : ∀ g, ρ a ≤ ρ (a ⊓ act g a) + r) :
    ∃ w : L, (∀ g, act g w = w) ∧ ρ w ≤ ρ (w ⊓ a) + r ∧ ρ a ≤ ρ (a ⊓ w) + r * (r + 1) := by
  exact KPLattice.single_orbit_one_sided act (⟨h0, hmono, @hcov, hval⟩ : KPLattice.IsRankFn ρ) a r hr

/-- **One orbit, total error at most `2 r`, any group.** -/
theorem single_orbit_total {L G : Type*} [Lattice L] [OrderBot L] [Group G] (act : G →* (L ≃o L)) (ρ : L → ℕ)
    (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : L) (r : ℕ)
    (hr : ∀ g, ρ a ≤ ρ (a ⊓ act g a) + r) :
    ∃ w : L, (∀ g, act g w = w) ∧ ρ a + ρ w ≤ 2 * ρ (a ⊓ w) + 2 * r := by
  exact KPLattice.single_orbit_total act (⟨h0, hmono, @hcov, hval⟩ : KPLattice.IsRankFn ρ) a r hr

/-- **One orbit of a finite group**, summed form: `|G| δ(a, w) ≤ 2 ∑_g (ρ a - ρ (g a ⊓ a))`. -/
theorem finite_group_total {L G : Type*} [Lattice L] [OrderBot L] [Group G] [Fintype G] (act : G →* (L ≃o L))
    (ρ : L → ℕ) (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ) (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1)
    (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y) (a : L) :
    ∃ w : L, (∀ g, act g w = w) ∧
      (Fintype.card G : ℤ) * (((ρ a : ℤ) - ρ (w ⊓ a)) + ((ρ w : ℤ) - ρ (w ⊓ a))) ≤
        2 * ∑ g, ((ρ a : ℤ) - ρ (act g a ⊓ a)) := by
  exact KPLattice.finite_group_total act (⟨h0, hmono, @hcov, hval⟩ : KPLattice.IsRankFn ρ) a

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
  rw [← KPFull.PartB.Kr_eq_ceil]
  exact KPLattice.family_finite_form act (⟨h0, hmono, @hcov, hval⟩ : KPLattice.IsRankFn ρ) a ha r hr

/-- **(S2, lattice)** The same with `r^2 (r + 1)`. -/
theorem family_finite_form_cubic {L G X : Type*} [Lattice L] [BoundedOrder L] [Group G] [Nonempty X]
    (act : G →* (L ≃o L)) (ρ : L → ℕ) (h0 : ρ ⊥ = 0) (hmono : StrictMono ρ)
    (hcov : ∀ {x y : L}, x ⋖ y → ρ y = ρ x + 1) (hval : ∀ x y : L, ρ (x ⊔ y) + ρ (x ⊓ y) = ρ x + ρ y)
    (a : X → L) (ha : ∀ g x, ∃ y, act g (a x) = a y) (r : ℕ) (hr : ∀ x y, ρ (a x) ≤ ρ (a x ⊓ a y) + r) :
    ∃ S : Finset (Finset X), S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧
      (∀ g, act g (S.sup (fun s => s.inf a)) = S.sup (fun s => s.inf a)) ∧
      ∀ x, ρ (S.sup (fun s => s.inf a)) ≤ ρ (S.sup (fun s => s.inf a) ⊓ a x) + r ∧
        ρ (a x) ≤ ρ (a x ⊓ S.sup (fun s => s.inf a)) + r ^ 2 * (r + 1) := by
  exact KPLattice.family_finite_form_cubic act (⟨h0, hmono, @hcov, hval⟩ : KPLattice.IsRankFn ρ) a ha r hr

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
  rw [← KPFull.PartB.Kr_eq_ceil]
  exact KPLattice.family_canonical (⟨h0, hmono, @hcov, hval⟩ : KPLattice.IsRankFn ρ) a r hr

end KPLattice.Plain
