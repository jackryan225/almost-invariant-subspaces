import KPLower.Invariant
import AlmostInvariant.VectorSpace

/-!
# Formalization of Proposition 3.3 and Proposition 6.1

This module formalizes two results from A. Polishchuk and J. Ryan,
*Almost Invariant Elements in Modular Lattices and Subspaces*:

1. **Proposition 3.3 (Sharpness of `2r - 1`).**
   For every integer `d ≥ 2`, setting `r = 2 ^ (d - 2)` and `Ω = 𝔽₂^d \ {0}` (size `4r - 1`):
   - **(a)** (`prop_3_3_a`, `prop_3_3_a_complex`): Over any division ring `K` with `(2 : K) ≠ 0`
     (in particular `ℂ`), with `G₁ = (Ω → ℤˣ) ⋊ GL_d(𝔽₂)` acting on `V = Ω → K` and
     `A = span {e_v : λ(v) = 1}` of dimension `2r`, the orbit has size `4r - 1`, distinct orbit
     members satisfy `d(A_λ, A_μ) = r`, and *every* subspace `W ≤ V` (invariant or not) satisfies
     `max_λ δ(A_λ, W) ≥ 2r - 1`.
   - **(b)** (`prop_3_3_b`, `prop_3_3_b_complex`): Over any division ring `K` of characteristic `0`
     (in particular `ℂ`), with `G₂ = GL_d(𝔽₂)` acting by permuting `Ω` on `V = Ω → K` and
     `A_H = span {e_v : v ∈ H \ {0}}` of dimension `2r - 1`, the orbit has size `4r - 1`,
     `d(A_H, g A_H) = r` for `g A_H ≠ A_H`, and the `G₂`-invariant subspaces of `V` are precisely
     `⊥`, `K · 1`, the augmentation hyperplane `W_aug`, and `⊤`, with total distances from `A_H`
     equal to `2r - 1`, `2r`, `2r + 1`, and `2r`, respectively.

2. **Proposition 6.1 (Failure of all order-statistic subspaces `A_m` for `r = 2`).**
   (`prop_6_1`, `prop_6_1_complex`): For every integer `t ≥ 3` and any field `K` containing a
   finite subgroup `H ≤ Kˣ` of order `N > t (t - 1)` (in particular `K = ℂ` with
   `H = rootsOfUnity (t * (t - 1) + 1) ℂ`), there exist a finite abelian group `G = H × C_t`,
   a `2t`-dimensional representation `V`, and a subspace `A ≤ V` with `d(A, gA) ≤ 2` for all
   `g ∈ G`, such that every symmetric order-statistic subspace `A_m` (`1 ≤ m ≤ |G · A|`) satisfies
   `max(d(A, A_m), d(A_m, A)) ≥ t - 1` and `δ(A, A_m) ≥ t`, whereas there is a `G`-invariant
   subspace `X ≤ V` with `d(A, X) = d(X, A) = 1` (hence `δ(A, X) = 2`).
-/

open Submodule Module KPB1.Astra

universe u

namespace KPLower.PolishchukProps

/-! ## Shared definitions and finite-dimensional distance helpers -/

section SharedHelpers

/-- The finite set of distinct translates `G · A` of a subspace `A` under a representation `ρ`. -/
noncomputable def orbitFinset {K V G : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V) :
    Finset (Submodule K V) := by
  classical
  exact Finset.univ.image (fun g : G => A.map (ρ g : V →ₗ[K] V))

/-- The symmetric order-statistic subspace `A_m = ∑_{S ⊆ I, |S| = m} ⋂_{B ∈ S} B`. -/
noncomputable def orderStatSubspace {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (I : Finset (Submodule K V)) (m : ℕ) : Submodule K V := by
  classical
  exact ⨆ S ∈ I.powersetCard m, ⨅ B ∈ S, B

private theorem d_eq_finrank {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : Submodule K V) :
    AlmostInvariant.d A B = (Module.finrank K (A ⧸ B.submoduleOf A) : ℕ∞) := by
  rw [AlmostInvariant.d, Module.length_eq_rank, ← Module.finrank_eq_rank, Cardinal.toENat_nat]

private theorem delta_eq_finrank {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : Submodule K V) :
    AlmostInvariant.delta A B =
      ((Module.finrank K (A ⧸ B.submoduleOf A) + Module.finrank K (B ⧸ A.submoduleOf B) : ℕ) : ℕ∞) := by
  rw [AlmostInvariant.delta, d_eq_finrank, d_eq_finrank, Nat.cast_add]

private theorem finrank_quot_bot {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (A : Submodule K V) :
    Module.finrank K (A ⧸ (⊥ : Submodule K V).submoduleOf A) = Module.finrank K A := by
  have hb : (⊥ : Submodule K V).submoduleOf A = ⊥ := by
    ext x; simp [Submodule.submoduleOf]
  rw [hb]
  exact (Submodule.quotEquivOfEqBot _ rfl).finrank_eq

private theorem finrank_bot_quot {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (A : Submodule K V) :
    Module.finrank K ((⊥ : Submodule K V) ⧸ A.submoduleOf (⊥ : Submodule K V)) = 0 := by
  have : Subsingleton ((⊥ : Submodule K V) ⧸ A.submoduleOf (⊥ : Submodule K V)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    congr 1
    exact Subsingleton.elim x y
  exact Module.finrank_zero_of_subsingleton

private theorem finrank_quot_top {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (A : Submodule K V) :
    Module.finrank K (A ⧸ (⊤ : Submodule K V).submoduleOf A) = 0 := by
  have ht : (⊤ : Submodule K V).submoduleOf A = ⊤ := by
    ext x; simp [Submodule.submoduleOf]
  rw [ht]
  have : Subsingleton (A ⧸ (⊤ : Submodule K A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

private theorem finrank_quot_eq_sub_inf {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A B : Submodule K V) :
    Module.finrank K (A ⧸ B.submoduleOf A) = Module.finrank K A - Module.finrank K ↥(A ⊓ B) := by
  have h := Submodule.finrank_quotient_add_finrank (B.submoduleOf A)
  have heq : Module.finrank K (B.submoduleOf A) = Module.finrank K ↥(A ⊓ B) := by
    let f : B.submoduleOf A ≃ₗ[K] ↥(A ⊓ B) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact f.finrank_eq
  rw [heq] at h
  omega

private theorem finrank_top_quot {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Submodule K V) :
    Module.finrank K ((⊤ : Submodule K V) ⧸ A.submoduleOf (⊤ : Submodule K V)) =
      Module.finrank K V - Module.finrank K A := by
  rw [finrank_quot_eq_sub_inf, top_inf_eq, finrank_top]

private theorem finrank_quot_prod {K E₁ E₂ : Type*} [DivisionRing K] [AddCommGroup E₁]
    [Module K E₁] [AddCommGroup E₂] [Module K E₂] [FiniteDimensional K E₁] [FiniteDimensional K E₂]
    (U₁ U₂ : Submodule K E₁) (V₁ V₂ : Submodule K E₂) :
    Module.finrank K ((U₁.prod V₁) ⧸ (U₂.prod V₂).submoduleOf (U₁.prod V₁)) =
      Module.finrank K (U₁ ⧸ U₂.submoduleOf U₁) + Module.finrank K (V₁ ⧸ V₂.submoduleOf V₁) := by
  let f : (U₁.prod V₁) →ₗ[K] (U₁ ⧸ U₂.submoduleOf U₁) × (V₁ ⧸ V₂.submoduleOf V₁) :=
    { toFun := fun z =>
        (Submodule.Quotient.mk ⟨z.1.1, z.2.1⟩, Submodule.Quotient.mk ⟨z.1.2, z.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker f = (U₂.prod V₂).submoduleOf (U₁.prod V₁) := by
    ext ⟨⟨x, y⟩, hx, hy⟩
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (⟨x, hx⟩ : U₁), Submodule.Quotient.mk (⟨y, hy⟩ : V₁)) = 0 ↔ _
    rw [Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    simp [Submodule.submoduleOf]
  have hsurj : Function.Surjective f := by
    rintro ⟨a, b⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact ⟨⟨(x, y), hx, hy⟩, rfl⟩
  have heq := (f.quotKerEquivOfSurjective hsurj).finrank_eq
  rw [hker, Module.finrank_prod] at heq
  exact heq

private theorem finrank_zeroOn_quot {K : Type u} [DivisionRing K] {P : Type} [Fintype P]
    [DecidableEq P] (X Y : Finset P) :
    Module.finrank K (zeroOn K X ⧸ (zeroOn K Y).submoduleOf (zeroOn K X)) = (Y \ X).card := by
  have h := rank_zeroOn_quot K X Y
  rw [← Module.finrank_eq_rank] at h
  exact_mod_cast h

private theorem finrank_zeroOn {K : Type u} [DivisionRing K] {P : Type} [Fintype P]
    [DecidableEq P] (X : Finset P) :
    Module.finrank K (zeroOn K X) = Fintype.card P - X.card := by
  rw [← finrank_quot_bot, ← zeroOn_univ K, finrank_zeroOn_quot,
    Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]

/-- For a finite-dimensional representation of a finite group, there exists an invariant subspace
that minimizes the orbit-sum distance `S ↦ ∑ g, δ(g A, S)` over *all* subspaces `S`. -/
private theorem exists_invariant_minimizer {K V G : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Group G] [Fintype G]
    (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V) :
    ∃ W : Submodule K V, (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) ∧
      ∀ S : Submodule K V,
        (Fintype.card G : ℕ∞) * AlmostInvariant.delta A W ≤
          AlmostInvariant.cost (AlmostInvariant.linearAct ρ) A S := by
  classical
  let α := AlmostInvariant.linearAct ρ
  have hA : AlmostInvariant.cost α A A ≠ ⊤ := by
    unfold AlmostInvariant.cost
    have hfin : ∀ g : G, AlmostInvariant.delta (AlmostInvariant.act α g A) A ≠ ⊤ := fun g => by
      rw [delta_eq_finrank]
      exact ENat.natCast_ne_top _
    exact ENat.sum_ne_top.mpr (fun g _ => hfin g)
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, ∀ S, AlmostInvariant.cost α A S₀ ≤ AlmostInvariant.cost α A S := by
    obtain ⟨y, ⟨S₀, rfl⟩, hy⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ∞))
      (Set.range (AlmostInvariant.cost α A)) ⟨_, A, rfl⟩
    exact ⟨S₀, fun S => not_lt.mp (hy _ ⟨S, rfl⟩)⟩
  set m := AlmostInvariant.cost α A S₀ with hm
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top hA (hS₀ A)
  have fin1 : ∀ S, AlmostInvariant.cost α A S = m → AlmostInvariant.d A S ≤ m := fun S hS =>
    (le_self_add.trans (AlmostInvariant.delta_le_cost α A S)).trans hS.le
  have fin2 : ∀ S, AlmostInvariant.cost α A S = m → AlmostInvariant.d S A ≤ m := fun S hS =>
    (le_add_self.trans (AlmostInvariant.delta_le_cost α A S)).trans hS.le
  have hinf : ∀ S T, AlmostInvariant.cost α A S = m → AlmostInvariant.cost α A T = m →
      AlmostInvariant.cost α A (S ⊓ T) = m := by
    intro S T hS hT
    refine le_antisymm ?_ (hS₀ _)
    have h := AlmostInvariant.cost_submodular α A S T
    rw [hS, hT] at h
    have h' : AlmostInvariant.cost α A (S ⊓ T) + m ≤ m + m :=
      (add_le_add le_rfl (hS₀ (S ⊔ T))).trans h
    exact (WithTop.add_le_add_iff_right hmtop).mp h'
  let p : Submodule K V → ℕ :=
    fun S => (m.toNat - (AlmostInvariant.d A S).toNat) + (AlmostInvariant.d S A).toNat
  obtain ⟨W, hWm, hWp⟩ : ∃ W, AlmostInvariant.cost α A W = m ∧
      ∀ S, AlmostInvariant.cost α A S = m → p W ≤ p S := by
    obtain ⟨y, ⟨W, hW, rfl⟩, hy⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ))
      (p '' {S | AlmostInvariant.cost α A S = m}) ⟨_, S₀, rfl, rfl⟩
    exact ⟨W, hW, fun S hS => not_lt.mp (hy _ ⟨S, hS, rfl⟩)⟩
  have hleast : ∀ S, AlmostInvariant.cost α A S = m → W ≤ S := by
    intro S hS
    have hI := hinf W S hWm hS
    have hp := hWp _ hI
    have a1 : AlmostInvariant.d A W ≤ AlmostInvariant.d A (W ⊓ S) :=
      AlmostInvariant.d_anti_right inf_le_left
    have b1 : AlmostInvariant.d (W ⊓ S) A ≤ AlmostInvariant.d W A :=
      AlmostInvariant.d_mono_left inf_le_left
    have tA : AlmostInvariant.d A W ≠ ⊤ := ne_top_of_le_ne_top hmtop (fin1 _ hWm)
    have tI : AlmostInvariant.d A (W ⊓ S) ≠ ⊤ := ne_top_of_le_ne_top hmtop (fin1 _ hI)
    have tW : AlmostInvariant.d W A ≠ ⊤ := ne_top_of_le_ne_top hmtop (fin2 _ hWm)
    have tJ : AlmostInvariant.d (W ⊓ S) A ≠ ⊤ := ne_top_of_le_ne_top hmtop (fin2 _ hI)
    have n1 : (AlmostInvariant.d A W).toNat ≤ (AlmostInvariant.d A (W ⊓ S)).toNat :=
      ENat.toNat_le_toNat a1 tI
    have n2 : (AlmostInvariant.d (W ⊓ S) A).toNat ≤ (AlmostInvariant.d W A).toNat :=
      ENat.toNat_le_toNat b1 tW
    have n3 : (AlmostInvariant.d A (W ⊓ S)).toNat ≤ m.toNat :=
      ENat.toNat_le_toNat (fin1 _ hI) hmtop
    simp only [p] at hp
    have e1 : (AlmostInvariant.d A W).toNat = (AlmostInvariant.d A (W ⊓ S)).toNat := by omega
    have e2 : (AlmostInvariant.d (W ⊓ S) A).toNat = (AlmostInvariant.d W A).toNat := by omega
    have e1' : AlmostInvariant.d A W = AlmostInvariant.d A (W ⊓ S) := by
      rw [← ENat.natCast_toNat tA, ← ENat.natCast_toNat tI, e1]
    have e2' : AlmostInvariant.d (W ⊓ S) A = AlmostInvariant.d W A := by
      rw [← ENat.natCast_toNat tJ, ← ENat.natCast_toNat tW, e2]
    have := AlmostInvariant.eq_of_d_eq (S := W) (S' := W ⊓ S) (U := A) inf_le_left e1' e2' tA tW
    rw [← this]
    exact inf_le_right
  have hinv : ∀ g : G, AlmostInvariant.act α g W = W := by
    have hle : ∀ g, W ≤ AlmostInvariant.act α g W :=
      fun g => hleast _ ((AlmostInvariant.cost_act α A W g).trans hWm)
    intro g
    refine le_antisymm ?_ (hle g)
    have h := AlmostInvariant.act_mono α g (hle g⁻¹)
    rwa [← AlmostInvariant.act_mul, mul_inv_cancel, AlmostInvariant.act_one] at h
  refine ⟨W, hinv, fun S => ?_⟩
  have hc : AlmostInvariant.cost α A W = (Fintype.card G : ℕ∞) * AlmostInvariant.delta A W := by
    unfold AlmostInvariant.cost
    rw [Finset.sum_congr rfl (fun g _ => ?_), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nth_rewrite 1 [← hinv g]
    exact AlmostInvariant.delta_act α g A W
  rw [← hc, hWm]
  exact hS₀ S

end SharedHelpers

/-! ## Part 1: Proposition 3.3 (Sharpness of `2r - 1`) -/

section Prop33

/-- The `d`-dimensional vector space over `𝔽₂`. -/
abbrev F2Vec (d : ℕ) := Fin d → ZMod 2

/-- The punctured space `Ω = 𝔽₂^d \ {0}`. -/
abbrev Omega (d : ℕ) := {v : F2Vec d // v ≠ 0}

/-- The general linear group `GL_d(𝔽₂)` realized as linear automorphisms of `𝔽₂^d`. -/
abbrev GLF2 (d : ℕ) := F2Vec d ≃ₗ[ZMod 2] F2Vec d

/-- Nonzero linear forms on `𝔽₂^d`. -/
abbrev NonzeroForm (d : ℕ) := {l : F2Vec d →ₗ[ZMod 2] ZMod 2 // l ≠ 0}

private theorem glf2_finite (d : ℕ) : Finite (GLF2 d) :=
  Finite.of_injective (fun g : GLF2 d => (g : F2Vec d → F2Vec d)) DFunLike.coe_injective

private theorem card_f2Vec (d : ℕ) : Fintype.card (F2Vec d) = 2 ^ d := by
  simp [F2Vec]

private theorem card_omega (d : ℕ) : Fintype.card (Omega d) = 2 ^ d - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun v : F2Vec d => v = 0)
  have h0 : Fintype.card {v : F2Vec d // v = 0} = 1 := Fintype.card_unique
  rw [card_f2Vec, h0] at h
  exact h

private theorem four_mul_two_pow_sub_two (d : ℕ) (hd : 2 ≤ d) :
    4 * 2 ^ (d - 2) = 2 ^ d := by
  have h1 : 4 = 2 ^ 2 := by norm_num
  rw [h1, ← pow_add, show 2 + (d - 2) = d by omega]

private theorem two_mul_two_pow_sub_two (d : ℕ) (hd : 2 ≤ d) :
    2 * 2 ^ (d - 2) = 2 ^ (d - 1) := by
  rw [← pow_succ']; congr 1; omega

/-- The permutation action of `GL_d(𝔽₂)` on `Ω = 𝔽₂^d \ {0}`. -/
def glPerm (d : ℕ) : GLF2 d →* Equiv.Perm (Omega d) where
  toFun g :=
    { toFun := fun v => ⟨g v.1, fun h => v.2 (g.injective (by simpa using h))⟩
      invFun := fun v => ⟨g.symm v.1, fun h => v.2 (g.symm.injective (by simpa using h))⟩
      left_inv := fun v => Subtype.ext (g.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (g.apply_symm_apply v.1) }
  map_one' := by
    ext v; rfl
  map_mul' g h := by
    ext v; rfl

private theorem glPerm_apply (d : ℕ) (g : GLF2 d) (v : Omega d) :
    (glPerm d g v).1 = g v.1 := rfl

private theorem glPerm_symm_apply (d : ℕ) (g : GLF2 d) (v : Omega d) :
    ((glPerm d g).symm v).1 = g.symm v.1 := rfl

/-- Over `𝔽₂`, any two distinct nonzero vectors are linearly independent. -/
private theorem linearIndependent_pair_f2 {d : ℕ} {v₁ v₂ : F2Vec d}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) :
    LinearIndependent (ZMod 2) (![v₁, v₂] : Fin 2 → F2Vec d) := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hc s with rfl | rfl <;> rcases hc t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exfalso; apply hv₂; simpa using hst
  · exfalso; apply hv₁; simpa using hst
  · exfalso; apply hne
    funext k
    have hk := congrFun hst k
    simp only [one_smul, Pi.add_apply, Pi.zero_apply] at hk
    have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact h2 _ _ hk

/-- `GL_d(𝔽₂)` acts doubly transitively on `Ω = 𝔽₂^d \ {0}`. -/
private theorem glPerm_two_transitive (d : ℕ) {v₁ v₂ w₁ w₂ : Omega d}
    (hv : v₁ ≠ v₂) (hw : w₁ ≠ w₂) :
    ∃ g : GLF2 d, glPerm d g v₁ = w₁ ∧ glPerm d g v₂ = w₂ := by
  have hv' : v₁.1 ≠ v₂.1 := fun h => hv (Subtype.ext h)
  have hw' : w₁.1 ≠ w₂.1 := fun h => hw (Subtype.ext h)
  have hliV := linearIndependent_pair_f2 v₁.2 v₂.2 hv'
  have hliW := linearIndependent_pair_f2 w₁.2 w₂.2 hw'
  let bU := Basis.span hliV
  let bU' := Basis.span hliW
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (bU.equiv bU' (Equiv.refl (Fin 2)))
  have key : ∀ i : Fin 2, g (![v₁.1, v₂.1] i) = ![w₁.1, w₂.1] i := by
    intro i
    have h := hg (bU i)
    rw [Basis.equiv_apply, Equiv.refl_apply] at h
    simp only [bU, bU', Basis.span_apply] at h
    exact h.symm
  exact ⟨g, Subtype.ext (key 0), Subtype.ext (key 1)⟩

/-- `GL_d(𝔽₂)` acts transitively on `Ω = 𝔽₂^d \ {0}` for `d ≥ 2`. -/
private theorem glPerm_transitive (d : ℕ) (hd : 2 ≤ d) (v w : Omega d) :
    ∃ g : GLF2 d, glPerm d g v = w := by
  have hcard : 2 ≤ Fintype.card (Omega d) := by
    rw [card_omega]
    have : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  obtain ⟨v', hv'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨w', hw'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) w
  obtain ⟨g, hg, _⟩ := glPerm_two_transitive d hv'.symm hw'.symm
  exact ⟨g, hg⟩

/-- The punctured hyperplane `{v ∈ Ω | l v = 0}` associated to a linear form `l`. -/
private noncomputable def hypFinset {d : ℕ} (l : F2Vec d →ₗ[ZMod 2] ZMod 2) : Finset (Omega d) := by
  classical
  exact Finset.univ.filter (fun v : Omega d => l v.1 = 0)

/-- The complement `{v ∈ Ω | l v = 1}` of the punctured hyperplane. -/
private noncomputable def offHypFinset {d : ℕ} (l : F2Vec d →ₗ[ZMod 2] ZMod 2) :
    Finset (Omega d) := by
  classical
  exact Finset.univ.filter (fun v : Omega d => l v.1 = 1)

private theorem hypFinset_map {d : ℕ} (g : GLF2 d) (l : F2Vec d →ₗ[ZMod 2] ZMod 2) :
    (hypFinset l).map (glPerm d g).toEmbedding = hypFinset (l.comp g.symm.toLinearMap) := by
  classical
  ext v
  simp only [hypFinset, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
    LinearMap.comp_apply, LinearEquiv.coe_coe, glPerm_symm_apply]

private theorem offHypFinset_map {d : ℕ} (g : GLF2 d) (l : F2Vec d →ₗ[ZMod 2] ZMod 2) :
    (offHypFinset l).map (glPerm d g).toEmbedding = offHypFinset (l.comp g.symm.toLinearMap) := by
  classical
  ext v
  simp only [offHypFinset, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
    LinearMap.comp_apply, LinearEquiv.coe_coe, glPerm_symm_apply]

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x; decide

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private theorem card_hypFinset {d : ℕ} (hd : 2 ≤ d) (l : F2Vec d →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) :
    (hypFinset l).card = 2 ^ (d - 1) - 1 := by
  classical
  have hsurj : Function.Surjective l := by
    obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra h
      push Not at h
      exact hl (LinearMap.ext h)
    have hv1 : l v = 1 := zmod2_eq_one_of_ne_zero hv
    intro y
    fin_cases y
    · exact ⟨0, map_zero l⟩
    · exact ⟨v, hv1⟩
  have hker_finrank : Module.finrank (ZMod 2) (LinearMap.ker l) = d - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega
  have hker_card : Fintype.card (LinearMap.ker l) = 2 ^ (d - 1) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hker_finrank]
  have hbij : (hypFinset l).card + 1 = Fintype.card (LinearMap.ker l) := by
    have h1 : (hypFinset l).card = Fintype.card {v : LinearMap.ker l // v ≠ 0} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun v => ⟨⟨v.1.1, by
            have := v.2
            simp only [hypFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this⟩, fun h => v.1.2 (congrArg Subtype.val h)⟩
          invFun := fun v => ⟨⟨v.1.1, fun h => v.2 (Subtype.ext h)⟩, by
            simp only [hypFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact v.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1]
    have h2 : Fintype.card {v : LinearMap.ker l // v ≠ 0} = Fintype.card (LinearMap.ker l) - 1 := by
      have h2 := Fintype.card_subtype_compl (fun v : LinearMap.ker l => v = 0)
      have h0 : Fintype.card {v : LinearMap.ker l // v = 0} = 1 := Fintype.card_unique
      rw [h0] at h2
      exact h2
    have hpos : 1 ≤ Fintype.card (LinearMap.ker l) := Fintype.card_pos
    omega
  omega

private theorem card_offHypFinset {d : ℕ} (hd : 2 ≤ d) (l : F2Vec d →ₗ[ZMod 2] ZMod 2)
    (hl : l ≠ 0) :
    (offHypFinset l).card = 2 ^ (d - 1) := by
  classical
  have hdisj : Disjoint (hypFinset l) (offHypFinset l) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [hypFinset, offHypFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    rw [hv1] at hv2
    exact zero_ne_one hv2
  have hunion : hypFinset l ∪ offHypFinset l = Finset.univ := by
    ext v
    simp only [hypFinset, offHypFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact zmod2_cases _
  have hsum : (hypFinset l).card + (offHypFinset l).card = Fintype.card (Omega d) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rw [card_hypFinset hd l hl, card_omega] at hsum
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← four_mul_two_pow_sub_two d hd, ← two_mul_two_pow_sub_two d hd]; ring
  have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- For two distinct nonzero linear forms `l₁, l₂` on `𝔽₂^d`, the fiber `{l₁ = 1, l₂ = 0}` has
cardinality `2 ^ (d - 2)`. -/
private theorem card_sdiff_hypFinset {d : ℕ} (hd : 2 ≤ d)
    (l₁ l₂ : F2Vec d →ₗ[ZMod 2] ZMod 2) (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hne : l₁ ≠ l₂) :
    (hypFinset l₂ \ hypFinset l₁).card = 2 ^ (d - 2) := by
  classical
  have hex_one_zero : ∀ a b : F2Vec d →ₗ[ZMod 2] ZMod 2, a ≠ 0 → a ≠ b →
      ∃ v : F2Vec d, a v = 1 ∧ b v = 0 := by
    intro a b ha hab
    obtain ⟨u, hu⟩ : ∃ u, a u ≠ b u := by
      by_contra h
      push Not at h
      exact hab (LinearMap.ext h)
    rcases zmod2_cases (a u) with hau | hau <;> rcases zmod2_cases (b u) with hbu | hbu
    · exact absurd (hau.trans hbu.symm) hu
    · obtain ⟨x, hx⟩ : ∃ x, a x ≠ 0 := by
        by_contra h
        push Not at h
        exact ha (LinearMap.ext h)
      have hax : a x = 1 := zmod2_eq_one_of_ne_zero hx
      rcases zmod2_cases (b x) with hbx | hbx
      · exact ⟨x, hax, hbx⟩
      · refine ⟨x + u, ?_, ?_⟩
        · rw [map_add, hax, hau]; decide
        · rw [map_add, hbx, hbu]; decide
    · exact ⟨u, hau, hbu⟩
    · exact absurd (hau.trans hbu.symm) hu
  obtain ⟨v10, hv10_1, hv10_2⟩ := hex_one_zero l₁ l₂ hl₁ hne
  obtain ⟨v01, hv01_2, hv01_1⟩ := hex_one_zero l₂ l₁ hl₂ hne.symm
  let Φ : F2Vec d →ₗ[ZMod 2] (ZMod 2 × ZMod 2) := l₁.prod l₂
  have hsurj : Function.Surjective Φ := by
    rintro ⟨y₁, y₂⟩
    fin_cases y₁ <;> fin_cases y₂
    · exact ⟨0, map_zero Φ⟩
    · exact ⟨v01, Prod.ext hv01_1 hv01_2⟩
    · exact ⟨v10, Prod.ext hv10_1 hv10_2⟩
    · refine ⟨v10 + v01, ?_⟩
      ext
      · change l₁ (v10 + v01) = 1
        rw [map_add, hv10_1, hv01_1]; decide
      · change l₂ (v10 + v01) = 1
        rw [map_add, hv10_2, hv01_2]; decide
  have hker_finrank : Module.finrank (ZMod 2) (LinearMap.ker Φ) = d - 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  have hker_card : Fintype.card (LinearMap.ker Φ) = 2 ^ (d - 2) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hker_finrank]
  rw [← hker_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun v => ⟨v.1.1 - v10, by
        have hv := v.2
        simp only [Finset.mem_sdiff, hypFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have h1 : l₁ v.1.1 = 1 := zmod2_eq_one_of_ne_zero hv.2
        rw [LinearMap.mem_ker]
        ext
        · change l₁ (v.1.1 - v10) = 0
          rw [map_sub, h1, hv10_1, sub_self]
        · change l₂ (v.1.1 - v10) = 0
          rw [map_sub, hv.1, hv10_2, sub_self]⟩
      invFun := fun k => ⟨⟨k.1 + v10, by
        intro h0
        have hk : l₁ (k.1 + v10) = 0 := by rw [h0, map_zero]
        have hk1 : l₁ k.1 = 0 := by
          have h := k.2
          rw [LinearMap.mem_ker] at h
          exact congrArg Prod.fst h
        rw [map_add, hk1, hv10_1, zero_add] at hk
        exact one_ne_zero hk⟩, by
        have hk := k.2
        rw [LinearMap.mem_ker] at hk
        have hk1 : l₁ k.1 = 0 := congrArg Prod.fst hk
        have hk2 : l₂ k.1 = 0 := congrArg Prod.snd hk
        simp only [Finset.mem_sdiff, hypFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [map_add, hk2, hv10_2, add_zero]
        · rw [map_add, hk1, hv10_1, zero_add]; exact one_ne_zero⟩
      left_inv := fun v => by ext; simp
      right_inv := fun k => by ext; simp }

private theorem card_sdiff_offHypFinset {d : ℕ} (hd : 2 ≤ d)
    (l₁ l₂ : F2Vec d →ₗ[ZMod 2] ZMod 2) (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hne : l₁ ≠ l₂) :
    (offHypFinset l₂ \ offHypFinset l₁).card = 2 ^ (d - 2) := by
  classical
  have heq : offHypFinset l₂ \ offHypFinset l₁ = hypFinset l₁ \ hypFinset l₂ := by
    ext v
    simp only [Finset.mem_sdiff, hypFinset, offHypFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases zmod2_cases (l₁ v.1) with h1 | h1 <;> rcases zmod2_cases (l₂ v.1) with h2 | h2 <;>
      simp [h1, h2]
  rw [heq]
  exact card_sdiff_hypFinset hd l₂ l₁ hl₂ hl₁ hne.symm

/-- `GL_d(𝔽₂)` acts transitively on nonzero linear forms on `𝔽₂^d`. -/
private theorem glf2_transitive_forms (d : ℕ) (_hd : 2 ≤ d)
    (l₁ l₂ : F2Vec d →ₗ[ZMod 2] ZMod 2) (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) :
    ∃ g : GLF2 d, l₁.comp g.symm.toLinearMap = l₂ := by
  obtain ⟨v₁, hv₁⟩ : ∃ v, l₁ v ≠ 0 := by
    by_contra h; push Not at h; exact hl₁ (LinearMap.ext h)
  obtain ⟨v₂, hv₂⟩ : ∃ v, l₂ v ≠ 0 := by
    by_contra h; push Not at h; exact hl₂ (LinearMap.ext h)
  have h1 : l₁ v₁ = 1 := zmod2_eq_one_of_ne_zero hv₁
  have h2 : l₂ v₂ = 1 := zmod2_eq_one_of_ne_zero hv₂
  have hsurj₁ : Function.Surjective l₁ := fun y => by
    rcases zmod2_cases y with rfl | rfl
    · exact ⟨0, map_zero l₁⟩
    · exact ⟨v₁, h1⟩
  have hsurj₂ : Function.Surjective l₂ := fun y => by
    rcases zmod2_cases y with rfl | rfl
    · exact ⟨0, map_zero l₂⟩
    · exact ⟨v₂, h2⟩
  have hfin : Module.finrank (ZMod 2) (LinearMap.ker l₁) =
      Module.finrank (ZMod 2) (LinearMap.ker l₂) := by
    have hk₁ := LinearMap.finrank_range_add_finrank_ker l₁
    have hk₂ := LinearMap.finrank_range_add_finrank_ker l₂
    rw [LinearMap.range_eq_top.mpr hsurj₁, finrank_top] at hk₁
    rw [LinearMap.range_eq_top.mpr hsurj₂, finrank_top] at hk₂
    omega
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofFinrankEq _ _ hfin)
  -- `m = l₂ ∘ g` vanishes on `ker l₁` and is nonzero, hence equals `l₁` over `𝔽₂`.
  have hker : ∀ x, l₁ x = 0 → l₂ (g x) = 0 := by
    intro x hx
    have h := hg ⟨x, hx⟩
    rw [← h]
    exact LinearMap.mem_ker.mp (LinearEquiv.ofFinrankEq _ _ hfin ⟨x, hx⟩).2
  have hm : ∀ x, l₂ (g x) = l₁ x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := hcon
    have hx1 : l₁ x = 1 := by
      rcases zmod2_cases (l₁ x) with h | h
      · exact absurd (by rw [hker x h, h]) hx
      · exact h
    have hx0 : l₂ (g x) = 0 := by
      rcases zmod2_cases (l₂ (g x)) with h | h
      · exact h
      · exact absurd (by rw [h, hx1]) hx
    apply hl₂
    refine LinearMap.ext fun y => ?_
    obtain ⟨z, rfl⟩ := g.surjective y
    rcases zmod2_cases (l₁ z) with hz | hz
    · simpa using hker z hz
    · have hzx : l₁ (z - x) = 0 := by rw [map_sub, hz, hx1, sub_self]
      have := hker (z - x) hzx
      rw [map_sub, map_sub, hx0, sub_zero] at this
      simpa using this
  refine ⟨g, LinearMap.ext fun y => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← hm, LinearEquiv.apply_symm_apply]

private theorem card_nonzeroForm (d : ℕ) : Nat.card (NonzeroForm d) = 2 ^ d - 1 := by
  classical
  have : Finite (F2Vec d →ₗ[ZMod 2] ZMod 2) := Module.finite_of_finite (ZMod 2)
  let : Fintype (F2Vec d →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hdual : Fintype.card (F2Vec d →ₗ[ZMod 2] ZMod 2) = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun]
  have h := Fintype.card_subtype_compl (fun l : F2Vec d →ₗ[ZMod 2] ZMod 2 => l = 0)
  have h0 : Fintype.card {l : F2Vec d →ₗ[ZMod 2] ZMod 2 // l = 0} = 1 := Fintype.card_unique
  rw [hdual, h0] at h
  rw [Nat.card_eq_fintype_card]
  exact h

/-- A canonical nonzero linear form on `𝔽₂^d` (the 0-th coordinate projection) for `d ≥ 2`. -/
private def baseForm (d : ℕ) (hd : 2 ≤ d) : F2Vec d →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj ⟨0, by omega⟩

private theorem baseForm_ne_zero (d : ℕ) (hd : 2 ≤ d) : baseForm d hd ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (Pi.single ⟨0, by omega⟩ 1)
  simp [baseForm] at this

private theorem zeroOn_injective {K : Type u} [DivisionRing K] {P : Type} [DecidableEq P]
    {X Y : Finset P} (h : zeroOn K X = zeroOn K Y) : X = Y := by
  ext p
  constructor
  · intro hp
    by_contra hpY
    have hmem : Pi.single p (1 : K) ∈ zeroOn K Y := by
      intro q hq
      have hne : q ≠ p := fun heq => hpY (heq ▸ hq)
      simp [Pi.single_eq_of_ne hne]
    rw [← h] at hmem
    have := hmem p hp
    simp at this
  · intro hp
    by_contra hpX
    have hmem : Pi.single p (1 : K) ∈ zeroOn K X := by
      intro q hq
      have hne : q ≠ p := fun heq => hpX (heq ▸ hq)
      simp [Pi.single_eq_of_ne hne]
    rw [h] at hmem
    have := hmem p hp
    simp at this

private theorem comp_symm_ne_zero {d : ℕ} {l : F2Vec d →ₗ[ZMod 2] ZMod 2} (hl : l ≠ 0)
    (g : GLF2 d) : l.comp g.symm.toLinearMap ≠ 0 := by
  intro h0
  apply hl
  refine LinearMap.ext fun v => ?_
  have := LinearMap.congr_fun h0 (g v)
  simpa using this

private theorem signed_map_hyp (K : Type u) [DivisionRing K] {d : ℕ}
    (l : F2Vec d →ₗ[ZMod 2] ZMod 2) (g : SignedGroup (glPerm d)) :
    (zeroOn K (hypFinset l)).map (signedRep (glPerm d) K g : (Omega d → K) →ₗ[K] (Omega d → K)) =
      zeroOn K (hypFinset (l.comp g.right.symm.toLinearMap)) := by
  classical
  rw [signedRep_map_zeroOn, hypFinset_map]

private theorem finrank_hyp_quot_ne (K : Type u) [DivisionRing K] {d : ℕ} (hd : 2 ≤ d)
    {l₁ l₂ : F2Vec d →ₗ[ZMod 2] ZMod 2} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (hne : l₁ ≠ l₂) :
    Module.finrank K (zeroOn K (hypFinset l₁) ⧸ (zeroOn K (hypFinset l₂)).submoduleOf
      (zeroOn K (hypFinset l₁))) = 2 ^ (d - 2) := by
  classical
  rw [finrank_zeroOn_quot, card_sdiff_hypFinset hd l₁ l₂ hl₁ hl₂ hne]

private theorem hypFinset_injective {d : ℕ} (hd : 2 ≤ d) {l₁ l₂ : F2Vec d →ₗ[ZMod 2] ZMod 2}
    (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (h : hypFinset l₁ = hypFinset l₂) : l₁ = l₂ := by
  classical
  by_contra hne
  have hc := card_sdiff_hypFinset hd l₁ l₂ hl₁ hl₂ hne
  rw [h, Finset.sdiff_self, Finset.card_empty] at hc
  have : 1 ≤ 2 ^ (d - 2) := Nat.one_le_two_pow
  omega

/-- **Proposition 3.3(a)** over any division ring `K` with `(2 : K) ≠ 0`.
For `d ≥ 2` and `r = 2^(d-2)`, the signed `GL_d(𝔽₂)`-orbit of `A_λ = span {e_v : λ(v) = 1}`
in `V = Ω → K` (`dim V = 4r - 1`, `dim A_λ = 2r`) has size `4r - 1`, pairwise directed distance
`r` between distinct translates, and *every* subspace `W ≤ V` (invariant or not) has total
distance at least `2r - 1` from some translate in the orbit. -/
theorem prop_3_3_a (K : Type u) [DivisionRing K] (hK : (2 : K) ≠ 0) (d : ℕ) (hd : 2 ≤ d) :
    let r := 2 ^ (d - 2)
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V),
      Module.finrank K V = 4 * r - 1 ∧
      Module.finrank K A = 2 * r ∧
      Nat.card (Set.range (fun g : G => A.map (ρ g : V →ₗ[K] V))) = 4 * r - 1 ∧
      (∀ g : G, Module.finrank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ r) ∧
      (∀ g₁ g₂ : G, A.map (ρ g₁ : V →ₗ[K] V) ≠ A.map (ρ g₂ : V →ₗ[K] V) →
        Module.finrank K
          ((A.map (ρ g₁ : V →ₗ[K] V)) ⧸
            (A.map (ρ g₂ : V →ₗ[K] V)).submoduleOf (A.map (ρ g₁ : V →ₗ[K] V))) = r) ∧
      (∀ W : Submodule K V, ∃ g : G,
        2 * r - 1 ≤
          Module.finrank K ((A.map (ρ g : V →ₗ[K] V)) ⧸ W.submoduleOf (A.map (ρ g : V →ₗ[K] V))) +
          Module.finrank K (W ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf W)) := by
  classical
  intro r
  have : Finite (GLF2 d) := glf2_finite d
  have : Finite (SignedGroup (glPerm d)) := signedGroup_finite (glPerm d)
  let : Fintype (SignedGroup (glPerm d)) := Fintype.ofFinite _
  have hl₀ : baseForm d hd ≠ 0 := baseForm_ne_zero d hd
  have h4r : 4 * r = 2 ^ d := four_mul_two_pow_sub_two d hd
  have h2r : 2 * r = 2 ^ (d - 1) := two_mul_two_pow_sub_two d hd
  have hrpos : 1 ≤ r := Nat.one_le_two_pow
  have hcardΩ : Fintype.card (Omega d) = 4 * r - 1 := by
    rw [card_omega, h4r]
  have hhyp : (hypFinset (baseForm d hd)).card = 2 * r - 1 := by
    rw [card_hypFinset hd _ hl₀, h2r]
  refine ⟨Omega d → K, inferInstance, inferInstance, inferInstance,
    SignedGroup (glPerm d), inferInstance, inferInstance, signedRep (glPerm d) K,
    zeroOn K (hypFinset (baseForm d hd)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Module.finrank_fintype_fun_eq_card, hcardΩ]
  · rw [finrank_zeroOn, hcardΩ, hhyp]; omega
  · -- Orbit size = 4r - 1 via bijection with nonzero linear forms
    simp only [signed_map_hyp]
    have hrange : Set.range (fun g : SignedGroup (glPerm d) =>
          zeroOn K (hypFinset ((baseForm d hd).comp g.right.symm.toLinearMap))) =
        Set.range (fun l : NonzeroForm d => zeroOn K (hypFinset l.1)) := by
      ext B
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨⟨_, comp_symm_ne_zero hl₀ g.right⟩, rfl⟩
      · rintro ⟨l, rfl⟩
        obtain ⟨g, hg⟩ := glf2_transitive_forms d hd _ l.1 hl₀ l.2
        exact ⟨SemidirectProduct.inr g, by simp [hg]⟩
    rw [hrange, Nat.card_range_of_injective, card_nonzeroForm d, h4r]
    intro l₁ l₂ heq
    exact Subtype.ext (hypFinset_injective hd l₁.2 l₂.2 (zeroOn_injective heq))
  · intro g
    rw [signed_map_hyp]
    by_cases h : baseForm d hd = (baseForm d hd).comp g.right.symm.toLinearMap
    · rw [← h, finrank_zeroOn_quot, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _
    · rw [finrank_hyp_quot_ne K hd hl₀ (comp_symm_ne_zero hl₀ g.right) h]
  · intro g₁ g₂ hne
    rw [signed_map_hyp, signed_map_hyp] at hne ⊢
    have hlne : (baseForm d hd).comp g₁.right.symm.toLinearMap ≠
        (baseForm d hd).comp g₂.right.symm.toLinearMap := fun heq => hne (by rw [heq])
    exact finrank_hyp_quot_ne K hd (comp_symm_ne_zero hl₀ _) (comp_symm_ne_zero hl₀ _) hlne
  · intro W
    obtain ⟨W₀, hW₀inv, hW₀min⟩ :=
      exists_invariant_minimizer (signedRep (glPerm d) K) (zeroOn K (hypFinset (baseForm d hd)))
    have hbot_or_top : W₀ = ⊥ ∨ W₀ = ⊤ :=
      signed_invariant_eq_bot_or_top (glPerm d) K hK (glPerm_transitive d hd) W₀ hW₀inv
    have hdelta_W₀ : ((2 * r - 1 : ℕ) : ℕ∞) ≤
        AlmostInvariant.delta (zeroOn K (hypFinset (baseForm d hd))) W₀ := by
      rw [delta_eq_finrank]
      rcases hbot_or_top with rfl | rfl
      · rw [finrank_quot_bot, finrank_bot_quot, add_zero, finrank_zeroOn, hcardΩ, hhyp]
        exact_mod_cast (by omega : 2 * r - 1 ≤ 4 * r - 1 - (2 * r - 1))
      · rw [finrank_quot_top, zero_add, finrank_top_quot, Module.finrank_fintype_fun_eq_card,
          finrank_zeroOn, hcardΩ, hhyp]
        exact_mod_cast (by omega : 2 * r - 1 ≤ 4 * r - 1 - (4 * r - 1 - (2 * r - 1)))
    have hcost_ge : (Fintype.card (SignedGroup (glPerm d)) : ℕ∞) * ((2 * r - 1 : ℕ) : ℕ∞) ≤
        AlmostInvariant.cost (AlmostInvariant.linearAct (signedRep (glPerm d) K))
          (zeroOn K (hypFinset (baseForm d hd))) W := by
      refine le_trans ?_ (hW₀min W)
      gcongr
    by_contra hall
    push Not at hall
    have hcost_lt :
        AlmostInvariant.cost (AlmostInvariant.linearAct (signedRep (glPerm d) K))
          (zeroOn K (hypFinset (baseForm d hd))) W <
          (Fintype.card (SignedGroup (glPerm d)) : ℕ∞) * ((2 * r - 1 : ℕ) : ℕ∞) := by
      unfold AlmostInvariant.cost
      have hcast : ∀ g : SignedGroup (glPerm d),
          AlmostInvariant.delta
            (AlmostInvariant.act (AlmostInvariant.linearAct (signedRep (glPerm d) K)) g
              (zeroOn K (hypFinset (baseForm d hd)))) W =
          ((Module.finrank K
              (((zeroOn K (hypFinset (baseForm d hd))).map
                (signedRep (glPerm d) K g : _ →ₗ[K] _)) ⧸
                W.submoduleOf ((zeroOn K (hypFinset (baseForm d hd))).map
                  (signedRep (glPerm d) K g : _ →ₗ[K] _))) +
            Module.finrank K
              (W ⧸ ((zeroOn K (hypFinset (baseForm d hd))).map
                (signedRep (glPerm d) K g : _ →ₗ[K] _)).submoduleOf W) : ℕ) : ℕ∞) :=
        fun g => delta_eq_finrank _ _
      simp_rw [hcast]
      rw [← Nat.cast_sum, ← Nat.cast_mul, Nat.cast_lt]
      calc _ < ∑ _g : SignedGroup (glPerm d), (2 * r - 1) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hall g)
        _ = Fintype.card (SignedGroup (glPerm d)) * (2 * r - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact not_lt_of_ge hcost_ge hcost_lt

/-- **Proposition 3.3(a)** specialized to `ℂ`. -/
theorem prop_3_3_a_complex (d : ℕ) (hd : 2 ≤ d) :
    let r := 2 ^ (d - 2)
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (V ≃ₗ[ℂ] V)) (A : Submodule ℂ V),
      Module.finrank ℂ V = 4 * r - 1 ∧
      Module.finrank ℂ A = 2 * r ∧
      Nat.card (Set.range (fun g : G => A.map (ρ g : V →ₗ[ℂ] V))) = 4 * r - 1 ∧
      (∀ g : G, Module.finrank ℂ (A ⧸ (A.map (ρ g : V →ₗ[ℂ] V)).submoduleOf A) ≤ r) ∧
      (∀ g₁ g₂ : G, A.map (ρ g₁ : V →ₗ[ℂ] V) ≠ A.map (ρ g₂ : V →ₗ[ℂ] V) →
        Module.finrank ℂ
          ((A.map (ρ g₁ : V →ₗ[ℂ] V)) ⧸
            (A.map (ρ g₂ : V →ₗ[ℂ] V)).submoduleOf (A.map (ρ g₁ : V →ₗ[ℂ] V))) = r) ∧
      (∀ W : Submodule ℂ V, ∃ g : G,
        2 * r - 1 ≤
          Module.finrank ℂ ((A.map (ρ g : V →ₗ[ℂ] V)) ⧸ W.submoduleOf (A.map (ρ g : V →ₗ[ℂ] V))) +
          Module.finrank ℂ (W ⧸ (A.map (ρ g : V →ₗ[ℂ] V)).submoduleOf W)) :=
  prop_3_3_a ℂ two_ne_zero d hd

/-! ### Part 1(b): Permutation representation of `GL_d(𝔽₂)` on `Ω = 𝔽₂^d \ {0}` -/

/-- The permutation representation of `GL_d(𝔽₂)` on `Ω → K` (without sign changes). -/
def permRep (K : Type u) [DivisionRing K] (d : ℕ) :
    GLF2 d →* ((Omega d → K) ≃ₗ[K] (Omega d → K)) where
  toFun g := LinearEquiv.piCongrLeft' K (fun _ : Omega d => K) (glPerm d g)
  map_one' := by
    apply LinearEquiv.ext
    intro f
    funext v
    change f ((glPerm d 1).symm v) = f v
    simp only [map_one, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    funext v
    change f ((glPerm d (g * h)).symm v) = f ((glPerm d h).symm ((glPerm d g).symm v))
    simp only [map_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

private theorem permRep_apply (K : Type u) [DivisionRing K] (d : ℕ) (g : GLF2 d)
    (f : Omega d → K) (v : Omega d) :
    permRep K d g f v = f ((glPerm d g).symm v) := rfl

private theorem permRep_symm_apply (K : Type u) [DivisionRing K] (d : ℕ) (g : GLF2 d)
    (f : Omega d → K) (v : Omega d) :
    (permRep K d g).symm f v = f (glPerm d g v) := by
  have h : permRep K d g (fun w => f (glPerm d g w)) = f := by
    funext w; rw [permRep_apply, Equiv.apply_symm_apply]
  nth_rw 1 [← h]
  rw [LinearEquiv.symm_apply_apply]

private theorem permRep_map_zeroOn (K : Type u) [DivisionRing K] (d : ℕ) (g : GLF2 d)
    (X : Finset (Omega d)) :
    (zeroOn K X).map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)) =
      zeroOn K (X.map (glPerm d g).toEmbedding) := by
  apply Submodule.ext
  intro v
  obtain ⟨f, rfl⟩ := (permRep K d g).surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  change (∀ p ∈ X, f p = 0) ↔ ∀ p ∈ X.map (glPerm d g).toEmbedding, permRep K d g f p = 0
  constructor
  · intro hf p hp
    rw [permRep_apply]
    exact hf _ (Finset.mem_map_equiv.mp hp)
  · intro hf p hp
    have h := hf (glPerm d g p) (Finset.mem_map_of_mem _ hp)
    rw [permRep_apply, Equiv.symm_apply_apply] at h
    exact h

/-- The 1-dimensional subspace `K · 1` of constant functions on `P`. -/
def constSubspace (K : Type u) [DivisionRing K] (P : Type) : Submodule K (P → K) :=
  Submodule.span K {(fun _ : P => (1 : K))}

/-- The coordinate-sum functional `f ↦ ∑ p, f p`. -/
def sumFunctional (K : Type u) [DivisionRing K] (P : Type) [Fintype P] : (P → K) →ₗ[K] K where
  toFun f := ∑ p : P, f p
  map_add' f g := Finset.sum_add_distrib
  map_smul' c f := by simp [Finset.mul_sum]

/-- The augmentation hyperplane `W_aug = {f : P → K | ∑ p, f p = 0}`. -/
def augSubspace (K : Type u) [DivisionRing K] (P : Type) [Fintype P] : Submodule K (P → K) :=
  LinearMap.ker (sumFunctional K P)

private theorem mem_constSubspace {K : Type u} [DivisionRing K] {P : Type} {f : P → K} :
    f ∈ constSubspace K P ↔ ∃ c : K, f = fun _ => c := by
  simp only [constSubspace, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext p; simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext p; simp⟩

private theorem mem_augSubspace {K : Type u} [DivisionRing K] {P : Type} [Fintype P]
    {f : P → K} :
    f ∈ augSubspace K P ↔ ∑ p : P, f p = 0 := Iff.rfl

private theorem constSubspace_invariant (K : Type u) [DivisionRing K] (d : ℕ) (g : GLF2 d) :
    (constSubspace K (Omega d)).map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)) =
      constSubspace K (Omega d) := by
  ext f
  rw [Submodule.mem_map_equiv]
  simp only [mem_constSubspace]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext v
    have h := congrFun hc ((glPerm d g).symm v)
    rw [permRep_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    funext v
    rw [permRep_symm_apply]

private theorem augSubspace_invariant (K : Type u) [DivisionRing K] (d : ℕ) (g : GLF2 d) :
    (augSubspace K (Omega d)).map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)) =
      augSubspace K (Omega d) := by
  ext f
  rw [Submodule.mem_map_equiv]
  simp only [mem_augSubspace]
  simp only [permRep_symm_apply]
  rw [Equiv.sum_comp (glPerm d g) f]

/-- Classification of `GL_d(𝔽₂)`-invariant subspaces of `Ω → K` in characteristic `0`:
the only invariant subspaces are `⊥`, `K · 1`, `W_aug`, and `⊤`. -/
theorem permRep_invariant_iff (K : Type u) [DivisionRing K] [CharZero K] (d : ℕ) (hd : 2 ≤ d)
    (W : Submodule K (Omega d → K)) :
    (∀ g : GLF2 d, W.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)) = W) ↔
      (W = ⊥ ∨ W = constSubspace K (Omega d) ∨ W = augSubspace K (Omega d) ∨ W = ⊤) := by
  classical
  constructor
  · intro hInv
    have hstable : ∀ (g : GLF2 d) (f : Omega d → K), f ∈ W → permRep K d g f ∈ W := by
      intro g f hf
      rw [← hInv g]
      exact Submodule.mem_map_of_mem hf
    by_cases hconst : W ≤ constSubspace K (Omega d)
    · by_cases hbot : W = ⊥
      · exact Or.inl hbot
      · right; left
        apply le_antisymm hconst
        obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨c, rfl⟩ := mem_constSubspace.mp (hconst hfW)
        have hc : c ≠ 0 := by
          intro hc0; subst hc0; exact hf0 rfl
        rw [constSubspace, Submodule.span_singleton_le_iff_mem]
        have h1 : c⁻¹ • (fun _ : Omega d => c) = (fun _ : Omega d => (1 : K)) := by
          funext v; simp [inv_mul_cancel₀ hc]
        rw [← h1]
        exact W.smul_mem c⁻¹ hfW
    · -- `W` contains a non-constant function `f`; we show `W_aug ≤ W`.
      obtain ⟨f, hfW, hfnc⟩ := SetLike.not_le_iff_exists.mp hconst
      have hne_vals : ∃ x₁ x₂ : Omega d, f x₁ ≠ f x₂ := by
        by_contra hall
        push Not at hall
        have hm : 3 ≤ Fintype.card (Omega d) := by
          rw [card_omega]
          have : 4 ≤ 2 ^ d := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
          omega
        obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Omega d))
        exact hfnc (mem_constSubspace.mpr ⟨f x₀, funext fun y => hall y x₀⟩)
      obtain ⟨x₁, x₂, hfx⟩ := hne_vals
      set m : ℕ := Fintype.card (Omega d)
      have hm3 : 3 ≤ m := by
        simp only [m, card_omega]
        have : 4 ≤ 2 ^ d := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
        omega
      set S : K := ∑ z : Omega d, f z
      have hx_good : ∃ x : Omega d, (m : K) * f x ≠ S := by
        by_contra h
        push Not at h
        have heq : (m : K) * f x₁ = (m : K) * f x₂ := (h x₁).trans (h x₂).symm
        have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact hfx (mul_left_cancel₀ hm0 heq)
      obtain ⟨x, hmx⟩ := hx_good
      have : Finite (GLF2 d) := glf2_finite d
      let : Fintype (GLF2 d) := Fintype.ofFinite _
      let Gx : Finset (GLF2 d) := Finset.univ.filter (fun g : GLF2 d => glPerm d g x = x)
      have hGx_pos : 0 < Gx.card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      let fbar : Omega d → K := ∑ g ∈ Gx, permRep K d g f
      have hfbarW : fbar ∈ W := W.sum_mem fun g _ => hstable g f hfW
      have hfbar_x : fbar x = (Gx.card : K) * f x := by
        simp only [fbar, Finset.sum_apply, permRep_apply]
        have hterm : ∀ g ∈ Gx, f ((glPerm d g).symm x) = f x := by
          intro g hg
          have hgx : glPerm d g x = x := (Finset.mem_filter.mp hg).2
          have hsymm : (glPerm d g).symm x = x := (Equiv.symm_apply_eq _).mpr hgx.symm
          rw [hsymm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hfbar_const_off : ∀ y z : Omega d, y ≠ x → z ≠ x → fbar y = fbar z := by
        intro y z hy hz
        obtain ⟨k, hkx, hky⟩ := glPerm_two_transitive d hy.symm hz.symm
        simp only [fbar, Finset.sum_apply, permRep_apply]
        refine Finset.sum_bij' (fun g _ => k * g) (fun g _ => k⁻¹ * g) ?_ ?_ ?_ ?_ ?_
        · intro g hg
          have hgx : glPerm d g x = x := (Finset.mem_filter.mp hg).2
          simp only [Gx, Finset.mem_filter, Finset.mem_univ, true_and, map_mul,
            Equiv.Perm.mul_apply, hgx, hkx]
        · intro g hg
          have hgx : glPerm d g x = x := (Finset.mem_filter.mp hg).2
          have hkx' : glPerm d k⁻¹ x = x := by
            rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hkx]
          simp only [Gx, Finset.mem_filter, Finset.mem_univ, true_and, map_mul,
            Equiv.Perm.mul_apply, hgx, hkx']
        · intro g _; simp
        · intro g _; simp
        · intro g _
          rw [map_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
            (Equiv.symm_apply_eq _).mpr hky.symm]
      obtain ⟨y₀, hy₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card (Omega d)) x
      set c : K := fbar y₀
      have hfbar_off : ∀ y : Omega d, y ≠ x → fbar y = c := fun y hy => hfbar_const_off y y₀ hy hy₀
      have hsum_fbar : ∑ z : Omega d, fbar z = (Gx.card : K) * S := by
        simp only [fbar, Finset.sum_apply]
        rw [Finset.sum_comm]
        have hterm : ∀ g ∈ Gx, ∑ z : Omega d, permRep K d g f z = S := fun g _ => by
          simp only [permRep_apply, S]
          exact Equiv.sum_comp (glPerm d g).symm f
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hsum_fbar2 : ∑ z : Omega d, fbar z = fbar x + ((m - 1 : ℕ) : K) * c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        congr 1
        rw [Finset.sum_congr rfl (fun z hz => hfbar_off z (Finset.ne_of_mem_erase hz)),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          nsmul_eq_mul]
      have hdiff_ne : fbar x - c ≠ 0 := by
        intro h0
        have heq : fbar x = c := sub_eq_zero.mp h0
        rw [hfbar_x] at heq
        have h1 : (Gx.card : K) * S = (Gx.card : K) * f x + ((m - 1 : ℕ) : K) * c := by
          rw [← hsum_fbar, hsum_fbar2, hfbar_x]
        rw [← heq] at h1
        have h2 : (Gx.card : K) * f x + ((m - 1 : ℕ) : K) * ((Gx.card : K) * f x) =
            (Gx.card : K) * ((m : K) * f x) := by
          have hm1 : (1 : K) + ((m - 1 : ℕ) : K) = (m : K) := by
            have : 1 + (m - 1) = m := by omega
            exact_mod_cast this
          have hcomm : ((m - 1 : ℕ) : K) * (Gx.card : K) = (Gx.card : K) * ((m - 1 : ℕ) : K) :=
            (Nat.cast_commute (m - 1) (Gx.card : K)).eq
          calc (Gx.card : K) * f x + ((m - 1 : ℕ) : K) * ((Gx.card : K) * f x)
              = (Gx.card : K) * f x + (Gx.card : K) * (((m - 1 : ℕ) : K) * f x) := by
                rw [← mul_assoc, hcomm, mul_assoc]
            _ = (Gx.card : K) * (f x + ((m - 1 : ℕ) : K) * f x) := by rw [← mul_add]
            _ = (Gx.card : K) * (((1 : K) + ((m - 1 : ℕ) : K)) * f x) := by
                rw [add_mul, one_mul]
            _ = (Gx.card : K) * ((m : K) * f x) := by rw [hm1]
        rw [h2] at h1
        have hGx0 : (Gx.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hGx_pos.ne'
        exact hmx (mul_left_cancel₀ hGx0 h1).symm
      -- Now for every `y ≠ x`, `Pi.single x 1 - Pi.single y 1 ∈ W`.
      have hpair : ∀ y : Omega d, Pi.single y (1 : K) - Pi.single x (1 : K) ∈ W := by
        intro y
        by_cases hyx : y = x
        · subst hyx; rw [sub_self]; exact W.zero_mem
        · obtain ⟨h, hh⟩ := glPerm_transitive d hd x y
          have hmem : permRep K d h fbar - fbar ∈ W := W.sub_mem (hstable h fbar hfbarW) hfbarW
          have hval : permRep K d h fbar - fbar =
              (fbar x - c) • (Pi.single y (1 : K) - Pi.single x (1 : K)) := by
            funext z
            rw [Pi.sub_apply, permRep_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            by_cases hzy : z = y
            · subst z
              have hhy : (glPerm d h).symm y = x := (Equiv.symm_apply_eq _).mpr hh.symm
              rw [hhy, hfbar_off y hyx, Pi.single_eq_same, Pi.single_eq_of_ne hyx, sub_zero,
                mul_one]
            · by_cases hzx : z = x
              · subst z
                have hhx : (glPerm d h).symm x ≠ x := by
                  intro heq
                  have : x = y := ((Equiv.symm_apply_eq _).mp heq).trans hh
                  exact hyx this.symm
                rw [hfbar_off _ hhx, Pi.single_eq_of_ne (Ne.symm hyx), Pi.single_eq_same,
                  zero_sub, mul_neg, mul_one, neg_sub]
              · have hhz : (glPerm d h).symm z ≠ x := by
                  intro heq
                  have : z = y := ((Equiv.symm_apply_eq _).mp heq).trans hh
                  exact hzy this
                rw [hfbar_off _ hhz, hfbar_off z hzx, sub_self, Pi.single_eq_of_ne hzy,
                  Pi.single_eq_of_ne hzx, sub_self, mul_zero]
          rw [hval] at hmem
          have hsmul := W.smul_mem (fbar x - c)⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul] at hsmul
      -- Hence `W_aug ≤ W`.
      have haug : augSubspace K (Omega d) ≤ W := by
        intro v hv
        rw [mem_augSubspace] at hv
        have hv_eq : v = ∑ y : Omega d, v y • (Pi.single y (1 : K) - Pi.single x (1 : K)) := by
          funext z
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
          rw [Finset.sum_sub_distrib]
          have h1 : ∑ y : Omega d, v y * ((Pi.single y (1 : K) : Omega d → K) z) = v z := by
            rw [Finset.sum_eq_single z]
            · simp
            · intro y _ hy; simp [Pi.single_eq_of_ne hy.symm]
            · intro h; exact absurd (Finset.mem_univ z) h
          have h2 : ∑ y : Omega d, v y * ((Pi.single x (1 : K) : Omega d → K) z) = 0 := by
            rw [← Finset.sum_mul, hv, zero_mul]
          rw [h1, h2, sub_zero]
        rw [hv_eq]
        exact W.sum_mem fun y _ => W.smul_mem (v y) (hpair y)
      right; right
      by_cases hWaug : W ≤ augSubspace K (Omega d)
      · exact Or.inl (le_antisymm hWaug haug)
      · right
        obtain ⟨w, hwW, hw_not⟩ := SetLike.not_le_iff_exists.mp hWaug
        have hsw : ∑ z : Omega d, w z ≠ 0 := hw_not
        apply top_unique
        intro v _
        let a : K := (∑ z : Omega d, v z) * (∑ z : Omega d, w z)⁻¹
        have hdiff : v - a • w ∈ augSubspace K (Omega d) := by
          rw [mem_augSubspace]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, a, mul_assoc, inv_mul_cancel₀ hsw, mul_one, sub_self]
        have hsum := W.add_mem (haug hdiff) (W.smul_mem a hwW)
        simpa [sub_add_cancel] using hsum
  · rintro (rfl | rfl | rfl | rfl)
    · intro g; simp
    · exact constSubspace_invariant K d
    · exact augSubspace_invariant K d
    · intro g
      rw [Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (permRep K d g).surjective

/-- **Proposition 3.3(b)** over any division ring `K` of characteristic `0` (in particular `ℂ`).
For `d ≥ 2`, `r = 2^(d-2)`, with `G₂ = GL_d(𝔽₂)` acting by permuting `Ω = 𝔽₂^d \ {0}` on
`V = Ω → K` and `A_H = span {e_v : v ∈ H \ {0}}` of dimension `2r - 1`:
- `|G₂ · A_H| = 4r - 1`,
- `d(A_H, g A_H) = r` whenever `g A_H ≠ A_H`,
- the `G₂`-invariant subspaces of `V` are precisely `⊥`, `K · 1`, `W_aug`, and `⊤`,
- their total distances from `A_H` are `2r - 1`, `2r`, `2r + 1`, and `2r`, respectively. -/
theorem prop_3_3_b (K : Type u) [DivisionRing K] [CharZero K] (d : ℕ) (hd : 2 ≤ d) :
    let r := 2 ^ (d - 2)
    let A_H : Submodule K (Omega d → K) := zeroOn K (offHypFinset (baseForm d hd))
    Module.finrank K (Omega d → K) = 4 * r - 1 ∧
    Module.finrank K A_H = 2 * r - 1 ∧
    Nat.card (Set.range (fun g : GLF2 d => A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)))) = 4 * r - 1 ∧
    (∀ g : GLF2 d, Module.finrank K (A_H ⧸ (A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K))).submoduleOf A_H) ≤ r) ∧
    (∀ g : GLF2 d, A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)) ≠ A_H →
      Module.finrank K (A_H ⧸ (A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K))).submoduleOf A_H) = r) ∧
    (∀ W : Submodule K (Omega d → K),
      (∀ g : GLF2 d, W.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)) = W) ↔
        (W = ⊥ ∨ W = constSubspace K (Omega d) ∨ W = augSubspace K (Omega d) ∨ W = ⊤)) ∧
    Module.finrank K (A_H ⧸ (⊥ : Submodule K (Omega d → K)).submoduleOf A_H) +
      Module.finrank K ((⊥ : Submodule K (Omega d → K)) ⧸ A_H.submoduleOf ⊥) = 2 * r - 1 ∧
    Module.finrank K (A_H ⧸ (constSubspace K (Omega d)).submoduleOf A_H) +
      Module.finrank K (constSubspace K (Omega d) ⧸ A_H.submoduleOf (constSubspace K (Omega d))) = 2 * r ∧
    Module.finrank K (A_H ⧸ (augSubspace K (Omega d)).submoduleOf A_H) +
      Module.finrank K (augSubspace K (Omega d) ⧸ A_H.submoduleOf (augSubspace K (Omega d))) = 2 * r + 1 ∧
    Module.finrank K (A_H ⧸ (⊤ : Submodule K (Omega d → K)).submoduleOf A_H) +
      Module.finrank K ((⊤ : Submodule K (Omega d → K)) ⧸ A_H.submoduleOf ⊤) = 2 * r := by
  classical
  intro r A_H
  have hl₀ : baseForm d hd ≠ 0 := baseForm_ne_zero d hd
  have h4r : 4 * r = 2 ^ d := four_mul_two_pow_sub_two d hd
  have h2r : 2 * r = 2 ^ (d - 1) := two_mul_two_pow_sub_two d hd
  have hrpos : 1 ≤ r := Nat.one_le_two_pow
  have hcardΩ : Fintype.card (Omega d) = 4 * r - 1 := by rw [card_omega, h4r]
  have hoff : (offHypFinset (baseForm d hd)).card = 2 * r := by
    rw [card_offHypFinset hd _ hl₀, h2r]
  have hdimV : Module.finrank K (Omega d → K) = 4 * r - 1 := by
    rw [Module.finrank_fintype_fun_eq_card, hcardΩ]
  have hdimA : Module.finrank K A_H = 2 * r - 1 := by
    rw [finrank_zeroOn, hcardΩ, hoff]; omega
  have hmapA : ∀ g : GLF2 d,
      A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)) =
        zeroOn K (offHypFinset ((baseForm d hd).comp g.symm.toLinearMap)) := by
    intro g
    rw [permRep_map_zeroOn, offHypFinset_map]
  -- Orbit size
  have horb : Nat.card (Set.range (fun g : GLF2 d =>
      A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)))) = 4 * r - 1 := by
    simp only [hmapA]
    have hrange : Set.range (fun g : GLF2 d =>
          zeroOn K (offHypFinset ((baseForm d hd).comp g.symm.toLinearMap))) =
        Set.range (fun l : NonzeroForm d => zeroOn K (offHypFinset l.1)) := by
      ext B
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨⟨_, comp_symm_ne_zero hl₀ g⟩, rfl⟩
      · rintro ⟨l, rfl⟩
        obtain ⟨g, hg⟩ := glf2_transitive_forms d hd _ l.1 hl₀ l.2
        exact ⟨g, by simp [hg]⟩
    rw [hrange, Nat.card_range_of_injective, card_nonzeroForm d, h4r]
    intro l₁ l₂ heq
    apply Subtype.ext
    by_contra hne
    have hc := card_sdiff_offHypFinset hd l₁.1 l₂.1 l₁.2 l₂.2 hne
    rw [zeroOn_injective heq, Finset.sdiff_self, Finset.card_empty] at hc
    omega
  -- Pairwise distances
  have hdist_le : ∀ g : GLF2 d,
      Module.finrank K (A_H ⧸ (A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K))).submoduleOf A_H) ≤ r := by
    intro g
    rw [hmapA, finrank_zeroOn_quot]
    by_cases h : baseForm d hd = (baseForm d hd).comp g.symm.toLinearMap
    · rw [← h, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _
    · rw [card_sdiff_offHypFinset hd _ _ hl₀ (comp_symm_ne_zero hl₀ g) h]
  have hdist_eq : ∀ g : GLF2 d, A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K)) ≠ A_H →
      Module.finrank K (A_H ⧸ (A_H.map (permRep K d g : (Omega d → K) →ₗ[K] (Omega d → K))).submoduleOf A_H) = r := by
    intro g hne
    rw [hmapA] at hne ⊢
    have hlne : baseForm d hd ≠ (baseForm d hd).comp g.symm.toLinearMap :=
      fun heq => hne (by rw [← heq])
    rw [finrank_zeroOn_quot, card_sdiff_offHypFinset hd _ _ hl₀ (comp_symm_ne_zero hl₀ g) hlne]
  -- Distance to `⊥`: 2r - 1
  have hdist_bot :
      Module.finrank K (A_H ⧸ (⊥ : Submodule K (Omega d → K)).submoduleOf A_H) +
        Module.finrank K ((⊥ : Submodule K (Omega d → K)) ⧸ A_H.submoduleOf ⊥) = 2 * r - 1 := by
    rw [finrank_quot_bot, finrank_bot_quot, add_zero, hdimA]
  -- Distance to `K · 1`: 2r
  have hdim_const : Module.finrank K (constSubspace K (Omega d)) = 1 := by
    have hne : (fun _ : Omega d => (1 : K)) ≠ 0 := by
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Omega d))
      intro h
      exact one_ne_zero (congrFun h v₀)
    exact finrank_span_singleton hne
  have hinf_const : A_H ⊓ constSubspace K (Omega d) = ⊥ := by
    rw [eq_bot_iff]
    intro f ⟨hfA, hfc⟩
    obtain ⟨c, rfl⟩ := mem_constSubspace.mp hfc
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (offHypFinset (baseForm d hd)).card)
    have hc : c = 0 := hfA v₀ hv₀
    subst hc
    exact Submodule.zero_mem _
  have hdist_const :
      Module.finrank K (A_H ⧸ (constSubspace K (Omega d)).submoduleOf A_H) +
        Module.finrank K (constSubspace K (Omega d) ⧸ A_H.submoduleOf (constSubspace K (Omega d))) =
      2 * r := by
    rw [finrank_quot_eq_sub_inf, finrank_quot_eq_sub_inf, inf_comm (constSubspace K (Omega d)),
      hinf_const, finrank_bot, Nat.sub_zero, Nat.sub_zero, hdimA, hdim_const]
    omega
  -- Distance to `W_aug`: 2r + 1
  have hdim_aug : Module.finrank K (augSubspace K (Omega d)) = 4 * r - 2 := by
    have hsurj : Function.Surjective (sumFunctional K (Omega d)) := by
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Omega d))
      intro c
      refine ⟨Pi.single v₀ c, ?_⟩
      change ∑ v : Omega d, Pi.single v₀ c v = c
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro v _ hv; simp [Pi.single_eq_of_ne hv]
      · intro h; exact absurd (Finset.mem_univ v₀) h
    have h := LinearMap.finrank_range_add_finrank_ker (sumFunctional K (Omega d))
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdimV] at h
    change Module.finrank K (LinearMap.ker (sumFunctional K (Omega d))) = 4 * r - 2
    omega
  have hd_A_aug : Module.finrank K (A_H ⧸ (augSubspace K (Omega d)).submoduleOf A_H) = 1 := by
    let φ : A_H →ₗ[K] K := (sumFunctional K (Omega d)).comp A_H.subtype
    have hker : LinearMap.ker φ = (augSubspace K (Omega d)).submoduleOf A_H := by
      ext f; simp [φ, augSubspace, Submodule.submoduleOf]
    have hsurj : Function.Surjective φ := by
      have hhyp_pos : 0 < (hypFinset (baseForm d hd)).card := by
        rw [card_hypFinset hd _ hl₀, ← h2r]; omega
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hhyp_pos
      intro c
      have hmem : Pi.single v₁ c ∈ A_H := by
        intro v hv
        have hne : v ≠ v₁ := by
          intro heq; subst heq
          simp only [hypFinset, offHypFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv
          rw [hv₁] at hv; exact zero_ne_one hv
        simp [Pi.single_eq_of_ne hne]
      refine ⟨⟨Pi.single v₁ c, hmem⟩, ?_⟩
      change ∑ v : Omega d, Pi.single v₁ c v = c
      rw [Finset.sum_eq_single v₁]
      · simp
      · intro v _ hv; simp [Pi.single_eq_of_ne hv]
      · intro h; exact absurd (Finset.mem_univ v₁) h
    have heq := (φ.quotKerEquivOfSurjective hsurj).finrank_eq
    rw [hker, Module.finrank_self] at heq
    exact heq
  have hinf_aug : Module.finrank K ↥(A_H ⊓ augSubspace K (Omega d)) = 2 * r - 2 := by
    have h := finrank_quot_eq_sub_inf A_H (augSubspace K (Omega d))
    rw [hd_A_aug, hdimA] at h
    have hle : Module.finrank K ↥(A_H ⊓ augSubspace K (Omega d)) ≤ Module.finrank K A_H :=
      Submodule.finrank_mono inf_le_left
    rw [hdimA] at hle
    omega
  have hdist_aug :
      Module.finrank K (A_H ⧸ (augSubspace K (Omega d)).submoduleOf A_H) +
        Module.finrank K (augSubspace K (Omega d) ⧸ A_H.submoduleOf (augSubspace K (Omega d))) =
      2 * r + 1 := by
    rw [hd_A_aug, finrank_quot_eq_sub_inf, inf_comm (augSubspace K (Omega d)), hdim_aug, hinf_aug]
    omega
  -- Distance to `⊤`: 2r
  have hdist_top :
      Module.finrank K (A_H ⧸ (⊤ : Submodule K (Omega d → K)).submoduleOf A_H) +
        Module.finrank K ((⊤ : Submodule K (Omega d → K)) ⧸ A_H.submoduleOf ⊤) = 2 * r := by
    rw [finrank_quot_top, zero_add, finrank_top_quot, hdimV, hdimA]
    omega
  exact ⟨hdimV, hdimA, horb, hdist_le, hdist_eq, permRep_invariant_iff K d hd,
    hdist_bot, hdist_const, hdist_aug, hdist_top⟩

/-- **Proposition 3.3(b)** specialized to `ℂ`. -/
theorem prop_3_3_b_complex (d : ℕ) (hd : 2 ≤ d) :
    let r := 2 ^ (d - 2)
    let A_H : Submodule ℂ (Omega d → ℂ) := zeroOn ℂ (offHypFinset (baseForm d hd))
    Module.finrank ℂ (Omega d → ℂ) = 4 * r - 1 ∧
    Module.finrank ℂ A_H = 2 * r - 1 ∧
    Nat.card (Set.range (fun g : GLF2 d => A_H.map (permRep ℂ d g : (Omega d → ℂ) →ₗ[ℂ] (Omega d → ℂ)))) = 4 * r - 1 ∧
    (∀ g : GLF2 d, Module.finrank ℂ (A_H ⧸ (A_H.map (permRep ℂ d g : (Omega d → ℂ) →ₗ[ℂ] (Omega d → ℂ))).submoduleOf A_H) ≤ r) ∧
    (∀ g : GLF2 d, A_H.map (permRep ℂ d g : (Omega d → ℂ) →ₗ[ℂ] (Omega d → ℂ)) ≠ A_H →
      Module.finrank ℂ (A_H ⧸ (A_H.map (permRep ℂ d g : (Omega d → ℂ) →ₗ[ℂ] (Omega d → ℂ))).submoduleOf A_H) = r) ∧
    (∀ W : Submodule ℂ (Omega d → ℂ),
      (∀ g : GLF2 d, W.map (permRep ℂ d g : (Omega d → ℂ) →ₗ[ℂ] (Omega d → ℂ)) = W) ↔
        (W = ⊥ ∨ W = constSubspace ℂ (Omega d) ∨ W = augSubspace ℂ (Omega d) ∨ W = ⊤)) ∧
    Module.finrank ℂ (A_H ⧸ (⊥ : Submodule ℂ (Omega d → ℂ)).submoduleOf A_H) +
      Module.finrank ℂ ((⊥ : Submodule ℂ (Omega d → ℂ)) ⧸ A_H.submoduleOf ⊥) = 2 * r - 1 ∧
    Module.finrank ℂ (A_H ⧸ (constSubspace ℂ (Omega d)).submoduleOf A_H) +
      Module.finrank ℂ (constSubspace ℂ (Omega d) ⧸ A_H.submoduleOf (constSubspace ℂ (Omega d))) = 2 * r ∧
    Module.finrank ℂ (A_H ⧸ (augSubspace ℂ (Omega d)).submoduleOf A_H) +
      Module.finrank ℂ (augSubspace ℂ (Omega d) ⧸ A_H.submoduleOf (augSubspace ℂ (Omega d))) = 2 * r + 1 ∧
    Module.finrank ℂ (A_H ⧸ (⊤ : Submodule ℂ (Omega d → ℂ)).submoduleOf A_H) +
      Module.finrank ℂ ((⊤ : Submodule ℂ (Omega d → ℂ)) ⧸ A_H.submoduleOf ⊤) = 2 * r :=
  prop_3_3_b ℂ d hd

end Prop33

/-! ## Part 2: Proposition 6.1 (Failure of all order-statistic subspaces `A_m` for `r = 2`) -/

section Prop61

variable {K : Type u} [Field K]

/-- Action of `Kˣ` on `Fin t → K` scaling coordinate `j` by `h ^ j`. -/
private def diagAct (t : ℕ) : Kˣ →* ((Fin t → K) ≃ₗ[K] (Fin t → K)) where
  toFun h := LinearEquiv.piCongrRight fun j : Fin t => LinearEquiv.smulOfUnit (h ^ (j : ℕ))
  map_one' := by
    ext x j; simp [LinearEquiv.smulOfUnit]
  map_mul' a b := by
    ext x j; simp [LinearEquiv.smulOfUnit, Units.smul_def, mul_pow, mul_assoc]

private theorem diagAct_apply (t : ℕ) (h : Kˣ) (x : Fin t → K) (j : Fin t) :
    diagAct t h x j = (h : K) ^ (j : ℕ) * x j := by
  simp [diagAct, LinearEquiv.smulOfUnit, Units.smul_def]

/-- The linear functional `λ_h(x) = ∑ j, (h⁻¹)^j * x_j`. -/
private def vandForm (t : ℕ) (h : Kˣ) : (Fin t → K) →ₗ[K] K :=
  ∑ j : Fin t, ((h⁻¹ : Kˣ) : K) ^ (j : ℕ) • LinearMap.proj j

private theorem vandForm_apply (t : ℕ) (h : Kˣ) (x : Fin t → K) :
    vandForm t h x = ∑ j : Fin t, ((h⁻¹ : Kˣ) : K) ^ (j : ℕ) * x j := by
  simp [vandForm]

/-- The hyperplane `H_h = ker λ_h`. -/
private def vandHyp (K : Type u) [Field K] (t : ℕ) (h : Kˣ) : Submodule K (Fin t → K) :=
  LinearMap.ker (vandForm t h)

private theorem map_vandHyp (t : ℕ) (h : Kˣ) :
    (vandHyp K t 1).map (diagAct t h : (Fin t → K) →ₗ[K] (Fin t → K)) = vandHyp K t h := by
  ext y
  simp only [Submodule.mem_map, vandHyp, LinearMap.mem_ker, vandForm_apply, inv_one, Units.val_one,
    one_pow, one_mul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearEquiv.coe_coe, diagAct_apply, ← mul_assoc, ← mul_pow, Units.inv_mul,
      one_pow, one_mul]
  · intro hy
    refine ⟨(diagAct t h).symm y, ?_, by simp⟩
    rw [← hy]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hxy : diagAct t h ((diagAct t h).symm y) j = y j := by simp
    rw [diagAct_apply] at hxy
    rw [← hxy, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

private theorem vandHyp_injective (t : ℕ) (ht : 2 ≤ t) :
    Function.Injective (vandHyp K t) := by
  intro h₁ h₂ heq
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h => by simp [i₀, i₁, Fin.ext_iff] at h
  let v : Fin t → K := Pi.single i₀ (1 : K) - Pi.single i₁ (h₁ : K)
  have hv_eval : ∀ h : Kˣ, vandForm t h v = 1 - ((h⁻¹ : Kˣ) : K) * (h₁ : K) := by
    intro h
    rw [vandForm_apply]
    have hsum :
        ∑ j : Fin t, ((h⁻¹ : Kˣ) : K) ^ (j : ℕ) * v j =
          ∑ j : Fin t, ((h⁻¹ : Kˣ) : K) ^ (j : ℕ) * (Pi.single i₀ (1 : K) : Fin t → K) j -
          ∑ j : Fin t, ((h⁻¹ : Kˣ) : K) ^ (j : ℕ) * (Pi.single i₁ (h₁ : K) : Fin t → K) j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [v, mul_sub]
    rw [hsum]
    have h1 : ∑ j : Fin t, ((h⁻¹ : Kˣ) : K) ^ (j : ℕ) * (Pi.single i₀ (1 : K) : Fin t → K) j = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h2 : ∑ j : Fin t, ((h⁻¹ : Kˣ) : K) ^ (j : ℕ) * (Pi.single i₁ (h₁ : K) : Fin t → K) j =
        ((h⁻¹ : Kˣ) : K) * (h₁ : K) := by
      rw [Finset.sum_eq_single i₁]
      · simp [i₁]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1, h2]
  have hv1 : v ∈ vandHyp K t h₁ := by
    change vandForm t h₁ v = 0
    rw [hv_eval, Units.inv_mul, sub_self]
  rw [heq] at hv1
  change vandForm t h₂ v = 0 at hv1
  rw [hv_eval, sub_eq_zero] at hv1
  apply Units.ext
  have hmul := congrArg (fun x => (h₂ : K) * x) hv1
  simpa [← mul_assoc, Units.mul_inv] using hmul.symm

private theorem finrank_vandHyp (t : ℕ) (ht : 0 < t) (h : Kˣ) :
    Module.finrank K (vandHyp K t h) = t - 1 := by
  have hsurj : Function.Surjective (vandForm t h) := by
    intro c
    refine ⟨Pi.single ⟨0, ht⟩ c, ?_⟩
    rw [vandForm_apply, Finset.sum_eq_single ⟨0, ht⟩]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hr := LinearMap.finrank_range_add_finrank_ker (vandForm t h)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hr
  change Module.finrank K (LinearMap.ker (vandForm t h)) = t - 1
  omega

private theorem finrank_vandHyp_quot_le_one (t : ℕ) (h : Kˣ) (U : Submodule K (Fin t → K)) :
    Module.finrank K (U ⧸ (vandHyp K t h).submoduleOf U) ≤ 1 := by
  have e : (vandHyp K t h).submoduleOf U = LinearMap.ker ((vandForm t h).comp U.subtype) := by
    ext x; simp [vandHyp, Submodule.submoduleOf]
  rw [e, (LinearMap.quotKerEquivRange ((vandForm t h).comp U.subtype)).finrank_eq]
  calc Module.finrank K (LinearMap.range ((vandForm t h).comp U.subtype))
      ≤ Module.finrank K K := Submodule.finrank_le _
    _ = 1 := Module.finrank_self K

/-- Vandermonde intersection: any `t` distinct hyperplanes `H_h` intersect in `⊥`. -/
private theorem iInf_vandHyp_eq_bot (t : ℕ) (T : Finset Kˣ) (hT : t ≤ T.card) :
    (⨅ h ∈ T, vandHyp K t h) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  simp only [Submodule.mem_iInf, vandHyp, LinearMap.mem_ker, vandForm_apply] at hx
  let q : Polynomial K := ∑ j : Fin t, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)
  have hcoef : ∀ j : Fin t, q.coeff j = x j := by
    intro j
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [ite_eq_right_iff]
      exact fun h => absurd (Fin.ext h.symm) hk
    · simp
  have hdeg : q.degree < t := Polynomial.degree_sum_fin_lt x
  have hq : q = 0 := by
    let f : Kˣ → K := fun h => ((h⁻¹ : Kˣ) : K)
    have hf : Function.Injective f := fun a b hab => inv_injective (Units.ext hab)
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (T.image f) ?_ ?_
    · rw [Finset.card_image_of_injective _ hf]
      exact lt_of_lt_of_le hdeg (by exact_mod_cast hT)
    · intro z hz
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
      have h0 := hx h hh
      rw [← h0]
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, f]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [Submodule.mem_bot]
  ext j
  rw [← hcoef j, hq]
  simp

/-- Any `t` distinct elements of `H` give `(t - 1)`-fold hyperplane intersections spanning `K^t`. -/
private theorem iSup_iInf_vandHyp_eq_top (t : ℕ) (H : Subgroup Kˣ) [Fintype H]
    (hH : t ≤ Fintype.card H) :
    (⨆ T ∈ (Finset.univ : Finset H).powersetCard (t - 1), ⨅ h ∈ T, vandHyp K t (h : Kˣ)) = ⊤ := by
  classical
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset H)) hH
  have heq : Fintype.card S = t := by rw [Fintype.card_coe, hScard]
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq heq).symm
  let hs : Fin t → H := fun i => (e i).1
  have hs_inj : Function.Injective hs := fun i j hij => e.injective (Subtype.ext hij)
  let Φ : (Fin t → K) →ₗ[K] (Fin t → K) :=
    LinearMap.pi (fun i : Fin t => vandForm t (hs i : Kˣ))
  have hker : LinearMap.ker Φ = ⊥ := by
    have hTcard : (Finset.univ.image (fun i : Fin t => (hs i : Kˣ))).card = t := by
      rw [Finset.card_image_of_injective _ (fun a b hab => hs_inj (Subtype.ext hab)),
        Finset.card_univ, Fintype.card_fin]
    have hbot := iInf_vandHyp_eq_bot (K := K) t
      (Finset.univ.image (fun i : Fin t => (hs i : Kˣ))) (by omega)
    rw [eq_bot_iff] at hbot ⊢
    intro x hx
    apply hbot
    rw [Submodule.mem_iInf]
    intro h
    rw [Submodule.mem_iInf]
    intro hh
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
    have hx' : Φ x = 0 := LinearMap.mem_ker.mp hx
    exact congrFun hx' i
  have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective Φ := LinearMap.surjective_of_injective hinj
  apply top_unique
  intro x _
  choose u hu using fun i : Fin t => hsurj (Pi.single i (1 : K))
  have hx_eq : x = ∑ i : Fin t, Φ x i • u i := by
    apply hinj
    rw [map_sum]
    funext j
    simp only [Finset.sum_apply, map_smul, hu, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hx_eq]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  let Ti : Finset H := (Finset.univ.erase i).image hs
  have hTi_mem : Ti ∈ (Finset.univ : Finset H).powersetCard (t - 1) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hs_inj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  refine Submodule.mem_iSup_of_mem Ti (Submodule.mem_iSup_of_mem hTi_mem ?_)
  rw [Submodule.mem_iInf]
  intro h
  rw [Submodule.mem_iInf]
  intro hh
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  change vandForm t (hs j : Kˣ) (u i) = 0
  have := congrFun (hu i) j
  simpa [Φ, Pi.single_eq_of_ne hji] using this

/-- Translation by `b` on `ZMod t → K`: `(τ_b y)(z) = y (z - b)`. -/
private def shiftEquiv (t : ℕ) (b : ZMod t) : (ZMod t → K) ≃ₗ[K] (ZMod t → K) where
  toFun y z := y (z - b)
  invFun y z := y (z + b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by funext z; simp
  right_inv y := by funext z; simp

/-- Cyclic shift action of `Multiplicative (ZMod t)` on `ZMod t → K`. -/
private def shiftAct (t : ℕ) :
    Multiplicative (ZMod t) →* ((ZMod t → K) ≃ₗ[K] (ZMod t → K)) where
  toFun b := shiftEquiv t (Multiplicative.toAdd b)
  map_one' := by
    apply LinearEquiv.ext
    intro y
    funext z
    change y (z - Multiplicative.toAdd 1) = y z
    simp
  map_mul' a b := by
    apply LinearEquiv.ext
    intro y
    funext z
    change y (z - Multiplicative.toAdd (a * b)) =
      y (z - Multiplicative.toAdd a - Multiplicative.toAdd b)
    rw [toAdd_mul, sub_sub]

private theorem shiftAct_apply (t : ℕ) (b : Multiplicative (ZMod t)) (y : ZMod t → K)
    (z : ZMod t) :
    shiftAct t b y z = y (z - Multiplicative.toAdd b) := rfl

/-- The coordinate line `L_b = K · e_b` in `ZMod t → K`. -/
private def coordLine (K : Type u) [Field K] (t : ℕ) (b : ZMod t) :
    Submodule K (ZMod t → K) :=
  Submodule.span K {Pi.single b (1 : K)}

private theorem map_coordLine (t : ℕ) (b : Multiplicative (ZMod t)) :
    (coordLine K t 0).map (shiftAct (K := K) t b : (ZMod t → K) →ₗ[K] (ZMod t → K)) =
      coordLine K t (Multiplicative.toAdd b) := by
  have h : (shiftAct (K := K) t b) (Pi.single 0 1) = Pi.single (Multiplicative.toAdd b) 1 := by
    funext z
    simp only [shiftAct_apply, Pi.single_apply, sub_eq_zero]
  rw [coordLine, coordLine, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, h]

private theorem coordLine_injective (t : ℕ) :
    Function.Injective (coordLine K t) := by
  intro b₁ b₂ heq
  have hmem : Pi.single b₁ (1 : K) ∈ coordLine K t b₂ := by
    rw [← heq]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [coordLine, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  by_contra hne
  have := congrFun hc b₁
  simp [hne] at this

private theorem coordLine_inf_eq_bot (t : ℕ) {b₁ b₂ : ZMod t} (hne : b₁ ≠ b₂) :
    coordLine K t b₁ ⊓ coordLine K t b₂ = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_inf] at hy
  obtain ⟨h1, h2⟩ := hy
  rw [coordLine, Submodule.mem_span_singleton] at h1 h2
  obtain ⟨c₁, rfl⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  have hval := congrFun hc₂ b₁
  simp only [Pi.smul_apply, Pi.single_apply, hne, ite_false, ite_true, smul_eq_mul,
    mul_zero, mul_one] at hval
  rw [Submodule.mem_bot, ← hval, zero_smul]

private theorem finrank_coordLine (t : ℕ) (b : ZMod t) :
    Module.finrank K (coordLine K t b) = 1 := by
  have hne : Pi.single b (1 : K) ≠ (0 : ZMod t → K) := by
    intro h
    have := congrFun h b
    simp at this
  exact finrank_span_singleton hne

private theorem iSup_coordLine_eq_top (t : ℕ) [NeZero t] :
    (⨆ b : ZMod t, coordLine K t b) = ⊤ := by
  apply top_unique
  intro y _
  rw [pi_eq_sum_univ' y]
  refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (y b) ?_
  exact Submodule.mem_iSup_of_mem b (Submodule.subset_span (Set.mem_singleton _))

/-- Sum of direct products of submodules equals the direct product of their sums. -/
private theorem iSup_prod_eq_prod_iSup {ι : Sort*} {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    (U : ι → Submodule K E₁) (W : ι → Submodule K E₂) :
    (⨆ i : ι, (U i).prod (W i)) = (⨆ i : ι, U i).prod (⨆ i : ι, W i) := by
  apply le_antisymm
  · exact iSup_le fun i => Submodule.prod_mono (le_iSup U i) (le_iSup W i)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h1 : (x, (0 : E₂)) ∈ ⨆ i : ι, (U i).prod (W i) := by
      have hle : (⨆ i : ι, U i).map (LinearMap.inl K E₁ E₂) ≤ ⨆ i : ι, (U i).prod (W i) := by
        rw [Submodule.map_iSup]
        refine iSup_le fun i => ?_
        rintro _ ⟨u, hu, rfl⟩
        exact Submodule.mem_iSup_of_mem i ⟨hu, (W i).zero_mem⟩
      exact hle ⟨x, hx, rfl⟩
    have h2 : ((0 : E₁), y) ∈ ⨆ i : ι, (U i).prod (W i) := by
      have hle : (⨆ i : ι, W i).map (LinearMap.inr K E₁ E₂) ≤ ⨆ i : ι, (U i).prod (W i) := by
        rw [Submodule.map_iSup]
        refine iSup_le fun i => ?_
        rintro _ ⟨w, hw, rfl⟩
        exact Submodule.mem_iSup_of_mem i ⟨(U i).zero_mem, hw⟩
      exact hle ⟨y, hy, rfl⟩
    have hsum := (⨆ i : ι, (U i).prod (W i)).add_mem h1 h2
    simpa using hsum

/-- Meet of direct products of submodules equals the direct product of their meets. -/
private theorem iInf_prod_eq_prod_iInf {ι : Sort*} {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    (U : ι → Submodule K E₁) (W : ι → Submodule K E₂) :
    (⨅ i : ι, (U i).prod (W i)) = (⨅ i : ι, U i).prod (⨅ i : ι, W i) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_iInf, Submodule.mem_prod, forall_and]

/-- Same as `iSup_prod_eq_prod_iSup`, for a bounded supremum. -/
private theorem iSup₂_prod_eq_prod_iSup₂ {ι : Type*} {p : ι → Prop} {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    (U : ∀ i, p i → Submodule K E₁) (W : ∀ i, p i → Submodule K E₂) :
    (⨆ i, ⨆ h : p i, (U i h).prod (W i h)) =
      (⨆ i, ⨆ h : p i, U i h).prod (⨆ i, ⨆ h : p i, W i h) := by
  simp only [iSup_subtype']
  exact iSup_prod_eq_prod_iSup _ _

private theorem map_prodCongr_prod {E₁ E₂ : Type*} [AddCommGroup E₁] [Module K E₁]
    [AddCommGroup E₂] [Module K E₂]
    (e₁ : E₁ ≃ₗ[K] E₁) (e₂ : E₂ ≃ₗ[K] E₂) (U : Submodule K E₁) (W : Submodule K E₂) :
    (U.prod W).map (e₁.prodCongr e₂ : (E₁ × E₂) →ₗ[K] (E₁ × E₂)) =
      (U.map (e₁ : E₁ →ₗ[K] E₁)).prod (W.map (e₂ : E₂ →ₗ[K] E₂)) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_map_equiv, Submodule.mem_prod, LinearEquiv.prodCongr_symm,
    LinearEquiv.prodCongr_apply]

/-- The representation `ρ(h, b) = diag(h^j) × (shift by b)` of `H × C_t` on
`K^t × K^{ℤ/t}` used in Proposition 6.1. -/
private def rho61 (t : ℕ) (H : Subgroup Kˣ) :
    (H × Multiplicative (ZMod t)) →*
      (((Fin t → K) × (ZMod t → K)) ≃ₗ[K] ((Fin t → K) × (ZMod t → K))) where
  toFun g := (diagAct t (g.1 : Kˣ)).prodCongr (shiftAct t g.2)
  map_one' := by
    apply LinearEquiv.ext
    rintro ⟨x, y⟩
    simp only [Prod.fst_one, Prod.snd_one, OneMemClass.coe_one, map_one]
    rfl
  map_mul' g₁ g₂ := by
    apply LinearEquiv.ext
    rintro ⟨x, y⟩
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    rfl

private theorem rho61_map_prod (t : ℕ) (H : Subgroup Kˣ) (g : H × Multiplicative (ZMod t))
    (U : Submodule K (Fin t → K)) (W : Submodule K (ZMod t → K)) :
    (U.prod W).map (rho61 t H g :
        ((Fin t → K) × (ZMod t → K)) →ₗ[K] ((Fin t → K) × (ZMod t → K))) =
      (U.map (diagAct t (g.1 : Kˣ) : (Fin t → K) →ₗ[K] (Fin t → K))).prod
        (W.map (shiftAct (K := K) t g.2 : (ZMod t → K) →ₗ[K] (ZMod t → K))) :=
  map_prodCongr_prod _ _ _ _

/-- The bounded order-statistic subspace of an injectively indexed orbit can be computed over
subsets of the index set. -/
private theorem orderStat_image_eq {G E : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup E] [Module K E] [DecidableEq (Submodule K E)]
    (f : G → Submodule K E) (hf : Function.Injective f) (m : ℕ) :
    orderStatSubspace (Finset.univ.image f) m =
      ⨆ S ∈ (Finset.univ : Finset G).powersetCard m, ⨅ g ∈ S, f g := by
  classical
  unfold orderStatSubspace
  apply le_antisymm
  · refine iSup₂_le fun T hT => ?_
    rw [Finset.mem_powersetCard] at hT
    let S : Finset G := Finset.univ.filter (fun g : G => f g ∈ T)
    have hST : S.image f = T := by
      ext B
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact hg
      · intro hBT
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp (hT.1 hBT)
        exact ⟨g, hBT, rfl⟩
    have hScard : S.card = m := by
      rw [← Finset.card_image_of_injective S hf, hST, hT.2]
    refine le_iSup_of_le S
      (le_iSup_of_le (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩) ?_)
    refine le_iInf₂ fun g hg => ?_
    exact iInf₂_le (f g) (Finset.mem_filter.mp hg).2
  · refine iSup₂_le fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    have hTmem : S.image f ∈ (Finset.univ.image f).powersetCard m := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.image_subset_image (Finset.subset_univ _), by
        rw [Finset.card_image_of_injective _ hf, hS.2]⟩
    refine le_iSup_of_le (S.image f) (le_iSup_of_le hTmem ?_)
    refine le_iInf₂ fun B hB => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hB
    exact iInf₂_le g hg

/-- **Proposition 6.1** over any field `K` with a finite multiplicative subgroup `H ≤ Kˣ`
of order `|H| > t (t - 1)`. -/
theorem prop_6_1 (t : ℕ) (ht : 3 ≤ t) (H : Subgroup Kˣ) [Fintype H]
    (hH : t * (t - 1) < Fintype.card H) :
    ∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G)
      (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V),
      (∀ g : G, Module.finrank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ 2) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ (orbitFinset ρ A).card →
        let Am := orderStatSubspace (orbitFinset ρ A) m
        t - 1 ≤ max (Module.finrank K (A ⧸ Am.submoduleOf A))
                    (Module.finrank K (Am ⧸ A.submoduleOf Am)) ∧
        t ≤ Module.finrank K (A ⧸ Am.submoduleOf A) +
            Module.finrank K (Am ⧸ A.submoduleOf Am)) ∧
      ∃ X : Submodule K V,
        (∀ g : G, X.map (ρ g : V →ₗ[K] V) = X) ∧
        Module.finrank K (A ⧸ X.submoduleOf A) = 1 ∧
        Module.finrank K (X ⧸ A.submoduleOf X) = 1 := by
  classical
  have : NeZero t := ⟨by omega⟩
  let G := H × Multiplicative (ZMod t)
  let V := (Fin t → K) × (ZMod t → K)
  let ρ : G →* (V ≃ₗ[K] V) := rho61 t H
  let A : Submodule K V := (vandHyp K t 1).prod (coordLine K t 0)
  have hmap : ∀ g : G, A.map (ρ g : V →ₗ[K] V) =
      (vandHyp K t (g.1 : Kˣ)).prod (coordLine K t (Multiplicative.toAdd g.2)) := by
    intro g
    rw [rho61_map_prod, map_vandHyp, map_coordLine]
  -- Injectivity of orbit map (trivial stabilizer)
  have horb_inj : Function.Injective (fun g : G => A.map (ρ g : V →ₗ[K] V)) := by
    intro g₁ g₂ heq
    simp only [hmap] at heq
    have h1 : vandHyp K t (g₁.1 : Kˣ) = vandHyp K t (g₂.1 : Kˣ) := by
      ext x
      have := SetLike.ext_iff.mp heq (x, 0)
      constructor
      · intro hx
        exact (Submodule.mem_prod.mp
          (this.mp (Submodule.mem_prod.mpr ⟨hx, Submodule.zero_mem _⟩))).1
      · intro hx
        exact (Submodule.mem_prod.mp
          (this.mpr (Submodule.mem_prod.mpr ⟨hx, Submodule.zero_mem _⟩))).1
    have h2 : coordLine K t (Multiplicative.toAdd g₁.2) =
        coordLine K t (Multiplicative.toAdd g₂.2) := by
      ext y
      have := SetLike.ext_iff.mp heq (0, y)
      constructor
      · intro hy
        exact (Submodule.mem_prod.mp
          (this.mp (Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, hy⟩))).2
      · intro hy
        exact (Submodule.mem_prod.mp
          (this.mpr (Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, hy⟩))).2
    exact Prod.ext (Subtype.ext (vandHyp_injective t (by omega) h1))
      (Multiplicative.toAdd.injective (coordLine_injective t h2))
  -- Rewrite `orderStatSubspace (orbitFinset ρ A) m` over `S ∈ (univ : Finset G).powersetCard m`
  have hAm_eq : ∀ m : ℕ,
      orderStatSubspace (orbitFinset ρ A) m =
        ⨆ S ∈ (Finset.univ : Finset G).powersetCard m,
          ⨅ g ∈ S, A.map (ρ g : V →ₗ[K] V) := fun m => by
    unfold orbitFinset
    exact orderStat_image_eq _ horb_inj m
  have horb_card : (orbitFinset ρ A).card = Fintype.card H * t := by
    unfold orbitFinset
    rw [Finset.card_image_of_injective _ horb_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_multiplicative, ZMod.card]
  -- Define `Xm` and `Ym` and show `A_m = Xm.prod Ym`
  let Xm : ℕ → Submodule K (Fin t → K) := fun m =>
    ⨆ S ∈ (Finset.univ : Finset G).powersetCard m, ⨅ g ∈ S, vandHyp K t (g.1 : Kˣ)
  let Ym : ℕ → Submodule K (ZMod t → K) := fun m =>
    ⨆ S ∈ (Finset.univ : Finset G).powersetCard m,
      ⨅ g ∈ S, coordLine K t (Multiplicative.toAdd g.2)
  have hAm_prod : ∀ m : ℕ, orderStatSubspace (orbitFinset ρ A) m = (Xm m).prod (Ym m) := by
    intro m
    rw [hAm_eq m]
    have hsplit : ∀ S : Finset G,
        (⨅ g ∈ S, A.map (ρ g : V →ₗ[K] V)) =
          (⨅ g ∈ S, vandHyp K t (g.1 : Kˣ)).prod
            (⨅ g ∈ S, coordLine K t (Multiplicative.toAdd g.2)) := by
      intro S
      simp only [hmap]
      exact (iInf_congr fun g => iInf_prod_eq_prod_iInf
        (fun _ : g ∈ S => vandHyp K t (g.1 : Kˣ))
        (fun _ : g ∈ S => coordLine K t (Multiplicative.toAdd g.2))).trans
        (iInf_prod_eq_prod_iInf _ _)
    simp only [hsplit]
    exact iSup₂_prod_eq_prod_iSup₂ _ _
  -- Antitonicity of `Xm` and `Ym`
  have hXm_anti : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → Xm m₂ ≤ Xm m₁ := by
    intro m₁ m₂ hle
    refine iSup₂_le fun S₂ hS₂ => ?_
    rw [Finset.mem_powersetCard] at hS₂
    obtain ⟨S₁, hsub, hcard₁⟩ := Finset.exists_subset_card_eq (hS₂.2.symm ▸ hle)
    refine le_trans (iInf₂_mono' fun g hg => ⟨g, hsub hg, le_rfl⟩) ?_
    exact le_iSup₂_of_le S₁ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard₁⟩) le_rfl
  have hYm_anti : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → Ym m₂ ≤ Ym m₁ := by
    intro m₁ m₂ hle
    refine iSup₂_le fun S₂ hS₂ => ?_
    rw [Finset.mem_powersetCard] at hS₂
    obtain ⟨S₁, hsub, hcard₁⟩ := Finset.exists_subset_card_eq (hS₂.2.symm ▸ hle)
    refine le_trans (iInf₂_mono' fun g hg => ⟨g, hsub hg, le_rfl⟩) ?_
    exact le_iSup₂_of_le S₁ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard₁⟩) le_rfl
  -- Evaluate `Xm m`
  have hXm_top : ∀ m : ℕ, m ≤ t * (t - 1) → Xm m = ⊤ := by
    intro m hm
    apply top_unique
    refine le_trans ?_ (hXm_anti hm)
    have hHge : t ≤ Fintype.card H := by
      have : t ≤ t * (t - 1) := Nat.le_mul_of_pos_right t (by omega)
      omega
    rw [← iSup_iInf_vandHyp_eq_top (K := K) t H hHge]
    refine iSup₂_le fun T hT => ?_
    rw [Finset.mem_powersetCard] at hT
    let S : Finset G := T ×ˢ (Finset.univ : Finset (Multiplicative (ZMod t)))
    have hScard : S.card = t * (t - 1) := by
      rw [Finset.card_product, hT.2, Finset.card_univ, Fintype.card_multiplicative, ZMod.card,
        mul_comm]
    refine le_iSup₂_of_le S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩) ?_
    refine le_iInf₂ fun g hg => ?_
    exact iInf₂_le g.1 (Finset.mem_product.mp hg).1
  have hXm_bot : ∀ m : ℕ, t * (t - 1) < m → Xm m = ⊥ := by
    intro m hm
    rw [eq_bot_iff]
    refine iSup₂_le fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    let T : Finset H := S.image Prod.fst
    have hsub : S ⊆ T ×ˢ (Finset.univ : Finset (Multiplicative (ZMod t))) := by
      intro g hg
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hg, Finset.mem_univ _⟩
    have hcard_le : S.card ≤ T.card * t := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ, Fintype.card_multiplicative, ZMod.card] at h1
      exact h1
    have hTge : t ≤ T.card := by
      have : t * (t - 1) < T.card * t := lt_of_lt_of_le (hS.2.symm ▸ hm) hcard_le
      by_contra hlt
      have h2 : T.card * t ≤ (t - 1) * t := Nat.mul_le_mul_right t (by omega)
      rw [Nat.mul_comm (t - 1) t] at h2
      omega
    let TK : Finset Kˣ := T.image Subtype.val
    have hTKcard : t ≤ TK.card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hTge
    rw [← iInf_vandHyp_eq_bot (K := K) t TK hTKcard]
    refine le_iInf₂ fun h hh => ?_
    obtain ⟨h', hh', rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh'
    exact iInf₂_le g hg
  -- Evaluate `Ym m`
  have hYm_top : ∀ m : ℕ, m ≤ Fintype.card H → Ym m = ⊤ := by
    intro m hm
    apply top_unique
    refine le_trans ?_ (hYm_anti hm)
    rw [← iSup_coordLine_eq_top (K := K) t]
    refine iSup_le fun b => ?_
    let S : Finset G := (Finset.univ : Finset H) ×ˢ {Multiplicative.ofAdd b}
    have hScard : S.card = Fintype.card H := by
      rw [Finset.card_product, Finset.card_univ, Finset.card_singleton, mul_one]
    refine le_iSup₂_of_le S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩) ?_
    refine le_iInf₂ fun g hg => ?_
    have hgb : g.2 = Multiplicative.ofAdd b := Finset.mem_singleton.mp (Finset.mem_product.mp hg).2
    rw [hgb, toAdd_ofAdd]
  have hYm_bot : ∀ m : ℕ, Fintype.card H < m → Ym m = ⊥ := by
    intro m hm
    rw [eq_bot_iff]
    refine iSup₂_le fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    have htwo : ∃ g₁ ∈ S, ∃ g₂ ∈ S, g₁.2 ≠ g₂.2 := by
      by_contra hsame
      push Not at hsame
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g₀, hg₀⟩ := hne
      have hsub : S ⊆ (Finset.univ : Finset H) ×ˢ {g₀.2} := fun g hg =>
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr (hsame g hg g₀ hg₀)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ, Finset.card_singleton, mul_one, hS.2] at hle
      omega
    obtain ⟨g₁, hg₁, g₂, hg₂, hne⟩ := htwo
    have hne' : Multiplicative.toAdd g₁.2 ≠ Multiplicative.toAdd g₂.2 :=
      fun h => hne (Multiplicative.toAdd.injective h)
    calc (⨅ g ∈ S, coordLine K t (Multiplicative.toAdd g.2))
        ≤ coordLine K t (Multiplicative.toAdd g₁.2) ⊓ coordLine K t (Multiplicative.toAdd g₂.2) :=
          le_inf (iInf₂_le g₁ hg₁) (iInf₂_le g₂ hg₂)
      _ = ⊥ := coordLine_inf_eq_bot t hne'
  -- Assemble the proof!
  have hdimH1 : Module.finrank K (vandHyp K t 1) = t - 1 := finrank_vandHyp t (by omega) 1
  have hdimL0 : Module.finrank K (coordLine K t 0) = 1 := finrank_coordLine t 0
  have hdimX : Module.finrank K (Fin t → K) = t := Module.finrank_fin_fun K
  have hdimY : Module.finrank K (ZMod t → K) = t := by
    rw [Module.finrank_fintype_fun_eq_card, ZMod.card]
  refine ⟨G, inferInstance, inferInstance, V, inferInstance, inferInstance, inferInstance, ρ, A,
    ?_, ?_, ?_⟩
  · -- `d(A, gA) ≤ 2`
    intro g
    rw [hmap g, finrank_quot_prod]
    have h1 := finrank_vandHyp_quot_le_one t (g.1 : Kˣ) (vandHyp K t 1)
    have h2 : Module.finrank K
        (coordLine K t 0 ⧸ (coordLine K t (Multiplicative.toAdd g.2)).submoduleOf (coordLine K t 0)) ≤ 1 := by
      rw [finrank_quot_eq_sub_inf, hdimL0]
      omega
    omega
  · -- Defect bounds for all `1 ≤ m ≤ |G · A|`
    intro m hm1 _
    dsimp only
    rw [hAm_prod m]
    by_cases h1 : m ≤ t * (t - 1)
    · have h2 : m ≤ Fintype.card H := le_of_lt (lt_of_le_of_lt h1 hH)
      rw [hXm_top m h1, hYm_top m h2, finrank_quot_prod, finrank_quot_prod,
        finrank_quot_top, finrank_quot_top, finrank_top_quot, finrank_top_quot,
        hdimX, hdimY, hdimH1, hdimL0]
      omega
    · push Not at h1
      rw [hXm_bot m h1]
      by_cases h2 : m ≤ Fintype.card H
      · rw [hYm_top m h2, finrank_quot_prod, finrank_quot_prod,
          finrank_quot_bot, finrank_quot_top, finrank_bot_quot, finrank_top_quot,
          hdimY, hdimH1, hdimL0]
        omega
      · push Not at h2
        rw [hYm_bot m h2, finrank_quot_prod, finrank_quot_prod,
          finrank_quot_bot, finrank_quot_bot, finrank_bot_quot, finrank_bot_quot,
          hdimH1, hdimL0]
        omega
  · -- `G`-invariant subspace `X = ⊤ × ⊥` with `d(A, X) = d(X, A) = 1`
    refine ⟨(⊤ : Submodule K (Fin t → K)).prod (⊥ : Submodule K (ZMod t → K)), ?_, ?_, ?_⟩
    · intro g
      rw [rho61_map_prod, Submodule.map_bot, Submodule.map_top,
        LinearMap.range_eq_top.mpr (diagAct t (g.1 : Kˣ)).surjective]
    · rw [finrank_quot_prod, finrank_quot_top, finrank_quot_bot, hdimL0]
    · rw [finrank_quot_prod, finrank_top_quot, finrank_bot_quot, hdimX, hdimH1]
      omega

/-- **Proposition 6.1** over `ℂ`: for every `t ≥ 3`, there exist a finite abelian group `G`,
a finite-dimensional complex representation `V`, and a subspace `A ≤ V` with `d(A, gA) ≤ 2`
for all `g ∈ G`, such that every order-statistic subspace `A_m` (`1 ≤ m ≤ |G · A|`) satisfies
`max(d(A, A_m), d(A_m, A)) ≥ t - 1` and `δ(A, A_m) ≥ t`, while there is a `G`-invariant
subspace `X ≤ V` with `d(A, X) = d(X, A) = 1` (hence `δ(A, X) = 2`). -/
theorem prop_6_1_complex (t : ℕ) (ht : 3 ≤ t) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : G →* (V ≃ₗ[ℂ] V)) (A : Submodule ℂ V),
      (∀ g : G, Module.finrank ℂ (A ⧸ (A.map (ρ g : V →ₗ[ℂ] V)).submoduleOf A) ≤ 2) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ (orbitFinset ρ A).card →
        let Am := orderStatSubspace (orbitFinset ρ A) m
        t - 1 ≤ max (Module.finrank ℂ (A ⧸ Am.submoduleOf A))
                    (Module.finrank ℂ (Am ⧸ A.submoduleOf Am)) ∧
        t ≤ Module.finrank ℂ (A ⧸ Am.submoduleOf A) +
            Module.finrank ℂ (Am ⧸ A.submoduleOf Am)) ∧
      ∃ X : Submodule ℂ V,
        (∀ g : G, X.map (ρ g : V →ₗ[ℂ] V) = X) ∧
        Module.finrank ℂ (A ⧸ X.submoduleOf A) = 1 ∧
        Module.finrank ℂ (X ⧸ A.submoduleOf X) = 1 := by
  let N := t * (t - 1) + 1
  have : NeZero N := ⟨by omega⟩
  let : Fintype (rootsOfUnity N ℂ) := Fintype.ofFinite _
  have hcard : Fintype.card (rootsOfUnity N ℂ) = N := by
    rw [← Nat.card_eq_fintype_card]
    exact Complex.card_rootsOfUnity N
  exact prop_6_1 (K := ℂ) t ht (rootsOfUnity N ℂ) (by omega)

end Prop61

end KPLower.PolishchukProps
