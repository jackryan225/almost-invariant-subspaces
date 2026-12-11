import KPLower.Corollaries

/-!
# Remark B1 in characteristic 2, and over every division ring

`KPB1.kp_one_sided_lower_bound` (`KPLower/LowerBound.lean`) needs `(2 : K) ≠ 0`: it uses the sign changes
`(P → ℤˣ) ⋊ PGL₃(𝔽_q)` acting on `K^P`, and in characteristic 2 every sign is `1`.

Here the scalar coordinates are replaced by two-dimensional stalks `K²`, and the signs by
`GL₂(𝔽₂) ≅ Perm (Fin 3)`, acting on `K²` through the three nonzero vectors `(1,0), (0,1), (1,1)` of `𝔽₂²`
(a permutation `σ` sends `(x, y)` to `x • φ (σ 0) + y • φ (σ 1)`; this is a group action exactly when `2 = 0`).
With `P = PG(2, 𝔽_q)`, `V = P → K²`, `G = (P → Perm (Fin 3)) ⋊ PGL₃(𝔽_q)` and `A` the functions vanishing on a
line, the subspace `A` is `2q`-almost-invariant, the only invariant subspaces are `0` and `V`, and
`d(A, V) = 2(q + 1) > 2q`, so the distance to the nearest admissible invariant subspace is `dim A = 2q²`.

Combined with the characteristic `≠ 2` result this gives a characteristic-free statement:
`KPB1.kp_one_sided_not_linear_any` holds over every division ring.
-/

open KPB1.Astra

universe u

namespace KPB1.Char2

/-! ## The stalk: `Perm (Fin 3) ≅ GL₂(𝔽₂)` acting on `K²` -/

section Stalk

variable (K : Type u) [DivisionRing K]

/-- The three nonzero vectors of `𝔽₂²`, viewed in `K²`. -/
def φ : Fin 3 → Fin 2 → K := ![![1, 0], ![0, 1], ![1, 1]]

/-- The linear map of `K²` attached to a permutation of the three nonzero vectors of `𝔽₂²`. -/
def stalkMap (σ : Equiv.Perm (Fin 3)) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun v := v 0 • φ K (σ 0) + v 1 • φ K (σ 1)
  map_add' v w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

variable {K}

theorem stalkMap_apply (σ : Equiv.Perm (Fin 3)) (v : Fin 2 → K) :
    stalkMap K σ v = v 0 • φ K (σ 0) + v 1 • φ K (σ 1) := rfl

theorem stalkMap_one : stalkMap K 1 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [stalkMap_apply, φ]

theorem stalkMap_one_apply (v : Fin 2 → K) : stalkMap K 1 v = v := by
  rw [stalkMap_one, LinearMap.id_apply]

theorem stalkMap_zero (σ : Equiv.Perm (Fin 3)) : stalkMap K σ 0 = 0 := map_zero _

section CharTwo

variable (hK : (2 : K) = 0)
include hK

theorem add_self_eq_zero_two (v : Fin 2 → K) : v + v = 0 := by
  funext i
  rw [Pi.add_apply, ← two_mul, hK, zero_mul, Pi.zero_apply]

theorem sum_φ : φ K 0 + φ K 1 + φ K 2 = 0 := by
  funext i
  fin_cases i
  · simp [φ, one_add_one_eq_two, hK]
  · simp [φ, one_add_one_eq_two, hK]

theorem stalkMap_φ (σ : Equiv.Perm (Fin 3)) (j : Fin 3) : stalkMap K σ (φ K j) = φ K (σ j) := by
  have hsum : φ K (σ 0) + φ K (σ 1) + φ K (σ 2) = 0 := by
    have h := Equiv.sum_comp σ (φ K)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    rw [h]
    exact sum_φ hK
  fin_cases j
  · simp [stalkMap_apply, φ]
  · simp [stalkMap_apply, φ]
  · change stalkMap K σ (φ K 2) = φ K (σ 2)
    have h2 : stalkMap K σ (φ K 2) = φ K (σ 0) + φ K (σ 1) := by
      simp [stalkMap_apply, φ]
    rw [h2]
    calc φ K (σ 0) + φ K (σ 1)
        = φ K (σ 0) + φ K (σ 1) + (φ K (σ 2) + φ K (σ 2)) := by
          rw [add_self_eq_zero_two hK, add_zero]
      _ = (φ K (σ 0) + φ K (σ 1) + φ K (σ 2)) + φ K (σ 2) := by abel
      _ = φ K (σ 2) := by rw [hsum, zero_add]

theorem stalkMap_mul (σ τ : Equiv.Perm (Fin 3)) :
    stalkMap K (σ * τ) = (stalkMap K σ).comp (stalkMap K τ) := by
  apply LinearMap.ext
  intro v
  change v 0 • φ K ((σ * τ) 0) + v 1 • φ K ((σ * τ) 1) =
    stalkMap K σ (v 0 • φ K (τ 0) + v 1 • φ K (τ 1))
  rw [map_add, map_smul, map_smul, stalkMap_φ hK, stalkMap_φ hK, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply]

/-- The representation `Perm (Fin 3) ≅ GL₂(𝔽₂) → GL₂(K)`, valid when `2 = 0` in `K`. -/
def stalkRep : Equiv.Perm (Fin 3) →* ((Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) where
  toFun σ := LinearEquiv.ofLinearMap (stalkMap K σ) (stalkMap K σ⁻¹)
    (by rw [← stalkMap_mul hK, mul_inv_cancel, stalkMap_one])
    (by rw [← stalkMap_mul hK, inv_mul_cancel, stalkMap_one])
  map_one' := by
    apply LinearEquiv.ext
    intro v
    exact stalkMap_one_apply v
  map_mul' σ τ := by
    apply LinearEquiv.ext
    intro v
    change stalkMap K (σ * τ) v = stalkMap K σ (stalkMap K τ v)
    rw [stalkMap_mul hK, LinearMap.comp_apply]

theorem stalkRep_apply (σ : Equiv.Perm (Fin 3)) (v : Fin 2 → K) :
    stalkRep hK σ v = stalkMap K σ v := rfl

end CharTwo

/-- `v - t v = (-v₁, 0)` for the transposition `t = (1 2)`. -/
theorem stalk_isolate_left (v : Fin 2 → K) (hv : v 1 ≠ 0) :
    (-(v 1))⁻¹ • (v - stalkMap K (Equiv.swap 1 2) v) = Pi.single 0 1 := by
  funext i
  fin_cases i
  · simp [stalkMap_apply, φ, Equiv.swap_apply_of_ne_of_ne, Matrix.vecHead, Matrix.vecTail,
      inv_mul_cancel₀ hv]
  · simp [stalkMap_apply, φ, Equiv.swap_apply_of_ne_of_ne, Matrix.vecHead, Matrix.vecTail]

/-- `v - t v = (0, -v₀)` for the transposition `t = (0 2)`. -/
theorem stalk_isolate_right (v : Fin 2 → K) (hv : v 0 ≠ 0) :
    (-(v 0))⁻¹ • (v - stalkMap K (Equiv.swap 0 2) v) = Pi.single 1 1 := by
  funext i
  fin_cases i
  · simp [stalkMap_apply, φ, Equiv.swap_apply_of_ne_of_ne, Matrix.vecHead, Matrix.vecTail]
  · simp [stalkMap_apply, φ, Equiv.swap_apply_of_ne_of_ne, Matrix.vecHead, Matrix.vecTail,
      inv_mul_cancel₀ hv]

/-- A subspace of `K²` that is stable under `Perm (Fin 3)` and contains every `v - σ v` for some `v ≠ 0`
is everything. -/
theorem stalk_full (U : Submodule K (Fin 2 → K))
    (hU : ∀ (σ : Equiv.Perm (Fin 3)) (w : Fin 2 → K), w ∈ U → stalkMap K σ w ∈ U)
    (v : Fin 2 → K) (hv : v ≠ 0) (hdiff : ∀ σ : Equiv.Perm (Fin 3), v - stalkMap K σ v ∈ U) :
    U = ⊤ := by
  have hdiff' (w : Fin 2 → K) (hw : w ∈ U) (σ : Equiv.Perm (Fin 3)) : w - stalkMap K σ w ∈ U :=
    U.sub_mem hw (hU σ w hw)
  have h0 : (Pi.single 0 1 : Fin 2 → K) 0 ≠ 0 := by simp
  have h1 : (Pi.single 1 1 : Fin 2 → K) 1 ≠ 0 := by simp
  have hboth : (Pi.single 0 1 : Fin 2 → K) ∈ U ∧ (Pi.single 1 1 : Fin 2 → K) ∈ U := by
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro hv0
        apply hv
        funext i
        fin_cases i
        · exact hv0
        · exact hv1
      have e1 : (Pi.single 1 1 : Fin 2 → K) ∈ U := by
        rw [← stalk_isolate_right v hv0]
        exact U.smul_mem _ (hdiff _)
      refine ⟨?_, e1⟩
      rw [← stalk_isolate_left _ h1]
      exact U.smul_mem _ (hdiff' _ e1 _)
    · have e0 : (Pi.single 0 1 : Fin 2 → K) ∈ U := by
        rw [← stalk_isolate_left v hv1]
        exact U.smul_mem _ (hdiff _)
      refine ⟨e0, ?_⟩
      rw [← stalk_isolate_right _ h0]
      exact U.smul_mem _ (hdiff' _ e0 _)
  apply top_unique
  intro x _
  rw [pi_eq_sum_univ' x, Fin.sum_univ_two]
  exact U.add_mem (U.smul_mem _ hboth.1) (U.smul_mem _ hboth.2)

end Stalk

/-! ## The wreath product `(P → Perm (Fin 3)) ⋊ H` acting on `P → K²` -/

variable {P H : Type} [Group H] (τ : H →* Equiv.Perm P)

/-- A permutation acts on stalk labels by precomposition with its inverse. -/
def stalkAction : H →* MulAut (P → Equiv.Perm (Fin 3)) where
  toFun h := MulEquiv.arrowCongr (τ h) (MulEquiv.refl (Equiv.Perm (Fin 3)))
  map_one' := by
    apply MulEquiv.ext
    intro s
    funext p
    change s ((τ 1).symm p) = s p
    simp only [map_one, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]
  map_mul' a b := by
    apply MulEquiv.ext
    intro s
    funext p
    change s ((τ (a * b)).symm p) = s ((τ b).symm ((τ a).symm p))
    simp only [map_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

abbrev WreathGroup := (P → Equiv.Perm (Fin 3)) ⋊[stalkAction τ] H

theorem wreathGroup_finite [Finite P] [Finite H] : Finite (WreathGroup τ) :=
  Finite.of_equiv ((P → Equiv.Perm (Fin 3)) × H) SemidirectProduct.equivProd.symm

variable {K : Type u} [DivisionRing K] (hK : (2 : K) = 0)

/-- The representation of the wreath product on `P → K²`. -/
def wreathRep : WreathGroup τ →* ((P → Fin 2 → K) ≃ₗ[K] (P → Fin 2 → K)) where
  toFun g := (LinearEquiv.piCongrLeft' K (fun _ : P => Fin 2 → K) (τ g.right)).trans
    (LinearEquiv.piCongrRight (fun p : P => stalkRep hK (g.left p)))
  map_one' := by
    apply LinearEquiv.ext
    intro f
    funext p
    change stalkRep hK 1 (f ((τ 1).symm p)) = f p
    rw [stalkRep_apply, stalkMap_one_apply, map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    funext p
    change stalkRep hK (g.left p * h.left ((τ g.right).symm p)) (f ((τ (g.right * h.right)).symm p)) =
      stalkRep hK (g.left p) (stalkRep hK (h.left ((τ g.right).symm p))
        (f ((τ h.right).symm ((τ g.right).symm p))))
    rw [map_mul (stalkRep hK), LinearEquiv.mul_apply]
    simp only [map_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

theorem wreathRep_apply (g : WreathGroup τ) (f : P → Fin 2 → K) (p : P) :
    wreathRep τ hK g f p = stalkRep hK (g.left p) (f ((τ g.right).symm p)) := rfl

theorem wreathRep_inl (s : P → Equiv.Perm (Fin 3)) (f : P → Fin 2 → K) (p : P) :
    wreathRep τ hK (SemidirectProduct.inl s) f p = stalkMap K (s p) (f p) := by
  change stalkMap K (s p) (f ((τ 1).symm p)) = stalkMap K (s p) (f p)
  simp only [map_one, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]

theorem wreathRep_inr (h : H) (f : P → Fin 2 → K) (p : P) :
    wreathRep τ hK (SemidirectProduct.inr h) f p = f ((τ h).symm p) := by
  change stalkMap K 1 (f ((τ h).symm p)) = _
  exact stalkMap_one_apply _

/-! ## Functions vanishing on a set of points -/

variable (K) in
/-- Functions `P → K²` vanishing on a specified finite set of points. -/
def zeroOn2 (X : Finset P) : Submodule K (P → Fin 2 → K) where
  carrier := {f | ∀ p ∈ X, f p = 0}
  zero_mem' := by intro p hp; rfl
  add_mem' := by
    intro f g hf hg p hp
    change f p + g p = 0
    rw [hf p hp, hg p hp, add_zero]
  smul_mem' := by
    intro a f hf p hp
    change a • f p = 0
    rw [hf p hp, smul_zero]

omit [Group H] in
variable (K) in
theorem zeroOn2_empty : zeroOn2 K (∅ : Finset P) = ⊤ := by
  apply top_unique
  intro f hf p hp
  exact (Finset.notMem_empty p hp).elim

variable (K) in
omit [Group H] in
theorem zeroOn2_univ [Fintype P] : zeroOn2 K (Finset.univ : Finset P) = ⊥ := by
  apply bot_unique
  intro f hf
  change f = 0
  funext p
  exact hf p (Finset.mem_univ p)

section Coord

variable (K) [DecidableEq P] (X Y : Finset P)

def coordRestrict2 : zeroOn2 K X →ₗ[K] (↥(Y \ X) → Fin 2 → K) where
  toFun f i := f.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Group H] in
theorem coordRestrict2_ker :
    (coordRestrict2 K X Y).ker = (zeroOn2 K Y).submoduleOf (zeroOn2 K X) := by
  apply Submodule.ext
  intro f
  change (fun i : ↥(Y \ X) => f.val i.val) = 0 ↔ ∀ p ∈ Y, f.val p = 0
  constructor
  · intro hf p hp
    by_cases hx : p ∈ X
    · exact f.property p hx
    · exact congrFun hf ⟨p, Finset.mem_sdiff.mpr ⟨hp, hx⟩⟩
  · intro hf
    funext i
    exact hf i.val (Finset.mem_sdiff.mp i.property).1

omit [Group H] in
theorem coordRestrict2_surjective : Function.Surjective (coordRestrict2 K X Y) := by
  intro g
  let f (p : P) : Fin 2 → K := if h : p ∈ Y \ X then g ⟨p, h⟩ else 0
  have hf : f ∈ zeroOn2 K X := by
    intro p hp
    have h : p ∉ Y \ X := fun h' => (Finset.mem_sdiff.mp h').2 hp
    exact dite_eq_right h
  refine ⟨⟨f, hf⟩, ?_⟩
  funext i
  change f i.val = g i
  simp only [f, dite_eq_left i.property]

omit [Group H] in
theorem rank_zeroOn2_quot [Fintype P] :
    Module.rank K (zeroOn2 K X ⧸ (zeroOn2 K Y).submoduleOf (zeroOn2 K X)) =
      ((2 * (Y \ X).card : ℕ) : Cardinal) := by
  have h := ((coordRestrict2 K X Y).quotKerEquivOfSurjective
    (coordRestrict2_surjective K X Y)).finrank_eq
  rw [coordRestrict2_ker] at h
  rw [← Module.finrank_eq_rank, h, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, Module.finrank_fin_fun, smul_eq_mul, mul_comm]

end Coord

theorem wreathRep_map_zeroOn2 (g : WreathGroup τ) (X : Finset P) :
    (zeroOn2 K X).map (wreathRep τ hK g : (P → Fin 2 → K) →ₗ[K] (P → Fin 2 → K)) =
      zeroOn2 K (X.map (τ g.right).toEmbedding) := by
  apply Submodule.ext
  intro v
  obtain ⟨f, rfl⟩ := (wreathRep τ hK g).surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  change (∀ p ∈ X, f p = 0) ↔ ∀ p ∈ X.map (τ g.right).toEmbedding, wreathRep τ hK g f p = 0
  constructor
  · intro hf p hp
    rw [wreathRep_apply, hf _ (Finset.mem_map_equiv.mp hp), map_zero]
  · intro hf p hp
    have h := hf ((τ g.right) p) (Finset.mem_map_of_mem _ hp)
    rw [wreathRep_apply, Equiv.symm_apply_apply] at h
    exact (LinearEquiv.map_eq_zero_iff _).mp h

/-! ## Irreducibility -/

theorem wreath_invariant_eq_bot_or_top [Fintype P]
    (htrans : ∀ i j : P, ∃ h : H, τ h i = j) (W : Submodule K (P → Fin 2 → K))
    (hInv : ∀ g : WreathGroup τ,
      W.map (wreathRep τ hK g : (P → Fin 2 → K) →ₗ[K] (P → Fin 2 → K)) = W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf0
  have hstable (g : WreathGroup τ) (v : P → Fin 2 → K) (hv : v ∈ W) : wreathRep τ hK g v ∈ W := by
    rw [← hInv g]
    exact Submodule.mem_map_of_mem hv
  have hall (j : P) (m : Fin 2 → K) : Pi.single j m ∈ W := by
    obtain ⟨h, hh⟩ := htrans i j
    let f' := wreathRep τ hK (SemidirectProduct.inr h) f
    have hf' : f' ∈ W := hstable _ f hf
    have hf'j : f' j ≠ 0 := by
      change wreathRep τ hK (SemidirectProduct.inr h) f j ≠ 0
      rw [wreathRep_inr, ← hh, Equiv.symm_apply_apply]
      exact hi
    let U : Submodule K (Fin 2 → K) := W.comap (LinearMap.single K (fun _ : P => Fin 2 → K) j)
    have hU : ∀ (σ : Equiv.Perm (Fin 3)) (w : Fin 2 → K), w ∈ U → stalkMap K σ w ∈ U := by
      intro σ w hw
      change Pi.single j (stalkMap K σ w) ∈ W
      have hw' : Pi.single j w ∈ W := hw
      convert hstable (SemidirectProduct.inl fun _ => σ) _ hw' using 1
      funext p
      rw [wreathRep_inl]
      by_cases hp : p = j
      · subst hp
        simp only [Pi.single_eq_same]
      · simp only [Pi.single_eq_of_ne hp, map_zero]
    have hdiff : ∀ σ : Equiv.Perm (Fin 3), f' j - stalkMap K σ (f' j) ∈ U := by
      intro σ
      change Pi.single j (f' j - stalkMap K σ (f' j)) ∈ W
      convert W.sub_mem hf' (hstable (SemidirectProduct.inl (Pi.mulSingle j σ)) f' hf') using 1
      funext p
      rw [Pi.sub_apply, wreathRep_inl]
      by_cases hp : p = j
      · subst hp
        simp only [Pi.single_eq_same, Pi.mulSingle_eq_same]
      · simp only [Pi.single_eq_of_ne hp, Pi.mulSingle_eq_of_ne hp, stalkMap_one_apply, sub_self]
    have hUtop := stalk_full U hU (f' j) hf'j hdiff
    have hm : m ∈ U := hUtop ▸ Submodule.mem_top
    exact hm
  apply top_unique
  intro x _
  rw [← Finset.univ_sum_single x]
  exact W.sum_mem fun j _ => hall j (x j)

end KPB1.Char2

namespace KPB1

open KPB1.Char2

/-- **Remark B1 in characteristic 2.** Over every division ring with `2 = 0` (for instance `𝔽₂`), for every prime
power `q` there is a `2q`-almost-invariant subspace (one-sided) of a finite-dimensional representation of a finite
group such that every invariant `W` with `dim (W / (A ∩ W)) ≤ 2q` has `dim (A / (A ∩ W)) = 2q²`. -/
theorem kp_one_sided_lower_bound_char2 (K : Type u) [DivisionRing K] (hK : (2 : K) = 0) (q : ℕ)
    (hq : IsPrimePow q) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V),
      (∀ g : G, Module.rank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ (2 * q : ℕ)) ∧
      ∀ W : Submodule K V, (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) →
        Module.rank K (W ⧸ A.submoduleOf W) ≤ (2 * q : ℕ) →
        Module.rank K (A ⧸ W.submoduleOf A) = (2 * q ^ 2 : ℕ) := by
  classical
  obtain ⟨F, instF, finF, hF⟩ := exists_plane_field q hq
  let : Field F := instF
  let : Finite F := finF
  let : Fintype (PlanePoint F) := Fintype.ofFinite _
  let : Finite (PlaneGroup F) := planeGroup_finite F
  let τ := planePerm F
  let X := planeLine F
  have hX : X.card = q + 1 := by
    change (planeLine F).card = q + 1
    rw [planeLine_card, hF]
  have hcard : Fintype.card (PlanePoint F) = q ^ 2 + q + 1 := by
    rw [Fintype.card_eq_nat_card, planePoint_card, hF]
  have hcompl : ((Finset.univ : Finset (PlanePoint F)) \ X).card = q ^ 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hcard, hX]
    omega
  refine ⟨PlanePoint F → Fin 2 → K, inferInstance, inferInstance, inferInstance,
    WreathGroup τ, inferInstance, wreathGroup_finite τ, wreathRep τ hK, zeroOn2 K X, ?_, ?_⟩
  · intro g
    rw [wreathRep_map_zeroOn2, rank_zeroOn2_quot, Nat.cast_le]
    have hg := planeLine_sdiff F g.right
    rw [hF] at hg
    exact Nat.mul_le_mul_left 2 hg
  · intro W hInv hsmall
    rcases wreath_invariant_eq_bot_or_top τ hK (planePerm_transitive F) W hInv with hW | hW
    · subst W
      rw [← zeroOn2_univ (P := PlanePoint F) K, rank_zeroOn2_quot, hcompl]
    · subst W
      rw [← zeroOn2_empty (P := PlanePoint F) K, rank_zeroOn2_quot,
        Finset.sdiff_empty, Nat.cast_le] at hsmall
      omega

/-- In characteristic 2, every valid second bound `f` in the one-sided form S3 satisfies `2 q² ≤ f (2 q)` for
every prime power `q`, i.e. `f r ≥ r² / 2` for `r = 2q`. -/
theorem kp_one_sided_bound_ge_sq_char2 (K : Type u) [DivisionRing K] (hK : (2 : K) = 0) (f : ℕ → ℕ)
    (hf : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (G : Type) [Group G] [Finite G]
      (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V) (r : ℕ),
      (∀ g : G, Module.rank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ r) →
      ∃ W : Submodule K V, (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) ∧
        Module.rank K (W ⧸ A.submoduleOf W) ≤ r ∧ Module.rank K (A ⧸ W.submoduleOf A) ≤ (f r : ℕ))
    (q : ℕ) (hq : IsPrimePow q) : 2 * q ^ 2 ≤ f (2 * q) := by
  obtain ⟨V, _, _, _, G, _, _, ρ, A, hr, hW⟩ := kp_one_sided_lower_bound_char2 K hK q hq
  obtain ⟨W, hWinv, h1, h2⟩ := hf V G ρ A (2 * q) hr
  rw [hW W hWinv h1] at h2
  exact_mod_cast h2

/-- **Characteristic-free quadratic lower bound.** Over every division ring `K` and for every prime power `q` there
are `q ≤ r ≤ 2q` and `d ≥ r² / 2` with an `r`-almost-invariant subspace (one-sided) of a finite-dimensional
representation of a finite group, every invariant `W` with `dim (W / (A ∩ W)) ≤ r` having
`dim (A / (A ∩ W)) = d`. (`r = q`, `d = q²` if `2 ≠ 0` in `K`; `r = 2q`, `d = 2q²` if `2 = 0`.) -/
theorem kp_one_sided_lower_bound_any (K : Type u) [DivisionRing K] (q : ℕ) (hq : IsPrimePow q) :
    ∃ r d : ℕ, q ≤ r ∧ r ≤ 2 * q ∧ r ^ 2 ≤ 2 * d ∧
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (G : Type) (_ : Group G) (_ : Finite G) (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V),
      (∀ g : G, Module.rank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ r) ∧
      ∀ W : Submodule K V, (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) →
        Module.rank K (W ⧸ A.submoduleOf W) ≤ r →
        Module.rank K (A ⧸ W.submoduleOf A) = d := by
  by_cases hK : (2 : K) = 0
  · exact ⟨2 * q, 2 * q ^ 2, by omega, le_rfl, by ring_nf; omega,
      kp_one_sided_lower_bound_char2 K hK q hq⟩
  · exact ⟨q, q ^ 2, le_rfl, by omega, by nlinarith, kp_one_sided_lower_bound K hK q hq⟩

/-- Over every division ring, every valid second bound `f` in the one-sided form S3 satisfies, for every prime power
`q`, `r² ≤ 2 f r` for some `r` with `q ≤ r ≤ 2q`. -/
theorem kp_one_sided_bound_quadratic_any (K : Type u) [DivisionRing K] (f : ℕ → ℕ)
    (hf : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (G : Type) [Group G] [Finite G]
      (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V) (r : ℕ),
      (∀ g : G, Module.rank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ r) →
      ∃ W : Submodule K V, (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) ∧
        Module.rank K (W ⧸ A.submoduleOf W) ≤ r ∧ Module.rank K (A ⧸ W.submoduleOf A) ≤ (f r : ℕ))
    (q : ℕ) (hq : IsPrimePow q) : ∃ r : ℕ, q ≤ r ∧ r ≤ 2 * q ∧ r ^ 2 ≤ 2 * f r := by
  obtain ⟨r, d, hqr, hr2, hd, V, _, _, _, G, _, _, ρ, A, hr, hW⟩ := kp_one_sided_lower_bound_any K q hq
  obtain ⟨W, hWinv, h1, h2⟩ := hf V G ρ A r hr
  rw [hW W hWinv h1] at h2
  have h2' : d ≤ f r := by exact_mod_cast h2
  exact ⟨r, hqr, hr2, by omega⟩

/-- **No linear bound `a r + b` in the one-sided form S3, over every division ring** (any characteristic, including
`𝔽₂`), already for finite-dimensional spaces and finite groups. -/
theorem kp_one_sided_not_linear_any (K : Type u) [DivisionRing K] :
    ¬ ∃ a b : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (G : Type) [Group G] [Finite G]
      (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V) (r : ℕ),
      (∀ g : G, Module.rank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ r) →
      ∃ W : Submodule K V, (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) ∧
        Module.rank K (W ⧸ A.submoduleOf W) ≤ r ∧ Module.rank K (A ⧸ W.submoduleOf A) ≤ (a * r + b : ℕ) := by
  rintro ⟨a, b, h⟩
  have hq : IsPrimePow (2 ^ (a + b + 1)) := ⟨2, a + b + 1, Nat.prime_two.prime, Nat.succ_pos _, rfl⟩
  obtain ⟨r, hqr, _, key⟩ := kp_one_sided_bound_quadratic_any K (fun r => a * r + b) h _ hq
  have hlt : a + b < 2 ^ (a + b) := Nat.lt_two_pow_self
  have hpow : 2 ^ (a + b + 1) = 2 * 2 ^ (a + b) := by ring
  have hbig : 2 * (a + b) + 2 ≤ r := by omega
  nlinarith

/-- In particular over `𝔽₂`. -/
theorem kp_one_sided_not_linear_zmod_two :
    ¬ ∃ a b : ℕ, ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] (G : Type)
      [Group G] [Finite G] (ρ : G →* (V ≃ₗ[ZMod 2] V)) (A : Submodule (ZMod 2) V) (r : ℕ),
      (∀ g : G, Module.rank (ZMod 2) (A ⧸ (A.map (ρ g : V →ₗ[ZMod 2] V)).submoduleOf A) ≤ r) →
      ∃ W : Submodule (ZMod 2) V, (∀ g : G, W.map (ρ g : V →ₗ[ZMod 2] V) = W) ∧
        Module.rank (ZMod 2) (W ⧸ A.submoduleOf W) ≤ r ∧
        Module.rank (ZMod 2) (A ⧸ W.submoduleOf A) ≤ (a * r + b : ℕ) :=
  kp_one_sided_not_linear_any (ZMod 2)

end KPB1
