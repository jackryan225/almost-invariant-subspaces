import KPFull.Families
import KPFull.PartB
import KPFull.FinalS2

/-!
# Upper bounds for the total distance to an invariant finite sum of finite intersections (SI subspaces)

Source: the joint paper `almost_invariant_combined.tex` (`polishchuk-joint`), Section 5 and Section 6.
In the compiled paper these are **Corollary 5.5** (`cor:si-total-upper`, "Total distance with the Theorem A form")
and **Theorem 6.3** (`thm:si-single-orbit-upper`, "Matching upper bound for finite orbits").

* **Corollary 5.5** (`si_total_upper_lattice`, `si_total_upper_canonical`, `si_total_upper`). For a nonempty family
  with `d(a_x, a_y) ≤ r`, there is an `H`-fixed finite join of finite meets `D` with
  `d(D, a_x) ≤ 2r - 1`, `d(a_x, D) ≤ r (1 + ⌊log₂ 2r⌋)`, hence `δ(D, a_x) ≤ 2r - 1 + r (1 + ⌊log₂ 2r⌋)`.
  Proof as in the paper: part A of Theorem A at a level `t` just above `1/2` (`exists_fixed_half`, `export_half`)
  gives `w` with `d(w, a) ≤ 2r - 1`, `d(a, w) ≤ 2r` and the contraction inequality, which halves `ν = d(u, w)` at each
  intersection step (`descentHalf_of_first_order`); `1 + ⌊log₂ 2r⌋` steps suffice (`halvings`, `descent_half`), and
  `D` is the sum of all finite intersections of members inside `w` (`partB_half`, reusing `KPFull.PartB`).
  `Nat.log 2 n = ⌊log₂ n⌋` (`natLog_two_eq_floor_logb`). The case `r = 0` is included (all bounds are `0`).
* **Theorem 6.3** (`si_single_orbit_upper_lattice`, `si_single_orbit_upper`, `si_single_orbit_upper_asymptotic`).
  For a finite orbit `G·A` with `d(A, gA) ≤ r` and every `θ ∈ (0, 1)`, there is a `G`-invariant SI subspace `W` of
  `G·A` with `d(W, A) ≤ r/θ` and `d(A, W) ≤ r ⌈log(1 + r/(1-θ)) / log(1/θ)⌉`; and for every `ε > 0` and all large `r`,
  `δ(A, W) ≤ (1 + ε) r log r / log log r`. Proof as in the paper: the largest maximizer `M` of
  `S ↦ ∑_{C ∈ G·A} rk(S ∩ C) - θ |G·A| rk S` on `[⋂ C, ∑ C]` (`exists_largest_max`, abstract lattice with a modular
  rank) is invariant, `θ d(M, A) ≤ r`, `(1 - θ) d(A, M) ≤ r`, and intersecting with a suitable member multiplies
  `ν = d(J, M)` by less than `θ` (`exists_fixed_descent`, `exists_maximizer`); `geometric_descent` and
  `lt_pow_steps` count the steps. `W` is the sum of all finite intersections of members inside `M`; it is invariant
  under the whole group (this is the `G`-invariant form of the paper's `∑_C g_C J`). The asymptotic form takes
  `θ = (log r)^{-1/(1+ε/2)}` (`si_bound_asymptotic`).

The hypothesis `r ≥ 2` of the printed Theorem 6.3 is not needed for the explicit bound.
-/

open Submodule

namespace KPFull.SIUpperBounds

set_option linter.unusedSectionVars false

/-! ## The largest maximizer (abstract lattice) -/

section Lat

variable {L G : Type*} [Lattice L] [Group G]
  (act : G → L ≃o L) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
  (rk : L → ℤ) (hstrict : StrictMono rk)
  (hmod : ∀ x y, rk (x ⊔ y) + rk (x ⊓ y) = rk x + rk y)
  (hinv : ∀ g x, rk (act g x) = rk x)
  (O : Finset L) (hO : ∀ g, ∀ C ∈ O, act g C ∈ O)

/-- The objective `Φ(S) = ∑_{C ∈ O} rk(S ⊓ C) - θ |O| rk S` (`|O|` times the mean of the source). -/
noncomputable def Φ (θ : ℝ) (S : L) : ℝ := ∑ C ∈ O, (rk (S ⊓ C) : ℝ) - θ * O.card * rk S

include hstrict hmod in
/-- `rk X - rk (X ⊓ C)` is monotone in `X`. -/
theorem rk_sub_inf_mono {X Y : L} (h : X ≤ Y) (C : L) : rk X - rk (X ⊓ C) ≤ rk Y - rk (Y ⊓ C) := by
  have e1 := hmod X C
  have e2 := hmod Y C
  have : rk (X ⊔ C) ≤ rk (Y ⊔ C) := hstrict.monotone (sup_le_sup_right h C)
  linarith

include hstrict hmod in
/-- Supermodularity of `Φ`. -/
theorem Φ_supermod (θ : ℝ) (S T : L) :
    Φ rk O θ S + Φ rk O θ T ≤ Φ rk O θ (S ⊔ T) + Φ rk O θ (S ⊓ T) := by
  have hm : Monotone rk := hstrict.monotone
  have key : ∀ C, (rk (S ⊓ C) : ℝ) + rk (T ⊓ C) ≤ rk ((S ⊔ T) ⊓ C) + rk ((S ⊓ T) ⊓ C) := by
    intro C
    have e1 := hmod (S ⊓ C) (T ⊓ C)
    have e2 : rk ((S ⊓ C) ⊔ (T ⊓ C)) ≤ rk ((S ⊔ T) ⊓ C) :=
      hm (sup_le (inf_le_inf_right C le_sup_left) (inf_le_inf_right C le_sup_right))
    have e3 : rk ((S ⊓ C) ⊓ (T ⊓ C)) ≤ rk ((S ⊓ T) ⊓ C) :=
      hm (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right))
    have : rk (S ⊓ C) + rk (T ⊓ C) ≤ rk ((S ⊔ T) ⊓ C) + rk ((S ⊓ T) ⊓ C) := by linarith
    exact_mod_cast this
  have hs := Finset.sum_le_sum (s := O) fun C _ => key C
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  have e : ((rk (S ⊔ T) : ℤ) : ℝ) + rk (S ⊓ T) = rk S + rk T := by exact_mod_cast hmod S T
  unfold Φ
  have : θ * O.card * (rk (S ⊔ T) : ℝ) + θ * O.card * rk (S ⊓ T) = θ * O.card * rk S + θ * O.card * rk T := by
    rw [← mul_add, ← mul_add, e]
  linarith

include hmul hinv hO in
/-- `Φ` is invariant under the group. -/
theorem Φ_act (θ : ℝ) (g : G) (S : L) : Φ rk O θ (act g S) = Φ rk O θ S := by
  unfold Φ
  congr 1
  · refine (Finset.sum_nbij' (fun C => act g C) (fun C => act g⁻¹ C) (fun C hC => hO g C hC)
      (fun C hC => hO g⁻¹ C hC) (fun C _ => ?_) (fun C _ => ?_) (fun C _ => ?_)).symm
    · rw [← hmul, inv_mul_cancel, KPFamLat.act_one act hmul]
    · exact KPFamLat.act_inv act hmul g C
    · rw [← OrderIso.map_inf, hinv]
  · rw [hinv]

variable {O} {u : L} (hu : u ∈ O)

/-- The lower end of the interval: the meet of the orbit. -/
noncomputable def bot : L := O.inf' ⟨u, hu⟩ id
/-- The upper end of the interval: the join of the orbit. -/
noncomputable def top : L := O.sup' ⟨u, hu⟩ id

include hmul hO in
theorem act_bot (g : G) : act g (bot hu) = bot hu := by
  have h : ∀ g : G, act g (bot hu) ≤ bot hu := by
    intro g
    refine Finset.le_inf' _ _ fun C hC => ?_
    have h1 : bot hu ≤ act g⁻¹ C := Finset.inf'_le _ (hO g⁻¹ C hC)
    have h2 := (act g).monotone h1
    rwa [KPFamLat.act_inv act hmul] at h2
  refine le_antisymm (h g) ?_
  have h2 := (act g).monotone (h g⁻¹)
  rwa [KPFamLat.act_inv act hmul] at h2

include hmul hO in
theorem act_top (g : G) : act g (top hu) = top hu := by
  have h : ∀ g : G, top hu ≤ act g (top hu) := by
    intro g
    refine Finset.sup'_le _ _ fun C hC => ?_
    have h1 : act g⁻¹ C ≤ top hu := Finset.le_sup' id (hO g⁻¹ C hC)
    have h2 := (act g).monotone h1
    rwa [KPFamLat.act_inv act hmul] at h2
  refine le_antisymm ?_ (h g)
  have h2 := (act g).monotone (h g⁻¹)
  rwa [KPFamLat.act_inv act hmul] at h2

theorem bot_le_mem {C : L} (hC : C ∈ O) : bot hu ≤ C := Finset.inf'_le _ hC
theorem le_top_mem {C : L} (hC : C ∈ O) : C ≤ top hu := Finset.le_sup' id hC

include hstrict in
/-- On the interval `[bot, top]`, `Φ` takes finitely many values, so it has a maximum. -/
theorem exists_max (θ : ℝ) :
    ∃ v : ℝ, (∃ S, bot hu ≤ S ∧ S ≤ top hu ∧ Φ rk O θ S = v) ∧
      ∀ S, bot hu ≤ S → S ≤ top hu → Φ rk O θ S ≤ v := by
  classical
  have hm : Monotone rk := hstrict.monotone
  set lo := rk (bot hu)
  set hi := rk (top hu)
  set N : ℤ := (O.card : ℤ)
  let Vals : Finset ℝ := ((Finset.Icc (N * lo) (N * hi)) ×ˢ (Finset.Icc lo hi)).image
    (fun p => (p.1 : ℝ) - θ * O.card * p.2)
  have hmem : ∀ S, bot hu ≤ S → S ≤ top hu → Φ rk O θ S ∈ Vals := by
    intro S h1 h2
    refine Finset.mem_image.mpr ⟨(∑ C ∈ O, rk (S ⊓ C), rk S), ?_, ?_⟩
    · have b1 : ∀ C ∈ O, lo ≤ rk (S ⊓ C) := fun C hC => hm (le_inf h1 (bot_le_mem hu hC))
      have b2 : ∀ C ∈ O, rk (S ⊓ C) ≤ hi := fun C hC => hm (inf_le_left.trans h2)
      have s1 := Finset.sum_le_sum b1
      have s2 := Finset.sum_le_sum b2
      simp only [Finset.sum_const, nsmul_eq_mul] at s1 s2
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨s1, s2⟩, hm h1, hm h2⟩
    · simp [Φ]
  let F := Vals.filter (fun v => ∃ S, bot hu ≤ S ∧ S ≤ top hu ∧ Φ rk O θ S = v)
  have hF : F.Nonempty := by
    have hbt : bot hu ≤ top hu := (bot_le_mem hu hu).trans (le_top_mem hu hu)
    exact ⟨_, Finset.mem_filter.mpr ⟨hmem _ le_rfl hbt, _, le_rfl, hbt, rfl⟩⟩
  refine ⟨F.max' hF, (Finset.mem_filter.mp (F.max'_mem hF)).2, fun S h1 h2 => ?_⟩
  exact F.le_max' _ (Finset.mem_filter.mpr ⟨hmem S h1 h2, S, h1, h2, rfl⟩)

include hmul hstrict hmod hinv hO in
/-- **The largest maximizer.** There is `M` in `[bot, top]`, fixed by the group, maximizing `Φ` there, and every
maximizer is below `M`. -/
theorem exists_largest_max (θ : ℝ) :
    ∃ M, bot hu ≤ M ∧ M ≤ top hu ∧ (∀ g, act g M = M) ∧
      (∀ S, bot hu ≤ S → S ≤ top hu → Φ rk O θ S ≤ Φ rk O θ M) ∧
      (∀ S, bot hu ≤ S → S ≤ top hu → Φ rk O θ M ≤ Φ rk O θ S → S ≤ M) := by
  classical
  obtain ⟨v, ⟨S0, hS01, hS02, hS0⟩, hv⟩ := exists_max rk hstrict hu θ
  let P : ℤ → Prop := fun z => ∃ S, bot hu ≤ S ∧ S ≤ top hu ∧ Φ rk O θ S = v ∧ rk S = z
  obtain ⟨z, ⟨M, hM1, hM2, hMv, hMz⟩, hz⟩ := Int.exists_greatest_of_bdd (P := P)
    ⟨rk (top hu), fun z ⟨S, _, h2, _, hS⟩ => hS ▸ hstrict.monotone h2⟩ ⟨_, S0, hS01, hS02, hS0, rfl⟩
  have hlarg : ∀ S, bot hu ≤ S → S ≤ top hu → v ≤ Φ rk O θ S → S ≤ M := by
    intro S h1 h2 hS
    have hsup := Φ_supermod rk hstrict hmod O θ M S
    have a1 := hv (M ⊔ S) (h1.trans le_sup_right) (sup_le hM2 h2)
    have a2 := hv (M ⊓ S) (le_inf hM1 h1) (inf_le_left.trans hM2)
    have hMS : Φ rk O θ (M ⊔ S) = v := by linarith
    have hz' := hz _ ⟨M ⊔ S, h1.trans le_sup_right, sup_le hM2 h2, hMS, rfl⟩
    have heq : M ⊔ S = M := by
      by_contra hne
      have hlt : M < M ⊔ S := lt_of_le_of_ne le_sup_left (Ne.symm hne)
      have := hstrict hlt
      omega
    exact heq ▸ le_sup_right
  have hfix : ∀ g, act g M ≤ M := by
    intro g
    refine hlarg _ ?_ ?_ ?_
    · rw [← act_bot act hmul hO hu g]; exact (act g).monotone hM1
    · rw [← act_top act hmul hO hu g]; exact (act g).monotone hM2
    · rw [Φ_act act hmul rk hinv O hO, hMv]
  refine ⟨M, hM1, hM2, fun g => le_antisymm (hfix g) ?_, fun S h1 h2 => hMv ▸ hv S h1 h2,
    fun S h1 h2 h => hlarg S h1 h2 (hMv ▸ h)⟩
  have h2 := (act g).monotone (hfix g⁻¹)
  rwa [KPFamLat.act_inv act hmul] at h2

include hmul hstrict hmod hinv hO hu in
/-- **The three properties of the largest maximizer** used by the finite-orbit theorem: for a level `θ` and an
orbit `O ∋ u` with `rk u - rk (u ⊓ C) ≤ r` and `rk C - rk (C ⊓ u) ≤ r` for `C ∈ O`, there is a fixed `M` with
`θ rk(M / M ⊓ u) ≤ r`, `(1 - θ) rk(u / u ⊓ M) ≤ r`, and the descent property: every `J ≤ u` not below `M` has a
`C ∈ O` with `rk(J ⊓ C / J ⊓ C ⊓ M) < θ rk(J / J ⊓ M)`. -/
theorem exists_fixed_descent (r : ℤ) (hr1 : ∀ C ∈ O, rk u - rk (u ⊓ C) ≤ r)
    (hr2 : ∀ C ∈ O, rk C - rk (C ⊓ u) ≤ r) (θ : ℝ) :
    ∃ M, (∀ g, act g M = M) ∧ θ * ((rk M : ℝ) - rk (M ⊓ u)) ≤ r ∧
      (1 - θ) * ((rk u : ℝ) - rk (u ⊓ M)) ≤ r ∧
      ∀ J, J ≤ u → rk (J ⊓ M) < rk J →
        ∃ C ∈ O, ((rk (J ⊓ C) : ℝ) - rk (J ⊓ C ⊓ M)) < θ * ((rk J : ℝ) - rk (J ⊓ M)) := by
  have hm : Monotone rk := hstrict.monotone
  obtain ⟨M, hM1, hM2, hfix, hmax, hlarg⟩ := exists_largest_max act hmul rk hstrict hmod hinv hO hu θ
  have hN : (0 : ℝ) < O.card := by exact_mod_cast Finset.card_pos.mpr ⟨u, hu⟩
  -- the increment of `Φ` from `M` to `M ⊔ J`
  have incr : ∀ J, J ≤ u →
      ∑ C ∈ O, ((rk (J ⊓ C) : ℝ) - rk (J ⊓ C ⊓ M)) - θ * O.card * ((rk J : ℝ) - rk (J ⊓ M)) ≤
        Φ rk O θ (M ⊔ J) - Φ rk O θ M := by
    intro J _
    have key : ∀ C, (rk (J ⊓ C) : ℝ) - rk (J ⊓ C ⊓ M) ≤ (rk ((M ⊔ J) ⊓ C) : ℝ) - rk (M ⊓ C) := by
      intro C
      have e1 := hmod (M ⊓ C) (J ⊓ C)
      have e2 : rk ((M ⊓ C) ⊔ (J ⊓ C)) ≤ rk ((M ⊔ J) ⊓ C) :=
        hm (sup_le (inf_le_inf_right C le_sup_left) (inf_le_inf_right C le_sup_right))
      have e3 : rk ((M ⊓ C) ⊓ (J ⊓ C)) ≤ rk (J ⊓ C ⊓ M) :=
        hm (le_inf inf_le_right (inf_le_left.trans inf_le_left))
      have : rk (J ⊓ C) - rk (J ⊓ C ⊓ M) ≤ rk ((M ⊔ J) ⊓ C) - rk (M ⊓ C) := by linarith
      exact_mod_cast this
    have hs := Finset.sum_le_sum (s := O) fun C _ => key C
    rw [Finset.sum_sub_distrib] at hs
    have e : ((rk (M ⊔ J) : ℤ) : ℝ) - rk M = rk J - rk (J ⊓ M) := by
      have := hmod M J
      rw [inf_comm] at this
      have : rk (M ⊔ J) - rk M = rk J - rk (J ⊓ M) := by linarith
      exact_mod_cast this
    unfold Φ
    have : θ * O.card * (rk (M ⊔ J) : ℝ) - θ * O.card * rk M = θ * O.card * ((rk J : ℝ) - rk (J ⊓ M)) := by
      rw [← mul_sub, e]
    rw [Finset.sum_sub_distrib] at *
    linarith
  refine ⟨M, hfix, ?_, ?_, ?_⟩
  · -- compare `M` with `M ⊓ u`
    have h := hmax (M ⊓ u) (le_inf hM1 (bot_le_mem hu hu)) (inf_le_left.trans hM2)
    have key : ∀ C ∈ O, (rk (M ⊓ C) : ℝ) - rk ((M ⊓ u) ⊓ C) ≤ r := by
      intro C hC
      have e1 := rk_sub_inf_mono rk hstrict hmod (inf_le_right : M ⊓ C ≤ C) u
      have e2 : (M ⊓ C) ⊓ u = (M ⊓ u) ⊓ C := by rw [inf_assoc, inf_comm C u, ← inf_assoc]
      rw [e2] at e1
      have := hr2 C hC
      have : rk (M ⊓ C) - rk ((M ⊓ u) ⊓ C) ≤ r := by linarith
      exact_mod_cast this
    have hs := Finset.sum_le_sum key
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    unfold Φ at h
    have e3 : ((rk (M ⊓ u) : ℤ) : ℝ) = rk (u ⊓ M) := by rw [inf_comm]
    have : θ * O.card * ((rk M : ℝ) - rk (M ⊓ u)) ≤ O.card * r := by nlinarith
    have : O.card * (θ * ((rk M : ℝ) - rk (M ⊓ u))) ≤ O.card * r := by linarith
    exact le_of_mul_le_mul_left this hN
  · -- compare `M` with `M ⊔ u`
    have h := hmax (M ⊔ u) (hM1.trans le_sup_left) (sup_le hM2 (le_top_mem hu hu))
    have hi := incr u le_rfl
    have key : ∀ C ∈ O, ((rk u : ℝ) - rk (u ⊓ M)) - r ≤ (rk (u ⊓ C) : ℝ) - rk (u ⊓ C ⊓ M) := by
      intro C hC
      have e1 : rk (u ⊓ C ⊓ M) ≤ rk (u ⊓ M) := hm (inf_le_inf_right M inf_le_left)
      have := hr1 C hC
      have e4 : rk u - rk (u ⊓ M) - r ≤ rk (u ⊓ C) - rk (u ⊓ C ⊓ M) := by linarith
      exact_mod_cast e4
    have hs := Finset.sum_le_sum key
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have : O.card * ((1 - θ) * ((rk u : ℝ) - rk (u ⊓ M))) ≤ O.card * r := by nlinarith
    exact le_of_mul_le_mul_left this hN
  · intro J hJ hlt
    have hJM : ¬ J ≤ M := by
      intro hle
      rw [inf_eq_left.mpr hle] at hlt
      exact lt_irrefl _ hlt
    have hstr : Φ rk O θ (M ⊔ J) < Φ rk O θ M := by
      by_contra hcon
      push Not at hcon
      exact hJM (le_sup_right.trans (hlarg _ (hM1.trans le_sup_left)
        (sup_le hM2 (hJ.trans (le_top_mem hu hu))) hcon))
    have hi := incr J hJ
    have hlt' : ∑ C ∈ O, ((rk (J ⊓ C) : ℝ) - rk (J ⊓ C ⊓ M)) <
        ∑ _C ∈ O, θ * ((rk J : ℝ) - rk (J ⊓ M)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact Finset.exists_lt_of_sum_lt hlt'

end Lat

/-! ## The finite-orbit theorem for submodules -/

section Orbit

open KPFamilies

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A finite intersection of submodules commensurable with `A` has finite colength in `A`. -/
theorem d_inter_ne_top {ι : Type*} (a : ι → Submodule R M) (A : Submodule R M) (ha : ∀ y, d A (a y) ≠ ⊤)
    (T : Finset ι) : d A (KPFull.PartB.inter a T) ≠ ⊤ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : KPFull.PartB.inter a ∅ = ⊤ := by simp [KPFull.PartB.inter]
    rw [this, d_eq_zero.mpr le_top]
    exact ENat.zero_ne_top
  | insert y T _ ih =>
    rw [KPFull.PartB.inter_insert]
    have h1 : d A (a y ⊓ KPFull.PartB.inter a T) = d A (A ⊓ a y ⊓ KPFull.PartB.inter a T) := by
      rw [inf_assoc, d_inf]
    rw [h1]
    exact ne_top_of_le_ne_top (by simp [ha y, ih]) (d_lower _ _ _)

variable {G : Type*} [Group G] (ρ : G →* (Submodule R M ≃o Submodule R M))

/-- **The largest maximizer, for submodules.** For a submodule `A` with finite orbit and `d(A, gA) ≤ r`, and a level
`θ`, there is an invariant `M` (the largest maximizer of `S ↦ E_C dim(S ∩ C) - θ dim S` on `[⋂ C, ∑ C]`) with
`θ d(M, A) ≤ r`, `(1 - θ) d(A, M) ≤ r`, and the descent property. -/
theorem exists_maximizer (A : Submodule R M) (hfin : (Set.range fun g : G => ρ g A).Finite) (r : ℕ)
    (hr : ∀ g, d A (ρ g A) ≤ r) (θ : ℝ) :
    ∃ W : Submodule R M, (∀ g, ρ g W = W) ∧ IsComm A W ∧
      θ * ((d W A).toNat : ℝ) ≤ r ∧ (1 - θ) * ((d A W).toNat : ℝ) ≤ r ∧
      ∀ J : Submodule R M, J ≤ A → d A J ≠ ⊤ → 0 < (d J W).toNat →
        ∃ g : G, ((d (J ⊓ ρ g A) W).toNat : ℝ) < θ * (d J W).toNat := by
  classical
  let act := actCL A ρ r hr
  let u : CL A := ⟨A, comm_self A⟩
  have actval : ∀ g (S : CL A), (act g S).1 = ρ g S.1 := fun g S => rfl
  have hfin' : (Set.range fun g : G => act g u).Finite := by
    refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  let O := hfin'.toFinset
  have memO : ∀ C, C ∈ O ↔ ∃ g, act g u = C := fun C => by simp [O]
  have hu : u ∈ O := (memO u).mpr ⟨1, Subtype.ext (by simp [actval, u])⟩
  have hO : ∀ g, ∀ C ∈ O, act g C ∈ O := by
    intro g C hC
    obtain ⟨h, rfl⟩ := (memO C).mp hC
    exact (memO _).mpr ⟨g * h, actCL_mul A ρ r hr g h u⟩
  have toNat_le : ∀ {X Y : Submodule R M}, d X Y ≤ r → (d X Y).toNat ≤ r := fun h => by
    have := ENat.toNat_le_toNat h (by simp)
    simpa using this
  have hr1 : ∀ C ∈ O, rkA A u - rkA A (u ⊓ C) ≤ (r : ℤ) := by
    intro C hC
    obtain ⟨g, rfl⟩ := (memO C).mp hC
    rw [rkA_sub_inf]
    exact_mod_cast toNat_le (hr g)
  have hr2 : ∀ C ∈ O, rkA A C - rkA A (C ⊓ u) ≤ (r : ℤ) := by
    intro C hC
    obtain ⟨g, rfl⟩ := (memO C).mp hC
    rw [rkA_sub_inf]
    exact_mod_cast toNat_le (dgA A ρ r hr g)
  obtain ⟨W, hfix, h1, h2, hdesc⟩ := exists_fixed_descent act (actCL_mul A ρ r hr) (rkA A) (rkA_strict A)
    (rkA_mod A) (rkA_inv A ρ r hr) hO hu (r : ℤ) hr1 hr2 θ
  refine ⟨W.1, fun g => congrArg Subtype.val (hfix g), W.2, ?_, ?_, ?_⟩
  · have e : ((rkA A W : ℤ) : ℝ) - rkA A (W ⊓ u) = ((d W.1 A).toNat : ℝ) := by
      exact_mod_cast rkA_sub_inf A W u
    rw [e] at h1; exact_mod_cast h1
  · have e : ((rkA A u : ℤ) : ℝ) - rkA A (u ⊓ W) = ((d A W.1).toNat : ℝ) := by
      exact_mod_cast rkA_sub_inf A u W
    rw [e] at h2; exact_mod_cast h2
  · intro J hJA hfinJ hpos
    have cJ : IsComm A J := ⟨by rw [d_eq_zero.mpr hJA]; exact ENat.zero_ne_top, hfinJ⟩
    let J' : CL A := ⟨J, cJ⟩
    have hlt : rkA A (J' ⊓ W) < rkA A J' := by
      have := rkA_sub_inf A J' W
      have : (0 : ℤ) < ((d J W.1).toNat : ℤ) := by exact_mod_cast hpos
      linarith
    obtain ⟨C, hC, hCl⟩ := hdesc J' hJA hlt
    obtain ⟨g, rfl⟩ := (memO C).mp hC
    refine ⟨g, ?_⟩
    have e1 := rkA_sub_inf A (J' ⊓ act g u) W
    have e2 := rkA_sub_inf A J' W
    have e3 : ((J' ⊓ act g u : CL A)).1 = J ⊓ ρ g A := rfl
    rw [e3] at e1
    have e1' : ((rkA A (J' ⊓ act g u) : ℤ) : ℝ) - rkA A (J' ⊓ act g u ⊓ W) = ((d (J ⊓ ρ g A) W.1).toNat : ℝ) := by
      exact_mod_cast e1
    have e2' : ((rkA A J' : ℤ) : ℝ) - rkA A (J' ⊓ W) = ((d J W.1).toNat : ℝ) := by exact_mod_cast e2
    rw [e1', e2'] at hCl
    exact hCl

/-- **The geometric descent.** Members `a g = g A`; the finite intersection `inter a T` (with `1 ∈ T`) at distance
`ν < θ^{-n}` from the invariant `W` reaches `W` after at most `n` further intersections, at cost `r` each. -/
theorem geometric_descent (A : Submodule R M) (r : ℕ) (hr : ∀ g, d A (ρ g A) ≤ r)
    (W : Submodule R M) (cW : IsComm A W) {θ : ℝ} (hθ0 : 0 < θ)
    (hdesc : ∀ J : Submodule R M, J ≤ A → d A J ≠ ⊤ → 0 < (d J W).toNat →
      ∃ g : G, ((d (J ⊓ ρ g A) W).toNat : ℝ) < θ * (d J W).toNat) :
    ∀ (n : ℕ) (T : Finset G), (1 : G) ∈ T →
      ((d (KPFull.PartB.inter (fun g => ρ g A) T) W).toNat : ℝ) < (1 / θ) ^ n →
      ∃ T' : Finset G, T ⊆ T' ∧ KPFull.PartB.inter (fun g => ρ g A) T' ≤ W ∧
        d (KPFull.PartB.inter (fun g => ρ g A) T) (KPFull.PartB.inter (fun g => ρ g A) T') ≤ ((r * n : ℕ) : ℕ∞) := by
  classical
  set a : G → Submodule R M := fun g => ρ g A with ha
  have ha1 : a 1 = A := by simp [ha]
  have hfa : ∀ g, d A (a g) ≠ ⊤ := fun g => ne_top_of_le_ne_top (ENat.natCast_ne_top r) (hr g)
  have hJA : ∀ T : Finset G, (1 : G) ∈ T → KPFull.PartB.inter a T ≤ A := fun T h1 =>
    ha1 ▸ KPFull.PartB.inter_le a h1
  -- at distance `0` we are inside `W`
  have zero_case : ∀ T : Finset G, (1 : G) ∈ T → (d (KPFull.PartB.inter a T) W).toNat = 0 →
      KPFull.PartB.inter a T ≤ W := by
    intro T h1 h0
    have cJ : IsComm A (KPFull.PartB.inter a T) :=
      ⟨by rw [d_eq_zero.mpr (hJA T h1)]; exact ENat.zero_ne_top, d_inter_ne_top a A hfa T⟩
    have hne : d (KPFull.PartB.inter a T) W ≠ ⊤ := (pf_of_comm cJ cW).1
    have : d (KPFull.PartB.inter a T) W = 0 := by
      rw [← ENat.natCast_toNat hne, h0]; rfl
    exact d_eq_zero.mp this
  intro n
  induction n with
  | zero =>
    intro T h1 hT
    have h0 : (d (KPFull.PartB.inter a T) W).toNat = 0 := by
      have : ((d (KPFull.PartB.inter a T) W).toNat : ℝ) < 1 := by simpa using hT
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    refine ⟨T, subset_rfl, zero_case T h1 h0, ?_⟩
    rw [d_eq_zero.mpr le_rfl]; exact zero_le
  | succ n ih =>
    intro T h1 hT
    rcases Nat.eq_zero_or_pos (d (KPFull.PartB.inter a T) W).toNat with h0 | hpos
    · refine ⟨T, subset_rfl, zero_case T h1 h0, ?_⟩
      rw [d_eq_zero.mpr le_rfl]; exact zero_le
    · obtain ⟨g, hg⟩ := hdesc _ (hJA T h1) (d_inter_ne_top a A hfa T) hpos
      have hins : KPFull.PartB.inter a (insert g T) = KPFull.PartB.inter a T ⊓ ρ g A := by
        rw [KPFull.PartB.inter_insert, inf_comm]
      have hlt : ((d (KPFull.PartB.inter a (insert g T)) W).toNat : ℝ) < (1 / θ) ^ n := by
        rw [hins]
        have hθn : θ * (1 / θ) ^ (n + 1) = (1 / θ) ^ n := by
          rw [pow_succ]; field_simp
        calc _ < θ * ((d (KPFull.PartB.inter a T) W).toNat : ℝ) := hg
          _ ≤ θ * (1 / θ) ^ (n + 1) := by gcongr
          _ = (1 / θ) ^ n := hθn
      obtain ⟨T', hsub, hT'W, hcost⟩ := ih (insert g T) (Finset.mem_insert_of_mem h1) hlt
      refine ⟨T', (Finset.subset_insert g T).trans hsub, hT'W, ?_⟩
      have hchain := d_add (KPFull.PartB.inter_anti a hsub)
        (KPFull.PartB.inter_anti a (Finset.subset_insert g T))
      have hstep : d (KPFull.PartB.inter a T) (KPFull.PartB.inter a (insert g T)) ≤ r := by
        rw [hins, d_inf]
        exact (d_mono_left (hJA T h1)).trans (hr g)
      rw [hchain]
      calc _ ≤ (r : ℕ∞) + ((r * n : ℕ) : ℕ∞) := add_le_add hstep hcost
        _ = ((r * (n + 1) : ℕ) : ℕ∞) := by push_cast; ring

/-- The number of steps: `(1 - θ)⁻¹ r < θ^{-k}` for `k = ⌈log(1 + r/(1-θ)) / log(1/θ)⌉`. -/
theorem lt_pow_steps {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 ≤ x) :
    x < (1 / θ) ^ ⌈Real.log (1 + x) / Real.log (1 / θ)⌉₊ := by
  have hl : 0 < Real.log (1 / θ) := Real.log_pos (by rw [lt_div_iff₀ hθ0]; linarith)
  set k := ⌈Real.log (1 + x) / Real.log (1 / θ)⌉₊
  have hk : Real.log (1 + x) ≤ k * Real.log (1 / θ) := by
    have := Nat.le_ceil (Real.log (1 + x) / Real.log (1 / θ))
    rwa [div_le_iff₀ hl] at this
  have hpos : 0 < (1 / θ) ^ k := by positivity
  rw [← Real.log_pow] at hk
  have := (Real.log_le_log_iff (by linarith) hpos).mp hk
  linarith

/-- **Theorem 6.3 of the joint paper (finite orbits, explicit form), lattice version.** A group `G` acts by
automorphisms of the lattice of submodules of a module over any ring (linear or semilinear actions), the orbit of `A`
is finite, and `ℓ(A / (A ∩ gA)) ≤ r` for all `g`. Then for every `θ ∈ (0, 1)` there is a `G`-fixed finite sum of
finite nonempty intersections `W = ∑_{s ∈ S} ⋂_{g ∈ s} gA` of members of the orbit with
`ℓ(W / (W ∩ A)) ≤ r / θ` and `ℓ(A / (A ∩ W)) ≤ r ⌈log(1 + r/(1-θ)) / log(1/θ)⌉`. -/
theorem si_single_orbit_upper_lattice (A : Submodule R M) (hfin : (Set.range fun g : G => ρ g A).Finite) (r : ℕ)
    (hr : ∀ g : G, Module.length R (A ⧸ (ρ g A).submoduleOf A) ≤ r) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (S : Finset (Finset G)) (W : Submodule R M),
      S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧ W = (⨆ s ∈ S, ⨅ g ∈ s, ρ g A) ∧ (∀ g, ρ g W = W) ∧
      Module.length R (W ⧸ A.submoduleOf W) ≤ (⌊(r : ℝ) / θ⌋₊ : ℕ) ∧
      Module.length R (A ⧸ W.submoduleOf A) ≤
        (r * ⌈Real.log (1 + r / (1 - θ)) / Real.log (1 / θ)⌉₊ : ℕ) := by
  classical
  have hr' : ∀ g, d A (ρ g A) ≤ r := hr
  obtain ⟨W, hfix, cW, h1, h2, hdesc⟩ := exists_maximizer ρ A hfin r hr' θ
  set a : G → Submodule R M := fun g => ρ g A with ha
  have ha1 : KPFull.PartB.inter a {1} = A := by rw [KPFull.PartB.inter_singleton]; simp [ha]
  set k := ⌈Real.log (1 + r / (1 - θ)) / Real.log (1 / θ)⌉₊
  have h1θ : 0 < 1 - θ := by linarith
  have hstart : ((d (KPFull.PartB.inter a {1}) W).toNat : ℝ) < (1 / θ) ^ k := by
    rw [ha1]
    have hx : ((d A W).toNat : ℝ) ≤ r / (1 - θ) := by
      rw [le_div_iff₀ h1θ]; linarith
    exact hx.trans_lt (lt_pow_steps hθ0 hθ1 (by positivity))
  obtain ⟨T0, hT0sub, hT0W, hcost⟩ :=
    geometric_descent ρ A r hr' W cW hθ0 hdesc k {1} (Finset.mem_singleton_self 1) hstart
  rw [ha1] at hcost
  have h1T0 : (1 : G) ∈ T0 := hT0sub (Finset.mem_singleton_self 1)
  have hel : KPFull.PartB.Eligible a W T0 := ⟨⟨1, h1T0⟩, hT0W⟩
  have hfinWT : d W (KPFull.PartB.inter a T0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (KPFull.PartB.d_triangle W A _)
    exact WithTop.add_ne_top.mpr ⟨cW.1, ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcost⟩
  obtain ⟨F, hT0F, hF, hD⟩ := KPFull.PartB.sumInter_eq_finite hel hfinWT
  have hfam : ∀ g x, ∃ y, ρ g (a x) = a y := fun g x => ⟨g * x, by simp [ha, map_mul]⟩
  refine ⟨F, KPFull.PartB.sumInter a W, ⟨T0, hT0F⟩, fun T hT => (hF T hT).1, hD,
    KPFull.PartB.sumInter_fixed_of_lattice_group ρ a W hfam hfix, ?_, ?_⟩
  · -- `d(D, A) ≤ d(W, A) ≤ r / θ`
    have hle : d (KPFull.PartB.sumInter a W) A ≤ d W A :=
      KPFull.PartB.d_mono_left (KPFull.PartB.sumInter_le a W)
    refine hle.trans ?_
    rw [← ENat.natCast_toNat cW.1]
    have : (d W A).toNat ≤ ⌊(r : ℝ) / θ⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hθ0]; linarith
    exact_mod_cast this
  · -- `d(A, D) ≤ d(A, inter T0) ≤ r k`
    exact (KPFull.PartB.d_anti_right (KPFull.PartB.le_sumInter hel)).trans hcost

/-- **Theorem 6.3 of the joint paper (finite orbits, explicit form), vector spaces.** Any group acting linearly on
a vector space of any dimension over a division ring; the orbit of `A` is finite and `dim A / (A ∩ gA) ≤ r` for
all `g`. For every `θ ∈ (0, 1)` there is a `G`-invariant finite sum `W = ∑_{s ∈ S} ⋂_{g ∈ s} gA` of finite
nonempty intersections of members of the orbit with `dim W / (W ∩ A) ≤ r / θ` and
`dim A / (A ∩ W) ≤ r ⌈log(1 + r/(1-θ)) / log(1/θ)⌉`. -/
theorem si_single_orbit_upper {K V G : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V)
    (hfin : (Set.range fun g : G => A.map (ρ g : V →ₗ[K] V)).Finite) (r : ℕ)
    (hr : ∀ g : G, Module.rank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ r)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (S : Finset (Finset G)) (W : Submodule K V),
      S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧ W = (⨆ s ∈ S, ⨅ g ∈ s, A.map (ρ g : V →ₗ[K] V)) ∧
      (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) ∧
      Module.rank K (W ⧸ A.submoduleOf W) ≤ (⌊(r : ℝ) / θ⌋₊ : ℕ) ∧
      Module.rank K (A ⧸ W.submoduleOf A) ≤ (r * ⌈Real.log (1 + r / (1 - θ)) / Real.log (1 / θ)⌉₊ : ℕ) := by
  have hr' : ∀ g : G, Module.length K (A ⧸ (KPFamilies.linearAct ρ g A).submoduleOf A) ≤ r := fun g =>
    (KPFull.PartB.d_le_iff_rank _ _ r).mpr (hr g)
  obtain ⟨S, W, hS, hS', hW, hinv, h1, h2⟩ :=
    si_single_orbit_upper_lattice (KPFamilies.linearAct ρ) A hfin r hr' θ hθ0 hθ1
  exact ⟨S, W, hS, hS', hW, hinv, (KPFull.PartB.d_le_iff_rank _ _ _).mp h1,
    (KPFull.PartB.d_le_iff_rank _ _ _).mp h2⟩

end Orbit

/-! ## The asymptotic form `(1 + o(1)) r log r / log log r` -/

section Asymptotic

open Filter Asymptotics

/-- For `a = 1/(1 + ε/2)`: eventually `y^a ≥ 2` and `y^a log y + log y + (1 + ε/2) log 3 ≤ (ε/2) y`. -/
theorem eventually_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, 1 < Y ∧ ∀ y, Y ≤ y → 2 ≤ y ^ (1 / (1 + ε / 2)) ∧
      y ^ (1 / (1 + ε / 2)) * Real.log y + Real.log y + (1 + ε / 2) * Real.log 3 ≤ ε / 2 * y := by
  set a := 1 / (1 + ε / 2) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one (by positivity)]; linarith
  have h1 : (fun y : ℝ => y ^ a * Real.log y) =o[atTop] id := by
    have hl := isLittleO_log_rpow_atTop (sub_pos.mpr ha1)
    have h2 := (isBigO_refl (fun y : ℝ => y ^ a) atTop).mul_isLittleO hl
    refine h2.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [← Real.rpow_add hy]
    simp
  have h3 : (fun y : ℝ => y ^ a * Real.log y + Real.log y + (1 + ε / 2) * Real.log 3) =o[atTop] id :=
    (h1.add Real.isLittleO_log_id_atTop).add (isLittleO_const_id_atTop _)
  have hb := h3.bound (by positivity : 0 < ε / 2)
  have hev := (hb.and ((tendsto_rpow_atTop ha0).eventually_ge_atTop 2)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hev
  refine ⟨max Y 2, by simp, fun y hy => ?_⟩
  obtain ⟨⟨hn, h2⟩, hy1⟩ := hY y ((le_max_left _ _).trans hy)
  refine ⟨h2, ?_⟩
  have hy0 : 0 < y := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hy0] at hn
  exact (le_abs_self _).trans hn

/-- **The numerical choice of `θ`** (`θ = (log r)^{-a}` with `a = 1/(1 + ε/2)`): for every `ε > 0` and every large
`r`, the bound of Theorem 6.3 is at most `(1 + ε) r log r / log log r`. -/
theorem si_bound_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ((⌊(r : ℝ) / θ⌋₊ : ℕ) : ℝ) + ((r * ⌈Real.log (1 + r / (1 - θ)) / Real.log (1 / θ)⌉₊ : ℕ) : ℝ) ≤
        (1 + ε) * (r * Real.log r / Real.log (Real.log r)) := by
  obtain ⟨Y, hY1, hY⟩ := eventually_bound ε hε
  refine ⟨⌈Real.exp Y⌉₊, fun r hr => ?_⟩
  set c := 1 + ε / 2 with hc
  set a := 1 / c with ha
  have hc0 : 0 < c := by positivity
  have hrY : Real.exp Y ≤ r := (Nat.ceil_le.mp hr)
  have hr0 : (0 : ℝ) < r := (Real.exp_pos Y).trans_le hrY
  set L := Real.log r with hL
  have hLY : Y ≤ L := (Real.le_log_iff_exp_le hr0).mpr hrY
  have hL1 : 1 < L := hY1.trans_le hLY
  have hL0 : 0 < L := by linarith
  obtain ⟨hp2, hkey⟩ := hY L hLY
  set p := L ^ a with hp
  set LL := Real.log L with hLL
  have hLL0 : 0 < LL := Real.log_pos hL1
  have hr1 : (1 : ℝ) ≤ r := by
    have : 0 < r := by exact_mod_cast hr0
    exact_mod_cast this
  set θ := 1 / p with hθ
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by rw [hθ]; exact one_div_le_one_div_of_le (by norm_num) hp2
  refine ⟨θ, hθ0, by linarith, ?_⟩
  -- the first term
  have hF : ((⌊(r : ℝ) / θ⌋₊ : ℕ) : ℝ) ≤ r * p := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [hθ]; field_simp
  -- the number of steps
  have hlogθ : Real.log (1 / θ) = a * LL := by
    rw [hθ, one_div_one_div, hp, Real.log_rpow hL0]
  have hx : Real.log (1 + r / (1 - θ)) ≤ Real.log 3 + L := by
    have h1 : r / (1 - θ) ≤ 2 * r := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 0 < 1 + r / (1 - θ) := by
      have : 0 ≤ r / (1 - θ) := div_nonneg hr0.le (by linarith)
      linarith
    calc Real.log (1 + r / (1 - θ)) ≤ Real.log (3 * r) := Real.log_le_log h2 (by linarith)
      _ = Real.log 3 + L := Real.log_mul (by norm_num) hr0.ne'
  have hxn : 0 ≤ Real.log (1 + r / (1 - θ)) := by
    apply Real.log_nonneg
    have : 0 ≤ r / (1 - θ) := div_nonneg hr0.le (by linarith)
    linarith
  set Z1 := Real.log 3 / LL with hZ1
  set X := L / LL with hX
  have hratio : Real.log (1 + r / (1 - θ)) / Real.log (1 / θ) ≤ c * Z1 + c * X := by
    rw [hlogθ, div_le_iff₀ (by positivity)]
    have e : (c * Z1 + c * X) * (a * LL) = Real.log 3 + L := by
      rw [hZ1, hX, ha]; field_simp
    rw [e]; exact hx
  have hC : ((⌈Real.log (1 + r / (1 - θ)) / Real.log (1 / θ)⌉₊ : ℕ) : ℝ) ≤ c * Z1 + c * X + 1 := by
    have := Nat.ceil_lt_add_one (div_nonneg hxn (hlogθ ▸ (by positivity : (0:ℝ) ≤ a * LL)))
    linarith
  have key' : p + 1 + c * Z1 ≤ ε / 2 * X := by
    rw [hZ1, hX]
    have e1 : p + 1 + c * (Real.log 3 / LL) = (p * LL + LL + c * Real.log 3) / LL := by field_simp
    have e2 : ε / 2 * (L / LL) = ε / 2 * L / LL := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hkey hLL0.le
  have hgoal : (1 + ε) * (r * L / LL) = r * (c * X) + r * (ε / 2 * X) := by
    rw [hX, hc]; ring
  rw [hgoal]
  push_cast
  have m1 := mul_le_mul_of_nonneg_left hC hr0.le
  have m2 := mul_le_mul_of_nonneg_left key' hr0.le
  nlinarith

end Asymptotic

section AsymptoticStatement

universe u v w

/-- **Theorem 6.3 of the joint paper, asymptotic form: `δ(A, W) ≤ (1 + o(1)) r log r / log log r`.** For every
`ε > 0` there is `r₀` such that for every `r ≥ r₀`, every group acting linearly on a vector space over a division
ring, and every `A` with finite orbit and `dim A / (A ∩ gA) ≤ r` for all `g`, some `G`-invariant finite sum of
finite nonempty intersections `W` of members of the orbit has
`dim W / (W ∩ A) + dim A / (A ∩ W) ≤ (1 + ε) r log r / log log r`. -/
theorem si_single_orbit_upper_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ {K : Type u} {V : Type v} {G : Type w} [DivisionRing K] [AddCommGroup V] [Module K V] [Group G]
      (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V),
      (Set.range fun g : G => A.map (ρ g : V →ₗ[K] V)).Finite → ∀ r : ℕ, r₀ ≤ r →
      (∀ g : G, Module.rank K (A ⧸ (A.map (ρ g : V →ₗ[K] V)).submoduleOf A) ≤ r) →
      ∃ (S : Finset (Finset G)) (W : Submodule K V),
        S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧ W = (⨆ s ∈ S, ⨅ g ∈ s, A.map (ρ g : V →ₗ[K] V)) ∧
        (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) ∧
        ∃ m n : ℕ, Module.rank K (W ⧸ A.submoduleOf W) = m ∧ Module.rank K (A ⧸ W.submoduleOf A) = n ∧
          (m + n : ℝ) ≤ (1 + ε) * (r * Real.log r / Real.log (Real.log r)) := by
  obtain ⟨r₀, hr₀⟩ := si_bound_asymptotic ε hε
  refine ⟨r₀, fun ρ A hfin r hr hrA => ?_⟩
  obtain ⟨θ, hθ0, hθ1, hb⟩ := hr₀ r hr
  obtain ⟨S, W, hS, hS', hW, hinv, h1, h2⟩ := si_single_orbit_upper ρ A hfin r hrA θ hθ0 hθ1
  obtain ⟨m, hm', hm⟩ := Cardinal.exists_nat_eq_of_le_nat h1
  obtain ⟨n, hn', hn⟩ := Cardinal.exists_nat_eq_of_le_nat h2
  refine ⟨S, W, hS, hS', hW, hinv, m, n, hm, hn, ?_⟩
  have : ((m + n : ℕ) : ℝ) ≤ ((⌊(r : ℝ) / θ⌋₊ : ℕ) : ℝ) +
      ((r * ⌈Real.log (1 + r / (1 - θ)) / Real.log (1 / θ)⌉₊ : ℕ) : ℝ) := by
    rw [← Nat.cast_add]; exact_mod_cast Nat.add_le_add hm' hn'
  push_cast at this hb
  linarith

end AsymptoticStatement

/-! ## Corollary 5.5: total distance `2r - 1 + r (1 + ⌊log₂ 2r⌋)` with the Theorem A form -/

section HalfLevel

variable {L G : Type*} [Lattice L] [Group G]
  (act : G → L ≃o L) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
  (rk : L → ℤ) (hstrict : StrictMono rk)
  (hmod : ∀ x y, rk (x ⊔ y) + rk (x ⊓ y) = rk x + rk y)
  (hinv : ∀ g x, rk (act g x) = rk x) (u : L)

include hmul hstrict hmod hinv in
/-- **Part A at a level just above `1/2`** (lattice form). For `r ≥ 1` there is a fixed `w` such that every `B`
within `r` of all translates of `u` has `rk(w / w ⊓ B) ≤ 2r - 1` and `rk(B / B ⊓ w) ≤ 2r`, and `w` satisfies the
enlargement inequality at a level `t ≥ 1/2` with `(t - 1/2) 2r + τ < 1/2`. -/
theorem exists_fixed_half (r : ℤ) (hr1 : 1 ≤ r) (hr : ∀ g, rk u - rk (act g u ⊓ u) ≤ r) :
    ∃ w, (∀ g, act g w = w) ∧
      (∀ B, (∀ g, rk B - rk (B ⊓ act g u) ≤ r) → (∀ g, rk (act g u) - rk (act g u ⊓ B) ≤ r) →
        rk w - rk (w ⊓ B) ≤ 2 * r - 1 ∧ rk B - rk (B ⊓ w) ≤ 2 * r) ∧
      ∃ (t τ : ℝ) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (σ : ι → G), 0 ≤ τ ∧ 1 / 2 ≤ t ∧
        (t - 1 / 2) * (2 * r) + τ < 1 / 2 ∧
        ∀ E, KPFamLat.avg (fun i => (rk (act (σ i) u ⊓ E) : ℝ) - rk (act (σ i) u ⊓ w)) ≤
          t * ((rk E : ℝ) - rk w) + τ := by
  have hR1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set η : ℝ := 1 / (16 * (r + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηr : η * (16 * ((r : ℝ) + 1)) = 1 := by rw [hη]; field_simp
  obtain ⟨t, htl, hth, w, hw, hB, ι, hF, hN, σ, hE⟩ :=
    KPFamLat.exists_fixed_first_order act hmul rk hstrict hmod hinv u r hr
      (lo := 1 / 2 + η) (hi := 1 / 2 + 2 * η) (θ := η / 2) (by linarith) (by linarith)
      (by nlinarith) (by linarith)
  refine ⟨w, hw, fun B hB1 hB2 => ?_, t, η / 2, ι, hF, hN, σ, by linarith, by linarith, ?_, hE⟩
  · obtain ⟨h1, h2⟩ := hB B hB1 hB2
    constructor
    · by_contra hcon
      push Not at hcon
      have hc : 2 * (r : ℝ) ≤ (rk w : ℝ) - rk (w ⊓ B) := by
        have : 2 * r ≤ rk w - rk (w ⊓ B) := by omega
        exact_mod_cast this
      have m1 : (1 / 2 + η) * (2 * r) ≤ t * ((rk w : ℝ) - rk (w ⊓ B)) := by
        have := mul_le_mul htl hc (by linarith) (by linarith)
        linarith
      nlinarith
    · by_contra hcon
      push Not at hcon
      have hc : 2 * (r : ℝ) + 1 ≤ (rk B : ℝ) - rk (B ⊓ w) := by
        have : 2 * r + 1 ≤ rk B - rk (B ⊓ w) := by omega
        exact_mod_cast this
      have m1 : (1 / 2 - 2 * η) * (2 * r + 1) ≤ (1 - t) * ((rk B : ℝ) - rk (B ⊓ w)) := by
        have := mul_le_mul (show 1 / 2 - 2 * η ≤ 1 - t by linarith) hc (by linarith) (by nlinarith)
        linarith
      nlinarith
  · have : (t - 1 / 2) * (2 * r) ≤ 2 * η * (2 * r) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

end HalfLevel

section HalfExport

open KPFamilies

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Part A at a level just above `1/2`, for submodules** (the analogue of `KPFamilies.kp_family_export`). -/
theorem export_half {G X : Type*} [Group G] [Nonempty X] (ρ : G →* (Submodule R M ≃o Submodule R M))
    (A : X → Submodule R M) (hA : ∀ g x, ∃ y, ρ g (A x) = A y) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ x y, d (A x) (A y) ≤ r) :
    ∃ W : Submodule R M, (∀ g, ρ g W = W) ∧
      (∀ x, d W (A x) ≤ ((2 * r - 1 : ℕ) : ℕ∞) ∧ d (A x) W ≤ ((2 * r : ℕ) : ℕ∞)) ∧
      ∃ (s : Finset X) (wt : X → ℝ) (t τ : ℝ), (∀ y ∈ s, 0 ≤ wt y) ∧ ∑ y ∈ s, wt y = 1 ∧ 0 ≤ τ ∧
        1 / 2 ≤ t ∧ (t - 1 / 2) * (2 * r) + τ < 1 / 2 ∧
        ∀ E : Submodule R M, W ≤ E → d E W ≠ ⊤ →
          ∑ y ∈ s, wt y * ((d ((A y ⊔ W) ⊓ E) W).toNat : ℝ) ≤ t * ((d E W).toNat : ℝ) + τ := by
  classical
  obtain ⟨x0⟩ := ‹Nonempty X›
  have hr0 : ∀ g, d (A x0) (ρ g (A x0)) ≤ r := by
    intro g
    obtain ⟨y, hy⟩ := hA g x0
    rw [hy]
    exact hr x0 y
  have commx : ∀ x, IsComm (A x0) (A x) := fun x =>
    ⟨ne_top_of_le_ne_top (by simp) (hr x x0), ne_top_of_le_ne_top (by simp) (hr x0 x)⟩
  have toNat_le : ∀ x y, (d (A x) (A y)).toNat ≤ r := by
    intro x y
    have := ENat.toNat_le_toNat (hr x y) (by simp)
    simpa using this
  have actval : ∀ g (S : CL (A x0)), (actCL (A x0) ρ r hr0 g S).1 = ρ g S.1 := fun g S => rfl
  let u : CL (A x0) := ⟨A x0, comm_self (A x0)⟩
  have uval : u.1 = A x0 := rfl
  have hr' : ∀ g, rkA (A x0) u - rkA (A x0) (actCL (A x0) ρ r hr0 g u ⊓ u) ≤ (r : ℤ) := by
    intro g
    rw [inf_comm, rkA_sub_inf, actval, uval]
    obtain ⟨y, hy⟩ := hA g x0
    rw [hy]
    exact_mod_cast toNat_le x0 y
  obtain ⟨w, hw, hB, t, τ, ι, hF, hN, σ, hτ, ht1, ht2, hE⟩ :=
    exists_fixed_half (actCL (A x0) ρ r hr0) (actCL_mul (A x0) ρ r hr0) (rkA (A x0))
      (rkA_strict (A x0)) (rkA_mod (A x0)) (rkA_inv (A x0) ρ r hr0) u (r : ℤ) (by exact_mod_cast hr1) hr'
  refine ⟨w.1, fun g => congrArg Subtype.val (hw g), fun x => ?_, ?_⟩
  · let B : CL (A x0) := ⟨A x, commx x⟩
    have Bval : B.1 = A x := rfl
    have hB1 : ∀ g, rkA (A x0) B - rkA (A x0) (B ⊓ actCL (A x0) ρ r hr0 g u) ≤ (r : ℤ) := by
      intro g
      rw [rkA_sub_inf, actval, uval, Bval]
      obtain ⟨y, hy⟩ := hA g x0
      rw [hy]
      exact_mod_cast toNat_le x y
    have hB2 : ∀ g, rkA (A x0) (actCL (A x0) ρ r hr0 g u) -
        rkA (A x0) (actCL (A x0) ρ r hr0 g u ⊓ B) ≤ (r : ℤ) := by
      intro g
      rw [rkA_sub_inf, actval, uval, Bval]
      obtain ⟨y, hy⟩ := hA g x0
      rw [hy]
      exact_mod_cast toNat_le y x
    obtain ⟨h1, h2⟩ := hB B hB1 hB2
    rw [rkA_sub_inf, Bval] at h1 h2
    have f1 : d w.1 (A x) ≠ ⊤ := (pf_of_comm w.2 (commx x)).1
    have f2 : d (A x) w.1 ≠ ⊤ := (pf_of_comm (commx x) w.2).1
    constructor
    · have : (d w.1 (A x)).toNat ≤ 2 * r - 1 := by
        have : ((d w.1 (A x)).toNat : ℤ) ≤ 2 * r - 1 := h1
        omega
      rw [← ENat.natCast_toNat f1]
      exact_mod_cast this
    · have : (d (A x) w.1).toNat ≤ 2 * r := by exact_mod_cast h2
      rw [← ENat.natCast_toNat f2]
      exact_mod_cast this
  · let yf : ι → X := fun i => Classical.choose (hA (σ i) x0)
    have hyf : ∀ i, ρ (σ i) (A x0) = A (yf i) := fun i => Classical.choose_spec (hA (σ i) x0)
    let wt : X → ℝ := fun y => ((Finset.univ.filter (fun i => yf i = y)).card : ℝ) / Fintype.card ι
    have hsum : ∀ F : X → ℝ, ∑ y ∈ Finset.univ.image yf, wt y * F y = KPFamLat.avg (fun i => F (yf i)) := by
      intro F
      simp only [KPFamLat.avg, wt]
      rw [Finset.sum_comp F yf, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [nsmul_eq_mul]
      ring
    have ht2' : (t - 1 / 2) * (2 * r) + τ < 1 / 2 := by push_cast at ht2; exact ht2
    refine ⟨Finset.univ.image yf, wt, t, τ, fun y _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ?_, hτ, ht1, ht2', ?_⟩
    · have h := hsum (fun _ => 1)
      simp only [mul_one] at h
      rw [h, KPFamLat.avg_const]
    · intro E hWE hfin
      have commE : IsComm (A x0) E := by
        refine ⟨?_, ?_⟩
        · have h1 : d E (A x0) ≤ d E w.1 + d w.1 (A x0) := d_triangle _ _ _
          exact ne_top_of_le_ne_top (by simp [hfin, w.2.1]) h1
        · exact ne_top_of_le_ne_top w.2.2 (d_anti_right hWE)
      let E' : CL (A x0) := ⟨E, commE⟩
      have hwE : w ≤ E' := hWE
      have h := hE E'
      have hEw : ((rkA (A x0) E' : ℝ) - rkA (A x0) w) = ((d E w.1).toNat : ℝ) := by
        have e := rkA_sub_inf (A x0) E' w
        rw [inf_eq_right.mpr hwE] at e
        exact_mod_cast e
      rw [hEw] at h
      have key : ∀ i, ((d ((A (yf i) ⊔ w.1) ⊓ E) w.1).toNat : ℝ) =
          (rkA (A x0) (actCL (A x0) ρ r hr0 (σ i) u ⊓ E') : ℝ) -
            rkA (A x0) (actCL (A x0) ρ r hr0 (σ i) u ⊓ w) := by
        intro i
        have e1 : actCL (A x0) ρ r hr0 (σ i) u ⊓ w = (actCL (A x0) ρ r hr0 (σ i) u ⊓ E') ⊓ w := by
          rw [inf_assoc, inf_eq_right.mpr hwE]
        have e2 : (actCL (A x0) ρ r hr0 (σ i) u ⊓ E').1 = A (yf i) ⊓ E := by
          show ρ (σ i) (A x0) ⊓ E = A (yf i) ⊓ E
          rw [hyf i]
        have e3 : (A (yf i) ⊔ w.1) ⊓ E = w.1 ⊔ (A (yf i) ⊓ E) := by
          rw [sup_comm]
          exact sup_inf_assoc_of_le _ hWE
        rw [e1, ← Int.cast_sub, rkA_sub_inf, e2, e3, sup_comm, d_sup]
        norm_cast
      calc ∑ y ∈ Finset.univ.image yf, wt y * ((d ((A y ⊔ w.1) ⊓ E) w.1).toNat : ℝ)
          = KPFamLat.avg (fun i => ((d ((A (yf i) ⊔ w.1) ⊓ E) w.1).toNat : ℝ)) := hsum _
        _ = KPFamLat.avg (fun i => (rkA (A x0) (actCL (A x0) ρ r hr0 (σ i) u ⊓ E') : ℝ) -
              rkA (A x0) (actCL (A x0) ρ r hr0 (σ i) u ⊓ w)) := by
            congr 1
            funext i
            exact key i
        _ ≤ t * ((d E w.1).toNat : ℝ) + τ := h

end HalfExport

section HalfDescent

open KPFull.PartB

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {ι : Type*}

/-- The halving descent property of `W`: every `L ≤ A x` with `1 ≤ n := d L W ≤ B` has a member `A y` with
`2 d(L ∩ A y, W) ≤ n`. -/
def DescentHalf (A : ι → Submodule R M) (W : Submodule R M) (B : ℕ) : Prop :=
  ∀ (L : Submodule R M) (x : ι) (n : ℕ), L ≤ A x → d L W = n → 1 ≤ n → n ≤ B →
    ∃ y, (2 : ℕ∞) * d (L ⊓ A y) W ≤ (n : ℕ∞)

/-- The number of halvings that bring `n` to `0`: `0` for `n = 0`, else `⌊log₂ n⌋ + 1`. -/
def halvings (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log 2 n + 1

theorem halvings_mono : Monotone halvings := by
  intro a b hab
  unfold halvings
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right hab)

theorem halvings_step {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * m ≤ n) : halvings m + 1 ≤ halvings n := by
  have hn0 : n ≠ 0 := by omega
  simp only [halvings, hn0, ↓reduceIte]
  split_ifs with h0
  · omega
  · have h1 : 2 ^ (Nat.log 2 m + 1) ≤ n := by
      rw [pow_succ]
      have := Nat.pow_log_le_self 2 h0
      omega
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega

theorem halvings_two_mul {r : ℕ} (hr : 1 ≤ r) : halvings (2 * r) = 1 + Nat.log 2 (2 * r) := by
  have h0 : 2 * r ≠ 0 := by omega
  simp only [halvings, h0, ↓reduceIte]
  ring

/-- Inequality (1) at a level `t ≥ 1/2` with `(t - 1/2) B + τ < 1/2` gives the halving descent property. -/
theorem descentHalf_of_first_order {A : ι → Submodule R M} {W : Submodule R M} {B : ℕ}
    (s : Finset ι) (w : ι → ℝ) (hw0 : ∀ y ∈ s, 0 ≤ w y) (hw1 : ∑ y ∈ s, w y = 1) (t τ : ℝ)
    (ht : 1 / 2 ≤ t) (htτ : (t - 1 / 2) * B + τ < 1 / 2)
    (h1 : ∀ E : Submodule R M, W ≤ E → d E W ≠ ⊤ →
      ∑ y ∈ s, w y * ((d ((A y ⊔ W) ⊓ E) W).toNat : ℝ) ≤ t * ((d E W).toNat : ℝ) + τ) :
    DescentHalf A W B := by
  intro L x n _ hn _ hnB
  have hEW : d (L ⊔ W) W = n := by rw [d_sup, hn]
  have hEfin : d (L ⊔ W) W ≠ ⊤ := by rw [hEW]; exact ENat.natCast_ne_top n
  have hsum := h1 (L ⊔ W) le_sup_right hEfin
  rw [hEW, ENat.toNat_natCast] at hsum
  have hc : ∀ y ∈ s, w y * ((d ((A y ⊔ W) ⊓ (L ⊔ W)) W).toNat : ℝ) = w y * ((d (A y ⊓ (L ⊔ W)) W).toNat : ℝ) :=
    fun y _ => by rw [d_sup_inf_eq le_sup_right]
  rw [Finset.sum_congr rfl hc] at hsum
  have hs : s.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hw1]; exact one_ne_zero)
  obtain ⟨y, _, hymin⟩ := Finset.exists_min_image s (fun y => (d (A y ⊓ (L ⊔ W)) W).toNat) hs
  have hk : ((d (A y ⊓ (L ⊔ W)) W).toNat : ℝ) ≤ t * n + τ := by
    calc ((d (A y ⊓ (L ⊔ W)) W).toNat : ℝ) = ∑ z ∈ s, w z * ((d (A y ⊓ (L ⊔ W)) W).toNat : ℝ) := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ z ∈ s, w z * ((d (A z ⊓ (L ⊔ W)) W).toNat : ℝ) := by
          refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (hw0 z hz)
          exact_mod_cast hymin z hz
      _ ≤ t * n + τ := hsum
  have hne : d (A y ⊓ (L ⊔ W)) W ≠ ⊤ := ne_top_of_le_ne_top hEfin (d_mono_left inf_le_right)
  obtain ⟨k, hkd⟩ := ENat.ne_top_iff_exists.mp hne
  have hkn : (d (A y ⊓ (L ⊔ W)) W).toNat = k := by rw [← hkd, ENat.toNat_natCast]
  rw [hkn] at hk
  have hreal : 2 * (k : ℝ) < n + 1 := by
    have hnB' : (n : ℝ) ≤ B := by exact_mod_cast hnB
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hnB')]
  have hnat : 2 * k ≤ n := by
    have : 2 * k < n + 1 := by exact_mod_cast hreal
    omega
  refine ⟨y, ?_⟩
  calc (2 : ℕ∞) * d (L ⊓ A y) W ≤ 2 * d (A y ⊓ (L ⊔ W)) W := by
        gcongr
        exact d_mono_left (le_inf inf_le_right (inf_le_left.trans le_sup_left))
    _ = ((2 * k : ℕ) : ℕ∞) := by rw [← hkd]; push_cast; ring
    _ ≤ (n : ℕ∞) := by exact_mod_cast hnat

/-- The halving descent: from `inter A T` (with `x ∈ T`) at distance `n ≤ B` from `W`, a larger finite set `T'`
has its intersection in `W`, at cost at most `r · halvings n`. -/
theorem descent_half [DecidableEq ι] {A : ι → Submodule R M} {W : Submodule R M} {r B : ℕ}
    (hA : ∀ x y, d (A x) (A y) ≤ r) (hdesc : DescentHalf A W B) :
    ∀ (n : ℕ) (x : ι) (T : Finset ι), x ∈ T → d (inter A T) W = n → n ≤ B →
      ∃ T' : Finset ι, T ⊆ T' ∧ inter A T' ≤ W ∧ d (inter A T) (inter A T') ≤ ((r * halvings n : ℕ) : ℕ∞) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x T hxT hn hnB
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      refine ⟨T, Finset.Subset.refl T, d_eq_zero.mp (by simpa using hn), ?_⟩
      rw [d_self]
      exact zero_le
    · obtain ⟨y, hy⟩ := hdesc (inter A T) x n (inter_le A hxT) hn hpos hnB
      have hfin : d (inter A T ⊓ A y) W ≠ ⊤ := by
        intro htop
        rw [htop, ENat.mul_top (by norm_num)] at hy
        exact ENat.natCast_ne_top _ (top_le_iff.mp hy)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hm] at hy
      have hy' : 2 * m ≤ n := by exact_mod_cast hy
      have hmn : m < n := by omega
      have hT1 : inter A (insert y T) = inter A T ⊓ A y := by rw [inter_insert, inf_comm]
      obtain ⟨T', hsub, hT'W, hcost⟩ := ih m hmn x (insert y T) (Finset.mem_insert_of_mem hxT)
        (by rw [hT1, hm]) (hmn.le.trans hnB)
      refine ⟨T', (Finset.subset_insert y T).trans hsub, hT'W, ?_⟩
      have hchain := d_add (inter_anti A hsub) (inter_anti A (Finset.subset_insert y T))
      have hstep : d (inter A T) (inter A (insert y T)) ≤ r := by
        rw [hT1, d_inf]
        exact (d_mono_left (inter_le A hxT)).trans (hA x y)
      have hPmn := halvings_step hpos hy'
      rw [hchain]
      calc d (inter A T) (inter A (insert y T)) + d (inter A (insert y T)) (inter A T')
          ≤ (r : ℕ∞) + ((r * halvings m : ℕ) : ℕ∞) := add_le_add hstep hcost
        _ ≤ ((r * halvings n : ℕ) : ℕ∞) := by
          have h1 : r * (halvings m + 1) ≤ r * halvings n := Nat.mul_le_mul_left r hPmn
          have h2 : r * (halvings m + 1) = r * halvings m + r := by ring
          have h3 : r + r * halvings m ≤ r * halvings n := by omega
          exact_mod_cast h3

/-- **Corollary 5.5, from part A at level `1/2`.** Under the hypotheses of Theorem A with `r ≥ 1` and a `W`
exported by `export_half`, `D = sumInter A W` is a finite sum of finite nonempty intersections of members with
`d(D, A x) ≤ 2r - 1` and `d(A x, D) ≤ r (1 + ⌊log₂ 2r⌋)`. -/
theorem partB_half [DecidableEq ι] (A : ι → Submodule R M) (W : Submodule R M) (r : ℕ) (hr1 : 1 ≤ r)
    (hA : ∀ x y, d (A x) (A y) ≤ r) (hWA : ∀ x, d W (A x) ≤ ((2 * r - 1 : ℕ) : ℕ∞))
    (hAW : ∀ x, d (A x) W ≤ ((2 * r : ℕ) : ℕ∞)) (hdesc : DescentHalf A W (2 * r)) :
    (∃ F : Finset (Finset ι), (Nonempty ι → F.Nonempty) ∧ (∀ T ∈ F, T.Nonempty ∧ inter A T ≤ W) ∧
        sumInter A W = ⨆ T ∈ F, inter A T) ∧
      (∀ x, d (sumInter A W) (A x) ≤ ((2 * r - 1 : ℕ) : ℕ∞)) ∧
      (∀ x, d (A x) (sumInter A W) ≤ ((r * (1 + Nat.log 2 (2 * r)) : ℕ) : ℕ∞)) := by
  have hcost : ∀ x, ∃ T : Finset ι, x ∈ T ∧ inter A T ≤ W ∧
      d (A x) (inter A T) ≤ ((r * (1 + Nat.log 2 (2 * r)) : ℕ) : ℕ∞) := by
    intro x
    have hfin : d (A x) W ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hAW x)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
    have hnB : n ≤ 2 * r := by
      have := hAW x
      rw [← hn] at this
      exact_mod_cast this
    obtain ⟨T', hsub, hT'W, hc⟩ := descent_half hA hdesc n x {x} (Finset.mem_singleton_self x)
      (by rw [inter_singleton]; exact hn.symm) hnB
    refine ⟨T', hsub (Finset.mem_singleton_self x), hT'W, ?_⟩
    rw [inter_singleton] at hc
    refine hc.trans ?_
    have : r * halvings n ≤ r * (1 + Nat.log 2 (2 * r)) := by
      rw [← halvings_two_mul hr1]; exact Nat.mul_le_mul_left r (halvings_mono hnB)
    exact_mod_cast this
  refine ⟨?_, fun x => (d_mono_left (sumInter_le A W)).trans (hWA x), fun x => ?_⟩
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨x⟩⟩
    · refine ⟨∅, fun h => (not_isEmpty_of_nonempty ι hι).elim, fun T hT => by simp at hT,
        le_antisymm (iSup₂_le fun T hT => ?_) (iSup₂_le fun T hT => ?_)⟩
      · obtain ⟨y, -⟩ := hT.1
        exact isEmptyElim y
      · simp at hT
    · obtain ⟨T, hxT, hTW, hc⟩ := hcost x
      have hel : Eligible A W T := ⟨⟨x, hxT⟩, hTW⟩
      have hb : d W (inter A T) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (d_triangle W (A x) _)
        exact WithTop.add_ne_top.mpr ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hWA x),
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) hc⟩
      obtain ⟨F, hTF, hF, hD⟩ := sumInter_eq_finite hel hb
      exact ⟨F, fun _ => ⟨T, hTF⟩, hF, hD⟩
  · obtain ⟨T, hxT, hTW, hc⟩ := hcost x
    exact (d_anti_right (le_sumInter ⟨⟨x, hxT⟩, hTW⟩)).trans hc

end HalfDescent

section Corollary55

/-- **Corollary 5.5 of the joint paper, lattice form.** Modules over any ring (lengths), any group acting by
automorphisms of the lattice of submodules (linear or semilinear actions), any nonempty invariant family with
`ℓ(A x / (A x ∩ A y)) ≤ r`. There is a fixed finite sum `D` of finite nonempty intersections of members with
`ℓ(D / (D ∩ A x)) ≤ 2r - 1`, `ℓ(A x / (A x ∩ D)) ≤ r (1 + ⌊log₂ 2r⌋)`, hence
`δ(D, A x) ≤ 2r - 1 + r (1 + ⌊log₂ 2r⌋)` for every `x`. (`Nat.log 2 n = ⌊log₂ n⌋`; for `r = 0` all bounds are `0`.) -/
theorem si_total_upper_lattice {R M G X : Type*} [Ring R] [AddCommGroup M] [Module R M] [Group G] [Nonempty X]
    (ρ : G →* (Submodule R M ≃o Submodule R M)) (A : X → Submodule R M)
    (hA : ∀ g x, ∃ y, ρ g (A x) = A y) (r : ℕ)
    (hr : ∀ x y, Module.length R (A x ⧸ (A y).submoduleOf (A x)) ≤ r) :
    ∃ (S : Finset (Finset X)) (W : Submodule R M),
      S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧ W = (⨆ s ∈ S, ⨅ x ∈ s, A x) ∧ (∀ g, ρ g W = W) ∧
      ∀ x, Module.length R (W ⧸ (A x).submoduleOf W) ≤ ((2 * r - 1 : ℕ) : ℕ∞) ∧
        Module.length R (A x ⧸ W.submoduleOf (A x)) ≤ ((r * (1 + Nat.log 2 (2 * r)) : ℕ) : ℕ∞) ∧
        Module.length R (W ⧸ (A x).submoduleOf W) + Module.length R (A x ⧸ W.submoduleOf (A x)) ≤
          ((2 * r - 1 + r * (1 + Nat.log 2 (2 * r)) : ℕ) : ℕ∞) := by
  classical
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · subst hr0
    obtain ⟨S, W, hS, hS', hW, hinv, hb⟩ := KPFullFinal.kp_family_finite_form_lattice ρ A hA 0 hr
    refine ⟨S, W, hS, hS', hW, hinv, fun x => ?_⟩
    have h1 := (hb x).1
    have h2 := (hb x).2
    simp only [zero_mul, Nat.cast_zero, nonpos_iff_eq_zero] at h1 h2
    rw [h1, h2]
    exact ⟨zero_le, zero_le, by simp⟩
  obtain ⟨W, hW, hb, s, wt, t, τ, hw0, hw1, -, ht, htτ, h1⟩ := export_half ρ A hA r hr1 hr
  have htτ' : (t - 1 / 2) * ((2 * r : ℕ) : ℝ) + τ < 1 / 2 := by push_cast; exact htτ
  have hdesc := descentHalf_of_first_order s wt hw0 hw1 t τ ht htτ' h1
  obtain ⟨⟨F, hFne, hF, hD⟩, hb1, hb2⟩ :=
    partB_half A W r hr1 hr (fun x => (hb x).1) (fun x => (hb x).2) hdesc
  refine ⟨F, KPFull.PartB.sumInter A W, hFne inferInstance, fun T hT => (hF T hT).1, hD,
    KPFull.PartB.sumInter_fixed_of_lattice_group ρ A W hA hW, fun x => ⟨hb1 x, hb2 x, ?_⟩⟩
  calc _ ≤ ((2 * r - 1 : ℕ) : ℕ∞) + ((r * (1 + Nat.log 2 (2 * r)) : ℕ) : ℕ∞) := add_le_add (hb1 x) (hb2 x)
    _ = _ := by push_cast; rfl

/-- **Corollary 5.5 of the joint paper, canonical form (vector spaces).** Any nonempty family of subspaces of a
vector space of any dimension over a division ring with `dim A_x / (A_x ∩ A_y) ≤ r`. There is a finite sum `W` of
finite nonempty intersections of members, fixed by EVERY order automorphism of the lattice of subspaces that permutes
the members (the group `H` of the paper), with `dim W / (W ∩ A_x) ≤ 2r - 1`,
`dim A_x / (A_x ∩ W) ≤ r (1 + ⌊log₂ 2r⌋)`, and so `δ(W, A_x) ≤ 2r - 1 + r (1 + ⌊log₂ 2r⌋)`. -/
theorem si_total_upper_canonical {K V X : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Nonempty X]
    (A : X → Submodule K V) (r : ℕ)
    (hr : ∀ x y : X, Module.rank K (A x ⧸ (A y).submoduleOf (A x)) ≤ r) :
    ∃ (S : Finset (Finset X)) (W : Submodule K V),
      S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧ W = (⨆ s ∈ S, ⨅ x ∈ s, A x) ∧
      (∀ φ : Submodule K V ≃o Submodule K V,
        (∀ x, ∃ y, φ (A x) = A y) → (∀ y, ∃ x, φ (A x) = A y) → φ W = W) ∧
      ∀ x : X, Module.rank K (W ⧸ (A x).submoduleOf W) ≤ (2 * r - 1 : ℕ) ∧
        Module.rank K (A x ⧸ W.submoduleOf (A x)) ≤ (r * (1 + Nat.log 2 (2 * r)) : ℕ) ∧
        Module.rank K (W ⧸ (A x).submoduleOf W) + Module.rank K (A x ⧸ W.submoduleOf (A x)) ≤
          (2 * r - 1 + r * (1 + Nat.log 2 (2 * r)) : ℕ) := by
  have hr' : ∀ x y, Module.length K (A x ⧸ (A y).submoduleOf (A x)) ≤ r := fun x y =>
    (KPFull.PartB.d_le_iff_rank _ _ r).mpr (hr x y)
  obtain ⟨S, W, hS, hS', hW, hinv, hb⟩ := si_total_upper_lattice (KPFullFinal.permGroup A).subtype A
    (fun g x => (KPFullFinal.mem_permGroup.mp g.2).1 x) r hr'
  refine ⟨S, W, hS, hS', hW, fun φ hφ1 hφ2 => hinv ⟨φ, KPFullFinal.mem_permGroup.mpr ⟨hφ1, hφ2⟩⟩, fun x => ?_⟩
  obtain ⟨h1, h2, -⟩ := hb x
  have h1' := (KPFull.PartB.d_le_iff_rank _ _ _).mp h1
  have h2' := (KPFull.PartB.d_le_iff_rank _ _ _).mp h2
  refine ⟨h1', h2', ?_⟩
  rw [Nat.cast_add]
  exact add_le_add h1' h2'

/-- **Corollary 5.5 of the joint paper, group form (vector spaces, linear actions)**, in the notation of S2'
(`Challenge/StatementFull.lean`): any group `G`, any `G`-set `X`, any equivariant family. -/
theorem si_total_upper {K V G X : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [Group G] [MulAction G X] [Nonempty X] (ρ : G →* (V ≃ₗ[K] V)) (A : X → Submodule K V)
    (hA : ∀ (g : G) (x : X), A (g • x) = (A x).map (ρ g : V →ₗ[K] V)) (r : ℕ)
    (hr : ∀ x y : X, Module.rank K (A x ⧸ (A y).submoduleOf (A x)) ≤ r) :
    ∃ (S : Finset (Finset X)) (W : Submodule K V),
      S.Nonempty ∧ (∀ s ∈ S, s.Nonempty) ∧ W = (⨆ s ∈ S, ⨅ x ∈ s, A x) ∧
      (∀ g : G, W.map (ρ g : V →ₗ[K] V) = W) ∧
      ∀ x : X, Module.rank K (W ⧸ (A x).submoduleOf W) ≤ (2 * r - 1 : ℕ) ∧
        Module.rank K (A x ⧸ W.submoduleOf (A x)) ≤ (r * (1 + Nat.log 2 (2 * r)) : ℕ) ∧
        Module.rank K (W ⧸ (A x).submoduleOf W) + Module.rank K (A x ⧸ W.submoduleOf (A x)) ≤
          (2 * r - 1 + r * (1 + Nat.log 2 (2 * r)) : ℕ) := by
  have hr' : ∀ x y, Module.length K (A x ⧸ (A y).submoduleOf (A x)) ≤ r := fun x y =>
    (KPFull.PartB.d_le_iff_rank _ _ r).mpr (hr x y)
  have hA' : ∀ g x, ∃ y, KPFamilies.linearAct ρ g (A x) = A y := fun g x => ⟨g • x, (hA g x).symm⟩
  obtain ⟨S, W, hS, hS', hW, hinv, hb⟩ := si_total_upper_lattice (KPFamilies.linearAct ρ) A hA' r hr'
  refine ⟨S, W, hS, hS', hW, fun g => hinv g, fun x => ?_⟩
  obtain ⟨h1, h2, -⟩ := hb x
  have h1' := (KPFull.PartB.d_le_iff_rank _ _ _).mp h1
  have h2' := (KPFull.PartB.d_le_iff_rank _ _ _).mp h2
  refine ⟨h1', h2', ?_⟩
  rw [Nat.cast_add]
  exact add_le_add h1' h2'

/-- `Nat.log 2 n` is `⌊log₂ n⌋` (real logarithm), so the bound of Corollary 5.5 is the printed one. -/
theorem natLog_two_eq_floor_logb (n : ℕ) : (Nat.log 2 n : ℤ) = ⌊Real.logb 2 n⌋ := by
  have := Real.floor_logb_natCast (b := 2) (Nat.cast_nonneg (α := ℝ) n)
  rw [Int.log_natCast] at this
  exact_mod_cast this.symm

end Corollary55

end KPFull.SIUpperBounds
