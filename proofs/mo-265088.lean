import OMAStatements.S_mo_265088
open OMA.S_mo_265088
open scoped ENNReal InnerProductSpace

namespace QuasiregularCounterexample

abbrev G := Equiv.Perm ℕ
abbrev K : Subgroup G := MulAction.stabilizer G (0 : ℕ)
abbrev X := G ⧸ K
noncomputable abbrev H := L2Cosets G K
noncomputable abbrev Op := H →L[ℂ] H

def coset (g : G) : X := QuotientGroup.mk g

def origin : X := coset 1

noncomputable abbrev e : H := baseVector G K

lemma coset_eq_iff (g h : G) : coset g = coset h ↔ g 0 = h 0 := by
  change (QuotientGroup.mk g : X) = QuotientGroup.mk h ↔ _
  rw [QuotientGroup.eq, MulAction.mem_stabilizer_iff]
  change g.symm (h 0) = 0 ↔ g 0 = h 0
  constructor
  · intro hm
    simpa using (congrArg g hm).symm
  · intro hm
    rw [← hm, Equiv.symm_apply_apply]

lemma smul_coset (g h : G) : g • coset h = coset (g * h) := rfl

lemma base_apply (x : X) : e x = if x = origin then (1 : ℂ) else 0 := by
  classical
  by_cases h : x = (QuotientGroup.mk (1 : G) : X) <;>
    simp [e, baseVector, origin, coset, lp.single_apply, h]

lemma base_fixed (k : G) (hk : k ∈ K) : quasiregular G K k e = e := by
  have hb : k • origin = origin := by
    change k • coset 1 = coset 1
    rw [smul_coset, mul_one, coset_eq_iff]
    exact MulAction.mem_stabilizer_iff.mp hk
  apply Subtype.ext
  funext x
  change e (k⁻¹ • x) = e x
  have hx : k⁻¹ • x = origin ↔ x = origin := by
    constructor
    · intro h
      calc
        x = k • (k⁻¹ • x) := (smul_inv_smul k x).symm
        _ = origin := by rw [h, hb]
    · intro h
      calc
        k⁻¹ • x = k⁻¹ • (k • origin) := by rw [h, hb]
        _ = origin := inv_smul_smul k origin
  simp only [base_apply, hx]

def enumeratedCoset (n : ℕ) : X := coset (Equiv.swap 0 (n + 1))

lemma enumeratedCoset_injective : Function.Injective enumeratedCoset := by
  intro m n h
  have h' := (coset_eq_iff _ _).mp h
  simpa [Equiv.swap_apply_left] using h'

noncomputable abbrev commutant : StarSubalgebra ℂ Op :=
  StarSubalgebra.centralizer ℂ (Set.range (quasiregular G K))

lemma commutant_base_fixed (S : Op) (hS : S ∈ commutant) (k : G) (hk : k ∈ K) :
    quasiregular G K k (S e) = S e := by
  have h := (StarSubalgebra.mem_centralizer_iff ℂ).mp hS
    (quasiregular G K k) ⟨k, rfl⟩
  have hh := DFunLike.congr_fun h.1 e
  change quasiregular G K k (S e) = S (quasiregular G K k e) at hh
  rwa [base_fixed k hk] at hh

lemma commutant_base_vanishes (S : Op) (hS : S ∈ commutant) (g : G)
    (hg : coset g ≠ origin) : (S e) (coset g) = 0 := by
  have hg0 : g 0 ≠ 0 := by
    intro h
    exact hg ((coset_eq_iff g 1).2 h)
  have heq (n : ℕ) : (S e) (enumeratedCoset n) = (S e) (coset g) := by
    let k : G := Equiv.swap (g 0) (n + 1)
    have hk : k ∈ K := by
      apply MulAction.mem_stabilizer_iff.mpr
      change Equiv.swap (g 0) (n + 1) 0 = 0
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hg0) (by omega)
    have hkg : k • coset g = enumeratedCoset n := by
      rw [smul_coset, enumeratedCoset, coset_eq_iff]
      change Equiv.swap (g 0) (n + 1) (g 0) = Equiv.swap 0 (n + 1) 0
      simp only [Equiv.swap_apply_left]
    have h := congrArg (fun f : H => f (k • coset g)) (commutant_base_fixed S hS k hk)
    change (S e) (k⁻¹ • (k • coset g)) = (S e) (k • coset g) at h
    rw [inv_smul_smul, hkg] at h
    exact h.symm
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hs := ((lp.memℓp (S e)).summable hp).comp_injective enumeratedCoset_injective
  have hc : Summable (fun _ : ℕ => ‖(S e) (coset g)‖ ^ (2 : ENNReal).toReal) := by
    change Summable (fun n : ℕ => ‖(S e) (enumeratedCoset n)‖ ^ (2 : ENNReal).toReal) at hs
    simpa only [heq] using hs
  have hz := tendsto_nhds_unique hc.tendsto_atTop_zero tendsto_const_nhds
  have htwo : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [htwo, Real.rpow_two] at hz
  exact norm_eq_zero.mp (by nlinarith)

lemma commutant_base_scalar (S : Op) (hS : S ∈ commutant) :
    S e = (S e) origin • e := by
  apply Subtype.ext
  funext x
  change (S e) x = (S e) origin * e x
  classical
  rw [base_apply]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    exact commutant_base_vanishes S hS g h

lemma inner_base (x : H) : ⟪e, x⟫_ℂ = x origin := by
  let := Classical.decEq X
  change ⟪lp.single 2 origin (1 : ℂ), x⟫_ℂ = x origin
  rw [lp.inner_single_left]
  simp

lemma inner_commutant (S : Op) (hS : S ∈ commutant) (x : H) :
    ⟪e, S x⟫_ℂ = (S e) origin * ⟪e, x⟫_ℂ := by
  have hs := commutant_base_scalar (star S) (star_mem hS)
  have hadj (y : H) : ⟪e, S y⟫_ℂ = star (((star S) e) origin) * ⟪e, y⟫_ℂ := by
    conv_lhs =>
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hs, inner_smul_left]
    rfl
  have hc := hadj e
  have he : ⟪e, e⟫_ℂ = 1 := by rw [inner_base, base_apply, if_pos rfl]
  rw [inner_base (S e), he, mul_one] at hc
  rw [hadj, ← hc]

noncomputable def projection : Op := InnerProductSpace.rankOne ℂ e e

lemma projection_apply (x : H) : projection x = ⟪e, x⟫_ℂ • e :=
  InnerProductSpace.rankOne_apply e e x

lemma projection_commutes (S : Op) (hS : S ∈ commutant) :
    S * projection = projection * S := by
  apply ContinuousLinearMap.ext
  intro x
  change S (projection x) = projection (S x)
  conv_lhs =>
    rw [projection_apply, map_smul, commutant_base_scalar S hS, smul_smul]
  rw [projection_apply, inner_commutant S hS x, mul_comm]

lemma projection_mem : projection ∈ vonNeumannAlgebra G K := by
  change projection ∈ StarSubalgebra.centralizer ℂ (commutant : Set Op)
  apply (StarSubalgebra.mem_centralizer_iff ℂ).2
  intro S hS
  have hS' : S ∈ commutant := hS
  exact ⟨projection_commutes S hS', projection_commutes (star S) (star_mem hS')⟩

end QuasiregularCounterexample

open QuasiregularCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265088.main) := by
  intro h
  let Q : Op := 1 - projection
  let T : Op := star Q * Q
  have hQ : Q ∈ vonNeumannAlgebra G K := sub_mem (one_mem _) projection_mem
  have hT : T ∈ vonNeumannAlgebra G K := mul_mem (star_mem hQ) hQ
  have hpos : T.IsPositive := by
    change (ContinuousLinearMap.adjoint Q ∘SL Q).IsPositive
    exact ContinuousLinearMap.isPositive_adjoint_comp_self Q
  have hQe : Q e = 0 := by
    change e - projection e = 0
    rw [projection_apply, inner_base, base_apply, if_pos rfl, one_smul, sub_self]
  have hstate : quasiregularState G K T = 0 := by
    change ⟪e, (star Q) (Q e)⟫_ℂ = 0
    rw [hQe, map_zero, inner_zero_right]
  have hz : T = 0 := h G K T hT hpos hstate
  have hQzero (v : H) : Q v = 0 := by
    have hv := DFunLike.congr_fun hz v
    change (star Q) (Q v) = 0 at hv
    have hinner : ⟪Q v, Q v⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hv, inner_zero_right]
    exact inner_self_eq_zero.mp hinner
  let x : X := enumeratedCoset 0
  have hx : x ≠ origin := by
    intro he
    have he' := (coset_eq_iff (Equiv.swap 0 (0 + 1)) 1).mp he
    simp [Equiv.swap_apply_left] at he'
  let := Classical.decEq X
  let v : H := lp.single 2 x (1 : ℂ)
  have hv : v origin = 0 := by
    change (lp.single 2 x (1 : ℂ) : H) origin = 0
    rw [lp.single_apply]
    simp [Ne.symm hx]
  have hval : v x = 1 := by
    change (lp.single 2 x (1 : ℂ) : H) x = 1
    rw [lp.single_apply, Pi.single_eq_same]
  have h := hQzero v
  change v - projection v = 0 at h
  rw [projection_apply, inner_base, hv, zero_smul, sub_zero] at h
  have hf := congrArg (fun y : H => y x) h
  change v x = 0 at hf
  rw [hval] at hf
  exact one_ne_zero hf
