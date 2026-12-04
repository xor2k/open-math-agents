import OMAStatements.S_mo_416078

open OMA.S_mo_416078

namespace OMA416078Aux

noncomputable def wc : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ (ℤ →₀ ℂ)) :=
  Finsupp.lsum ℂ fun i : ℤ =>
    (Finsupp.lsingle i).comp (Finsupp.lsingle i)

lemma wc_single (i : ℤ) (c : ℂ) :
    wc (Finsupp.single i c) = Finsupp.single i (Finsupp.single i c) := by
  simp [wc]

lemma wc_apply (v : ℤ →₀ ℂ) (i : ℤ) :
    wc v i = Finsupp.single i (v i) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [map_add, hv, hw, Finsupp.single_add]
  | single j c =>
    by_cases h : i = j
    · subst j
      simp [wc_single]
    · simp [wc_single, h]

noncomputable def allWeights : Weights (ℤ →₀ ℂ) where
  comp := wc
  total v := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
      rw [map_add, Finsupp.sum_add_index, hv, hw] <;> simp
    | single i c => simp [wc_single, Finsupp.sum_single_index]
  proj v i j := by
    rw [wc_apply v i, wc_single, Finsupp.single_apply]
    simp only [eq_comm]

noncomputable def functional : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun _ : ℤ => LinearMap.id

lemma functional_single (i : ℤ) : functional (Finsupp.single i 1) = 1 := by
  simp [functional]

lemma act_single (t : ℂˣ) (i : ℤ) :
    act allWeights t (Finsupp.single i 1) =
      (t : ℂ) ^ i • Finsupp.single i 1 := by
  simp [act, allWeights, wc_single, Finsupp.sum_single_index]

lemma act_component {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : Weights V) (t : ℂˣ) (v : V) (i : ℤ) :
    act D t (D.comp v i) = (t : ℂ) ^ i • D.comp v i := by
  have h : D.comp (D.comp v i) = Finsupp.single i (D.comp v i) := by
    ext j
    rw [D.proj, Finsupp.single_apply]
    simp only [eq_comm]
  simp [act, h, Finsupp.sum_single_index]

lemma pow_ne_one (m : ℤ) (hm : m ≠ 0) : (2 : ℂ) ^ m ≠ 1 := by
  intro h
  have hr : (2 : ℝ) ^ m = 1 := by
    apply Complex.ofReal_injective
    simpa using h
  have hi : StrictMono (fun z : ℤ => (2 : ℝ) ^ z) :=
    zpow_right_strictMono₀ (by norm_num)
  exact hm (hi.injective (hr.trans (zpow_zero (2 : ℝ)).symm))

end OMA416078Aux

open OMA416078Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416078.main) := by
  classical
  intro h
  obtain ⟨E, hinv⟩ := h (ℤ →₀ ℂ) allWeights
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ((E.comp functional).support.image Neg.neg)
  have hz (i : ℤ) (hi : i ∈ (E.comp functional).support) :
      E.comp functional i (Finsupp.single k 1) = 0 := by
    have hik : k + i ≠ 0 := by
      intro hz
      apply hk
      exact Finset.mem_image.mpr ⟨i, hi, by omega⟩
    have hin := hinv t (E.comp functional i) (Finsupp.single k 1)
    rw [act_component, act_single] at hin
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul] at hin
    change (2 : ℂ) ^ k * ((2 : ℂ) ^ i *
      E.comp functional i (Finsupp.single k 1)) =
      E.comp functional i (Finsupp.single k 1) at hin
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)] at hin
    exact (mul_eq_zero.mp (show ((2 : ℂ) ^ (k + i) - 1) *
      E.comp functional i (Finsupp.single k 1) = 0 by rw [sub_mul, one_mul, hin, sub_self])).resolve_left
        (sub_ne_zero.mpr (pow_ne_one _ hik))
  have hs := congrArg (fun g : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ => g (Finsupp.single k 1))
    (E.total functional)
  change ((E.comp functional).sum (fun _ w => w)) (Finsupp.single k 1) = _ at hs
  rw [Finsupp.sum, LinearMap.sum_apply, functional_single] at hs
  have hsum : ∑ i ∈ (E.comp functional).support,
      E.comp functional i (Finsupp.single k 1) = 0 :=
    Finset.sum_eq_zero hz
  rw [hsum] at hs
  exact zero_ne_one hs
