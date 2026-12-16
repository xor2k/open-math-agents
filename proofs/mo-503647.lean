import OMAStatements.S_mo_503647

open OMA.S_mo_503647

namespace OMA.S_mo_503647.Proof

private lemma periodC_ne_zero : periodC ≠ 0 := by
  unfold periodC
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma circleParam_one : circleParam 1 = 1 := by
  unfold circleParam periodC
  simp [Complex.exp_two_pi_mul_I]

private lemma circleParam_zero : circleParam 0 = 1 := by
  unfold circleParam
  simp

private lemma meromorphicOrderAt_value (s : DiscSection) :
    meromorphicOrderAt s.value 0 = (s.exponent : WithTop ℤ) := by
  have hexp : AnalyticAt ℂ (fun z => Complex.exp (s.logUnit z)) 0 := s.analytic.cexp
  have hf : MeromorphicAt s.value 0 := by
    unfold DiscSection.value
    exact ((MeromorphicAt.id 0).zpow s.exponent).mul hexp.meromorphicAt
  rw [meromorphicOrderAt_eq_int_iff hf]
  refine ⟨fun z => Complex.exp (s.logUnit z), hexp, Complex.exp_ne_zero _, ?_⟩
  filter_upwards with z
  simp [DiscSection.value]

private lemma winding_eq_exponent (s : DiscSection) (b : BoundaryLog)
    (h : ∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) :
    winding b = s.exponent := by
  let g : ℝ → ℂ := fun t => (s.exponent : ℂ) * ((t : ℂ) * periodC) + s.logUnit (circleParam t)
  have hcircle_cont : Continuous circleParam := by
    unfold circleParam
    fun_prop
  have hg_cont : Continuous g := by
    unfold g
    exact Continuous.add (by fun_prop) (s.cont.comp hcircle_cont)
  have hg_exp : ∀ t : ℝ, Complex.exp (g t) = s.value (circleParam t) := by
    intro t
    dsimp [g, DiscSection.value]
    rw [Complex.exp_add, Complex.exp_int_mul]
    rfl
  have h0 : Complex.exp (b.path 0) = Complex.exp (g 0) := by
    rw [h 0, hg_exp 0]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0
  let g' : ℝ → ℂ := fun t => g t + (k : ℂ) * periodC
  have hg'_cont : Continuous g' := hg_cont.add continuous_const
  have hg'_exp : ∀ t : ℝ, Complex.exp (g' t) = Complex.exp (b.path t) := by
    intro t
    dsimp [g', periodC]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hg_exp t, h t]
  have hpath_eq : b.path = g' := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq b.cont hg'_cont ?_ 0 ?_
    · ext t
      exact (hg'_exp t).symm
    · simpa [g', periodC] using hk
  have hw : b.path 1 = b.path 0 + (winding b : ℂ) * periodC := by
    exact Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp b.closedExp)
  have hdiff : b.path 1 - b.path 0 = (s.exponent : ℂ) * periodC := by
    rw [hpath_eq]
    dsimp [g', g]
    rw [circleParam_one, circleParam_zero]
    simp
  have hmul : (winding b : ℂ) * periodC = (s.exponent : ℂ) * periodC := by
    linear_combination -hw + hdiff
  have hcast : (winding b : ℂ) = (s.exponent : ℂ) :=
    mul_right_cancel₀ periodC_ne_zero hmul
  exact Int.cast_injective hcast

private lemma part1 (s : DiscSection) (b : BoundaryLog)
    (h : ∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) :
    meromorphicOrderAt s.value 0 = (winding b : WithTop ℤ) := by
  rw [meromorphicOrderAt_value, winding_eq_exponent s b h]

end OMA.S_mo_503647.Proof

theorem OMA.solution : type_of% @OMA.S_mo_503647.main := by
  refine ⟨OMA.S_mo_503647.Proof.part1, ?_⟩
  intro I F _ ν s b h
  have hdeg : degree s = obstruction b (curveChain ν) := by
    unfold degree obstruction curveChain
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [OMA.S_mo_503647.Proof.part1 (s i) (b (ν i)) (h i)]
    simp [FreeAbelianGroup.lift_apply_of]
  refine ⟨hdeg, ?_⟩
  intro B hB hne k hk hmem
  have hzero : obstruction b (k • curveChain ν) = 0 := hB _ hmem
  rw [map_zsmul, ← hdeg, smul_eq_mul] at hzero
  exact (mul_ne_zero hk hne) hzero
