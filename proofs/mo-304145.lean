import OMAStatements.S_mo_304145

open OMA.S_mo_304145
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s _ _
  have hp0 : (2 : ENNReal) ≠ 0 := by norm_num
  have hpt : (2 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hnot (c : ℝ) (hc : c ≠ 0) :
      ¬ MemLp (fun _ : ℝ => c) 2 volume := by
    rw [memLp_const_iff hp0 hpt, Real.volume_univ]
    simp [hc]
  have hzero (c x : ℝ) : fracConst c s x = 0 := by
    have hc : 2 * c - c - c = 0 := by ring
    simp only [fracConst, hc, zero_div, integral_zero]
  have hintegrable : Integrable (fun _ : ℝ => (0 : ℝ)) volume :=
    integrable_zero ℝ ℝ volume
  refine ⟨hnot 1 (by norm_num), hnot 2 (by norm_num), ?_, ?_, ?_⟩
  · simpa only [hzero, zero_mul] using hintegrable
  · simpa only [hzero, zero_mul] using hintegrable
  · simp only [hzero, zero_mul]
