import OMAStatements.S_mo_368357

/-!
Source: https://mathoverflow.net/questions/368357
Credit: @Kay0k1

Local order-four quotient of the disk, on the positive real ray x = t².
The potential -log(1-sqrt(x)) pulls back under z = w⁴ to the disk
potential -log(1-|w|²). Prove uniform boundedness near zero, the exact
coordinate derivative and its unboundedness. This is a local conical
model, not an intrinsic gradient estimate or a global example on the
semiample canonical model of the question.
-/

open OMA.S_mo_368357

theorem OMA.solution : type_of% @OMA.S_mo_368357.main := by
  let φ := fun x : ℝ => -Real.log (1 - Real.sqrt x)
  have h (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
      0 ≤ φ (t^2) ∧ φ (t^2) ≤ Real.log 2 ∧
      HasDerivAt φ (1 / (2*t*(1-t))) (t^2) := by
    have hu : 0 < 1-t := by linarith
    have he : φ (t^2) = -Real.log (1-t) := by
      simp [φ,Real.sqrt_sq ht.le]
    rw [he]
    refine ⟨neg_nonneg.mpr (Real.log_nonpos hu.le (by linarith)), ?_, ?_⟩
    · rw [← Real.log_inv]
      exact Real.log_le_log (by positivity) ((inv_le_iff_one_le_mul₀ hu).mpr (by linarith))
    · have hs := Real.hasDerivAt_sqrt (show t^2 ≠ 0 by positivity)
      rw [Real.sqrt_sq ht.le] at hs
      have hl := ((hs.const_sub 1).log (by rw [Real.sqrt_sq ht.le]; exact hu.ne')).neg
      have heq : -(-(1 / (2*t)) / (1 - Real.sqrt (t^2))) = 1 / (2*t*(1-t)) := by
        rw [Real.sqrt_sq ht.le]
        field_simp
      rw [heq] at hl
      exact hl
  refine ⟨h,?_⟩
  intro B δ hB hδ
  let t := min (min (δ/2) (1/2)) (1/(4*B))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hd : t ≤ δ/2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hb : t * (4*B) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4*B)).mp (min_le_right _ _)
  change ∃ x : ℝ, 0 < x ∧ x < δ ∧ B < deriv φ x
  refine ⟨t^2,by positivity,by nlinarith,?_⟩
  have hu : 0 < 1-t := by linarith
  rw [(h t ht ht').2.2.deriv,lt_div_iff₀ (by positivity)]
  nlinarith [show 0 < B*t^2 by positivity]
