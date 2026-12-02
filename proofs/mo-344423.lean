import OMAStatements.S_mo_344423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344423.main := by
  intro n hn p γ hp hγ
  constructor
  · rintro ⟨lower, upper, hl, hlu, H⟩
    by_contra hne
    have he : p - 2 + γ ≠ 0 := fun h => hne (by linarith)
    set e := p - 2 + γ with hedef
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hp1 : 1 ≤ p - 1 := by linarith
    set T : ℝ := lower / (2 * (p - 1)) with hT
    have hTpos : 0 < T := by positivity
    set c : ℝ := T ^ e⁻¹ with hc
    have hcpos : 0 < c := Real.rpow_pos_of_pos hTpos _
    have hce : c ^ e = T := Real.rpow_inv_rpow hTpos.le he
    have hy : ‖c • e0‖ = c := by rw [norm_smul, he0, Real.norm_of_nonneg hcpos.le]; ring
    have := (H (c • e0) (by intro h0; rw [h0] at hy; simp at hy; linarith) (c • e0)).1
    unfold OMA.S_mo_344423.weightedForm at this
    rw [hy] at this
    have hin : inner ℝ (c • e0) (c • e0) = c ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hy]
    rw [hin, ← hedef, hce] at this
    have h2 : (c ^ 2 / c) ^ 2 = c ^ 2 := by field_simp
    rw [h2] at this
    have h3 : lower * c ^ 2 ≤ T * (p - 1) * c ^ 2 := by nlinarith
    have h4 : T * (p - 1) = lower / 2 := by rw [hT]; field_simp
    rw [h4] at h3
    have : 0 < c ^ 2 := by positivity
    nlinarith
  · intro hγe
    refine ⟨1, p - 1, one_pos, by linarith, ?_⟩
    intro y hy z
    have e0 : p - 2 + γ = 0 := by linarith
    unfold OMA.S_mo_344423.weightedForm
    rw [e0, Real.rpow_zero, one_mul]
    have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hcs : (inner ℝ y z / ‖y‖) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have := abs_real_inner_le_norm y z
      have h5 : (inner ℝ y z) ^ 2 ≤ (‖y‖ * ‖z‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith
    have hnn : 0 ≤ (inner ℝ y z / ‖y‖) ^ 2 := sq_nonneg _
    constructor
    · nlinarith
    · nlinarith
