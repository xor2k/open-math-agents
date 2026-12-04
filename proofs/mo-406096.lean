import OMAStatements.S_mo_406096
open OMA.S_mo_406096

theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hp1 : 0 < p + 1 := by linarith
  have hratio : 0 ≤ p / (p + 1) := div_nonneg hp.le hp1.le
  have hab : 1 + p⁻¹ ≤ abundance p k := by
    unfold abundance
    have hsum :
        (∑ j ∈ Finset.range 2, (p⁻¹)^j) ≤
          ∑ j ∈ Finset.range (k + 1), (p⁻¹)^j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · apply Finset.range_mono
        omega
      · intro j _ _
        exact pow_nonneg (inv_nonneg.mpr hp.le) j
    simpa [Finset.sum_range_succ] using hsum
  have heq : (1 + p⁻¹) * (p / (p + 1)) = 1 := by
    field_simp [hp.ne', hp1.ne']
  have hbase : 1 ≤ abundance p k * (p / (p + 1)) := by
    exact heq.ge.trans (mul_le_mul_of_nonneg_right hab hratio)
  constructor
  · intro m n hmn
    unfold bound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hmn) (by positivity)
  · simp [bound]
