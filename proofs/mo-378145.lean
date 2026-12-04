import OMAStatements.S_mo_378145

open OMA.S_mo_378145

theorem OMA.solution : type_of% @OMA.S_mo_378145.main := by
  intro h
  have hx : ((1, 1) : ℝ × ℝ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    constructor <;> norm_num
  have hy : ((1, 7) : ℝ × ℝ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    constructor <;> norm_num
  have hmid := h.2 hx hy
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  change
    ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1) *
        Real.log (1 + ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 7)) ≤
      (1 / 2 : ℝ) * (1 * Real.log (1 + 1)) +
        (1 / 2 : ℝ) * (1 * Real.log (1 + 7)) at hmid
  norm_num at hmid
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h45 : Real.log 4 < Real.log 5 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith
