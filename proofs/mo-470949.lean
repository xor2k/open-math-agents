import OMAStatements.S_mo_470949

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_470949.main := by
  intro α hα n
  let m : ℝ := max ((2 : ℝ) ^ (-α)) (((n : ℝ) / ((n : ℝ) + 1)) ^ α)
  have hm_lt : m < 1 := by
    refine max_lt ?_ ?_
    · rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
    · apply Real.rpow_lt_one
      · positivity
      · rw [div_lt_one (by positivity)]
        linarith
      · exact hα
  let c : Bool → ℝ := fun b => if b then 1 else (m + 1) / 2
  have hc_lt : c false < c true := by
    dsimp [c]
    linarith
  have hc_lower : ∀ b, (2 : ℝ) ^ (-α) ≤ c b := by
    intro b
    cases b
    · dsimp [c]
      have h2m : (2 : ℝ) ^ (-α) ≤ m := le_max_left _ _
      linarith
    · dsimp [c]
      have h2m : (2 : ℝ) ^ (-α) ≤ m := le_max_left _ _
      linarith
  have hc_upper : ∀ b, c b ≤ 1 := by
    intro b
    cases b <;> dsimp [c] <;> linarith
  let spectrum : (Fin n → Bool) → Fin n → ℝ :=
    fun bits i => c (bits i) * ((i.val : ℝ) + 1) ^ (-α)
  let sample : (Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ :=
    fun bits => Matrix.diagonal (spectrum bits)
  refine ⟨sample, spectrum, ?_, ?_⟩
  · intro b₁ b₂ h
    ext i
    have hii : sample b₁ i i = sample b₂ i i := by rw [h]
    simp only [sample, Matrix.diagonal_apply_eq, spectrum] at hii
    have hpos : (0 : ℝ) < ((i.val : ℝ) + 1) ^ (-α) := by positivity
    have hc_eq : c (b₁ i) = c (b₂ i) := mul_right_cancel₀ hpos.ne' hii
    cases h1 : b₁ i <;> cases h2 : b₂ i
    · rfl
    · rw [h1, h2] at hc_eq; linarith
    · rw [h1, h2] at hc_eq; linarith
    · rfl
  · intro bits
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Matrix.PosSemidef.diagonal fun i => ?_
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-α) := by positivity
      have hcpos : 0 ≤ c (bits i) := (h2pos.le).trans (hc_lower (bits i))
      positivity
    · intro i j hij
      dsimp [spectrum]
      have hij_nat : i.val + 1 ≤ j.val := hij
      have hj_lt : j.val < n := j.isLt
      have hi1_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
      have hj1_pos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
      have hratio : ((i.val : ℝ) + 1) / ((j.val : ℝ) + 1) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ hj1_pos (by positivity)]
        have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij_nat
        have h2 : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj_lt
        nlinarith
      have hrpow_le : (((i.val : ℝ) + 1) / ((j.val : ℝ) + 1)) ^ α ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ α := by
        exact Real.rpow_le_rpow (by positivity) hratio hα.le
      have hm_le : ((n : ℝ) / ((n : ℝ) + 1)) ^ α ≤ m := le_max_right _ _
      have hrpow_lt_c : (((i.val : ℝ) + 1) / ((j.val : ℝ) + 1)) ^ α < c (bits i) := by
        have hc_ge : (m + 1) / 2 ≤ c (bits i) := by
          cases bits i <;> dsimp [c] <;> linarith
        linarith
      have h_eq : ((j.val : ℝ) + 1) ^ (-α) =
          (((i.val : ℝ) + 1) / ((j.val : ℝ) + 1)) ^ α * ((i.val : ℝ) + 1) ^ (-α) := by
        rw [Real.div_rpow hi1_pos.le hj1_pos.le, Real.rpow_neg hi1_pos.le,
          Real.rpow_neg hj1_pos.le, div_mul_eq_mul_div, mul_inv_cancel₀ (Real.rpow_pos_of_pos hi1_pos α).ne',
          one_div]
      calc c (bits j) * ((j.val : ℝ) + 1) ^ (-α)
          ≤ 1 * ((j.val : ℝ) + 1) ^ (-α) := by
            gcongr
            exact hc_upper (bits j)
        _ = (((i.val : ℝ) + 1) / ((j.val : ℝ) + 1)) ^ α * ((i.val : ℝ) + 1) ^ (-α) := by
            rw [one_mul, h_eq]
        _ < c (bits i) * ((i.val : ℝ) + 1) ^ (-α) := by
            gcongr
    · exact Matrix.charpoly_diagonal (spectrum bits)
    · intro i
      dsimp [spectrum]
      have hpos : (0 : ℝ) ≤ ((i.val : ℝ) + 1) ^ (-α) := by positivity
      constructor
      · exact mul_le_mul_of_nonneg_right (hc_lower (bits i)) hpos
      · simpa using mul_le_mul_of_nonneg_right (hc_upper (bits i)) hpos
