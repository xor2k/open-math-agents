import OMAStatements.S_mo_203891

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t hs ht ht0
  let A : ℝ := ‖s‖ ^ 2
  let B : ℝ := ‖t‖ ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 < B := pow_pos (norm_pos_iff.mpr ht0) 2
  have hA1 : A ≤ 1 := by
    simpa [A] using pow_le_pow_left₀ (norm_nonneg s) hs 2
  have hB1 : B ≤ 1 := by
    simpa [B] using pow_le_pow_left₀ (norm_nonneg t) ht 2
  have hminor : s ^ 2 - s * (2 * s) = -(s ^ 2) := by ring
  have hstretch : S_mo_203891.stretch (fun w => w ^ 2) (fun _ => t) id s =
      (1 + A) ^ 2 * (‖t * (2 * s)‖ ^ 2 + A ^ 2 + B) / (A ^ 2 + B + A) ^ 2 := by
    simp [S_mo_203891.stretch, hminor, A, B]
  rw [hstretch, le_div_iff₀ (by positivity)]
  have hdenom : (A ^ 2 + B + A) ^ 2 ≤ 9 * (A ^ 2 + B) := by
    calc
      (A ^ 2 + B + A) ^ 2 ≤ (2 * A + B) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [mul_nonneg hA (sub_nonneg.mpr hA1)]
      _ ≤ 8 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (2 * A - B)]
      _ ≤ 9 * (A ^ 2 + B) := by
        nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hB1), sq_nonneg A]
  have hsource : 1 ≤ (1 + A) ^ 2 := by nlinarith [sq_nonneg A]
  have hnum : A ^ 2 + B ≤ (1 + A) ^ 2 * (‖t * (2 * s)‖ ^ 2 + A ^ 2 + B) := by
    calc
      A ^ 2 + B ≤ (1 + A) ^ 2 * (A ^ 2 + B) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsource (by positivity : 0 ≤ A ^ 2 + B)
      _ ≤ (1 + A) ^ 2 * (‖t * (2 * s)‖ ^ 2 + A ^ 2 + B) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith [sq_nonneg ‖t * (2 * s)‖]
  linarith [hdenom, hnum]
