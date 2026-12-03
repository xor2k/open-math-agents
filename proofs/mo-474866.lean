import OMAStatements.S_mo_474866

namespace OMA_mo_474866

open Matrix OMA.S_mo_474866
open scoped Matrix.Norms.Operator

private def zeroCoeff (n : ℕ) : Coeff n :=
  ⟨0, by simp⟩

private def scale {n : ℕ} (r : ℝ) (a : Coeff n) : Coeff n :=
  ⟨r • a.val, fun i j => by simp only [Matrix.smul_apply, a.property i j]⟩

@[simp] private lemma lower_zeroCoeff (n : ℕ) : lower (zeroCoeff n) = 0 := by
  simp [lower, zeroCoeff]

@[simp] private lemma upper_zeroCoeff (n : ℕ) : upper (zeroCoeff n) = 0 := by
  simp [upper, zeroCoeff]

private lemma lower_scale {n : ℕ} (r : ℝ) (a : Coeff n) :
    lower (scale r a) = r • lower a := by
  simp [lower, scale, fromBlocks_smul]

private lemma upper_scale {n : ℕ} (r : ℝ) (b : Coeff n) :
    upper (scale r b) = r • upper b := by
  simp [upper, scale, fromBlocks_smul, smul_neg]

private lemma exp_inv_natCast_pow {n m : ℕ} (hm : 0 < (m : ℝ)) (h : ℝ) (X : Big n) :
    NormedSpace.exp (h • ((m : ℝ)⁻¹ • X)) ^ m = NormedSpace.exp (h • X) := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm (m : ℝ) h,
    smul_smul (m : ℝ), mul_inv_cancel₀ hm.ne', one_smul]

private lemma norm_inv_natCast_smul_lt {n m : ℕ} (hm : 0 < (m : ℝ)) (X : Big n)
    {ε : ℝ} (hX : ‖X‖ / ε < m) (hε : 0 < ε) :
    ‖(m : ℝ)⁻¹ • X‖ < ε := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hm.le),
    ← div_eq_inv_mul]
  exact (div_lt_iff₀ hm).2 (by simpa [mul_comm] using (div_lt_iff₀ hε).1 hX)

private lemma word_append {n : ℕ} (h : ℝ) (L K : List (Pair n)) :
    word h (L ++ K) = word h L * word h K := by
  simp [word, List.prod_append]

/-- Subdivide the lower and upper factors separately, preserving their order. -/
private lemma refine_pair {n : ℕ} (h : ℝ) (p : Pair n) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : List (Pair n), word h K = word h [p] ∧
      ∀ q ∈ K, ‖lower q.1‖ < ε ∧ ‖upper q.2‖ < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max ‖lower p.1‖ ‖upper p.2‖ / ε)
  have hm_pos : 0 < (m : ℝ) :=
    (div_nonneg ((norm_nonneg _).trans (le_max_left _ _)) hε.le).trans_lt hm
  let a := scale (m : ℝ)⁻¹ p.1
  let b := scale (m : ℝ)⁻¹ p.2
  have ha : ‖lower a‖ < ε := by
    rw [lower_scale]
    exact norm_inv_natCast_smul_lt hm_pos _
      ((div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans_lt hm) hε
  have hb : ‖upper b‖ < ε := by
    rw [upper_scale]
    exact norm_inv_natCast_smul_lt hm_pos _
      ((div_le_div_of_nonneg_right (le_max_right _ _) hε.le).trans_lt hm) hε
  refine ⟨List.replicate m (a, zeroCoeff n) ++ List.replicate m (zeroCoeff n, b), ?_, ?_⟩
  · rw [word_append]
    simp only [word, List.map_replicate, List.prod_replicate,
      lower_zeroCoeff, upper_zeroCoeff, smul_zero, NormedSpace.exp_zero, mul_one, one_mul,
      a, b, lower_scale, upper_scale, exp_inv_natCast_pow hm_pos,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [List.eq_of_mem_replicate hq]
      exact ⟨ha, by simpa using hε⟩
    · rw [List.eq_of_mem_replicate hq]
      exact ⟨by simpa using hε, hb⟩

private lemma refine_word {n : ℕ} (h : ℝ) (L : List (Pair n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : List (Pair n), word h K = word h L ∧
      ∀ q ∈ K, ‖lower q.1‖ < ε ∧ ‖upper q.2‖ < ε := by
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p L ih =>
    obtain ⟨P, hP, hPsmall⟩ := refine_pair h p hε
    obtain ⟨K, hK, hKsmall⟩ := ih
    refine ⟨P ++ K, ?_, ?_⟩
    · rw [word_append, hP, hK, ← word_append]
      rfl
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hPsmall q hq
      · exact hKsmall q hq

end OMA_mo_474866

theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h hC hM L hf ε hε
  rw [← hf]
  exact OMA_mo_474866.refine_word h L hε
