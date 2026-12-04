import OMAStatements.S_mo_227711

open OMA.S_mo_227711

/-- An injective image of the sign cube has one point in each fiber over its support. -/
private theorem entropy_of_injOn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hinj : Set.InjOn M.mulVec (signs n : Set (Fin n → ℤ))) : entropy M = n := by
  have hcard : (signs n).card = 2 ^ n := by
    unfold signs
    rw [Fintype.card_piFinset_const]
    norm_num
  have himage : ((signs n).image M.mulVec).card = 2 ^ n :=
    (Finset.card_image_of_injOn hinj).trans hcard
  have hprob (y : Fin n → ℤ) (hy : y ∈ (signs n).image M.mulVec) :
      prob M y = (2 ^ n : ℝ)⁻¹ := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hfiber : ((signs n).filter fun w => M.mulVec w = M.mulVec v) = {v} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hv, rfl⟩, ?_⟩
      intro w hw
      obtain ⟨hw, heq⟩ := Finset.mem_filter.mp hw
      exact hinj hw hv heq
    simp [prob, hfiber]
  -- Evaluate the logarithm of the power of two as in mo-327837.
  have hlog : Real.logb 2 ((2 ^ n : ℝ)⁻¹) = -(n : ℝ) := by
    rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  unfold entropy
  rw [Finset.sum_congr rfl fun y hy => by rw [hprob y hy, hlog]]
  simp only [Finset.sum_const, nsmul_eq_mul, himage, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

private def singularSignMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 1, 1, 1, -1;
      1, -1, 1, 1, -1;
      1, 1, -1, 1, -1;
      1, 1, 1, -1, -1;
     -1, 1, 1, 1, -1]

theorem OMA.solution : type_of% @OMA.S_mo_227711.main := by
  constructor
  · intro n M _ hdet
    exact entropy_of_injOn M (Matrix.mulVec_injective_of_det_ne_zero hdet).injOn
  · refine ⟨singularSignMatrix, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · exact Matrix.det_zero_of_row_eq (i := 0) (j := 4) (by decide) rfl
    · apply entropy_of_injOn
      intro x hx y hy heq
      have h0 := congrFun heq (0 : Fin 5)
      have h1 := congrFun heq (1 : Fin 5)
      have h2 := congrFun heq (2 : Fin 5)
      have h3 := congrFun heq (3 : Fin 5)
      simp only [Matrix.mulVec, dotProduct] at h0 h1 h2 h3
      simp [Fin.sum_univ_ofNat, singularSignMatrix, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
      have hdiff (i : Fin 5) : x i - y i = -2 ∨ x i - y i = 0 ∨ x i - y i = 2 := by
        have hx' : x i = -1 ∨ x i = 1 := by
          simpa using Fintype.mem_piFinset.mp hx i
        have hy' : y i = -1 ∨ y i = 1 := by
          simpa using Fintype.mem_piFinset.mp hy i
        omega
      -- The first four row equations force the last difference to be twice the first.
      have hlast : x 4 - y 4 = 2 * (x 0 - y 0) := by omega
      have hfirst : x 0 = y 0 := by
        have hdiff₀ := hdiff 0
        have hdiff₄ := hdiff 4
        omega
      funext i
      have hcoords : x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 ∧ x 4 = y 4 := by
        omega
      obtain ⟨he1, he2, he3, he4⟩ := hcoords
      fin_cases i <;> assumption
