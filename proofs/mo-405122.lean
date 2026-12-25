import OMAStatements.S_mo_405122
import Mathlib

open OMA.S_mo_405122

theorem OMA.solution : type_of% @OMA.S_mo_405122.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Centralizer of {pauli1, pauli2} in SL(2, ℂ) is {1, -1}
    intro M hdet h1 h2
    have h00_1 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) h1
    have h01_1 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 1) h1
    have h00_2 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) h2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pauli1, pauli2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, neg_mul] at h00_1 h01_1 h00_2
    have hb_eq : M 0 1 = M 1 0 := by
      have : (M 0 1 - M 1 0) * Complex.I = 0 := by linear_combination h00_1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right Complex.I_ne_zero)
    have hb0 : M 0 1 = 0 := by
      have : 2 * M 0 1 = 0 := by linear_combination h00_2 + hb_eq
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hc0 : M 1 0 = 0 := by rw [← hb_eq, hb0]
    have hd_eq : M 0 0 = M 1 1 := by
      have : (M 0 0 - M 1 1) * Complex.I = 0 := by linear_combination h01_1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right Complex.I_ne_zero)
    rw [Matrix.det_fin_two, hb0, hc0, ← hd_eq] at hdet
    have ha2 : M 0 0 * M 0 0 = 1 := by linear_combination hdet
    have ha_pm : M 0 0 = 1 ∨ M 0 0 = -1 := by
      have : (M 0 0 - 1) * (M 0 0 + 1) = 0 := by linear_combination ha2
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases ha_pm with ha | ha
    · left; ext i j; fin_cases i <;> fin_cases j <;>
        simp [ha, ← hd_eq, hb0, hc0]
    · right; ext i j; fin_cases i <;> fin_cases j <;>
        simp [ha, ← hd_eq, hb0, hc0]
  · -- (2) (-I)^e = ±I by parity of e
    intro e
    have hsq : (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1 := by simp
    have hinv : (-1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = -1 := Matrix.inv_eq_right_inv hsq
    have hnat : ∀ n : ℕ, (-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ n = if Even n then 1 else -1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih]
        by_cases hn : Even n
        · have hodd : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
          simp [hn, hodd]
        · have hev : Even (n + 1) := by rwa [Nat.even_add_one]
          simp [hn, hev, hsq]
    have hzp : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ e = if Even e then 1 else -1 := by
      cases e with
      | ofNat n =>
        change (-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ n = if Even (n : ℤ) then 1 else -1
        rw [hnat n]; simp [Int.even_coe_nat]
      | negSucc n =>
        rw [zpow_negSucc, hnat (n + 1)]
        by_cases h : Even (n + 1)
        · have he : Even (Int.negSucc n) := by
            rw [Int.negSucc_eq, even_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
              Int.even_coe_nat]
            exact h
          simp [h, he]
        · have he : ¬ Even (Int.negSucc n) := by
            rw [Int.negSucc_eq, even_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
              Int.even_coe_nat]
            exact h
          simp [h, he, hinv]
    exact ⟨fun he => by rw [hzp, if_pos he], fun ho => by rw [hzp, if_neg (Int.not_even_iff_odd.mpr ho)]⟩
  · -- (3) Pauli twisted flat connection [i σ₁, i σ₂] = -I & abelian obstruction
    have hd1 : pauli1.det = 1 := by
      rw [Matrix.det_fin_two]; unfold pauli1; simp [Complex.I_mul_I]
    have hd2 : pauli2.det = 1 := by
      rw [Matrix.det_fin_two]; unfold pauli2; simp
    have hu1 : pauli1.conjTranspose * pauli1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, pauli1, Complex.I_mul_I]
    have hu2 : pauli2.conjTranspose * pauli2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, pauli2]
    have hanti : pauli1 * pauli2 = -(pauli2 * pauli1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pauli1, pauli2]
    have hcomm : pauli1 * pauli2 * pauli1.conjTranspose * pauli2.conjTranspose = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, pauli1, pauli2, Complex.I_mul_I]
    have hobs : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), A.det = 1 → B.det = 1 → A * B = B * A →
        A * B * A⁻¹ * B⁻¹ ≠ -1 := fun A B hA hB hcom heq => by
      have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (by rw [hA]; exact isUnit_one)
      have hBi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (by rw [hB]; exact isUnit_one)
      have h1 : A * B * A⁻¹ * B⁻¹ = 1 := by
        rw [hcom, Matrix.mul_assoc B A A⁻¹, hAi, Matrix.mul_one, hBi]
      rw [h1] at heq
      have h00 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) heq
      norm_num at h00
    exact ⟨hd1, hd2, hu1, hu2, hanti, hcomm, hobs⟩
  · -- (4) Abelian Chern-Simons critical-set dichotomy
    intro e θ
    have hd : ∀ φ : ℝ, HasDerivAt (abCS e) ((e : ℝ) * φ) φ := fun φ => by
      unfold abCS
      have h := (hasDerivAt_pow 2 φ).const_mul ((e : ℝ) / 2)
      have hv : (e : ℝ) / 2 * ((2 : ℕ) * φ ^ (2 - 1)) = (e : ℝ) * φ := by norm_num; ring
      rwa [hv] at h
    refine ⟨hd θ, fun he => ?_, fun he φ => ?_⟩
    · rw [(hd θ).deriv]
      have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left he', fun h => by rw [h, mul_zero]⟩
    · rw [(hd φ).deriv, he]; simp
