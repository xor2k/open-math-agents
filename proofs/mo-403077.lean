import OMAStatements.S_mo_403077
import Mathlib

open OMA.S_mo_403077

theorem OMA.solution : type_of% @OMA.S_mo_403077.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ φ g
    have htr : Matrix.trace (g.val * φ * g.inv) = Matrix.trace φ := by
      rw [Matrix.trace_mul_cycle, g.inv_val, Matrix.one_mul]
    have hdet : (g.val * φ * g.inv).det = φ.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm g.val.det φ.det,
        mul_assoc, ← Matrix.det_mul, g.val_inv, Matrix.det_one, mul_one]
    have hdisc : hitchinDisc (g.val * φ * g.inv) = hitchinDisc φ := by
      unfold hitchinDisc; rw [htr, hdet]
    have hch : φ * φ - Matrix.trace φ • φ + φ.det • (1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
          Matrix.det_fin_two]; ring)
    exact ⟨htr, hdet, hdisc, hch⟩
  · intro k _ h2 a₁ a₂
    constructor
    · rintro ⟨y, hroot, hderiv⟩
      have hy : y = a₁ / 2 := by
        have h : 2 * y = a₁ := sub_eq_zero.mp hderiv
        exact eq_div_of_mul_eq h2 (by rw [mul_comm]; exact h)
      rw [hy] at hroot
      have h4 : (4 : k) ≠ 0 := by
        rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
      have := congrArg (fun x => 4 * x) hroot
      field_simp [h2] at this
      linear_combination -this
    · intro hdisc
      refine ⟨a₁ / 2, ?_, ?_⟩
      · field_simp [h2]; linear_combination -hdisc
      · field_simp [h2]; ring
  · intro k _ φ
    have hch : φ * φ - Matrix.trace φ • φ + φ.det • (1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
          Matrix.det_fin_two]; ring)
    constructor
    · rintro ⟨htr, hdet⟩
      rw [htr, hdet, zero_smul, zero_smul, sub_zero, add_zero] at hch
      exact hch
    · intro hsq
      rw [hsq, zero_sub] at hch
      have heq : Matrix.trace φ • φ = φ.det • (1 : Matrix (Fin 2) (Fin 2) k) := by
        have h1 : φ.det • (1 : Matrix (Fin 2) (Fin 2) k) = Matrix.trace φ • φ :=
          eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hch)
        exact h1.symm
      by_cases htr0 : Matrix.trace φ = 0
      · rw [htr0, zero_smul] at heq
        have h00 := congrFun (congrFun heq 0) 0
        simp at h00
        exact ⟨htr0, h00.symm⟩
      · exfalso
        have hφ_scalar : φ = (Matrix.trace φ)⁻¹ • (φ.det • (1 : Matrix (Fin 2) (Fin 2) k)) := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => (Matrix.trace φ)⁻¹ • M) heq
          simpa [smul_smul, inv_mul_cancel₀ htr0, one_smul] using this
        set c : k := (Matrix.trace φ)⁻¹ * φ.det
        have hφc : φ = c • (1 : Matrix (Fin 2) (Fin 2) k) := by
          simpa [c, smul_smul] using hφ_scalar
        have hc2 : c * c = 0 := by
          rw [hφc, smul_mul_smul_comm, mul_one] at hsq
          simpa using congrFun (congrFun hsq 0) 0
        have hc0 : c = 0 := mul_self_eq_zero.mp hc2
        rw [hφc, hc0, zero_smul] at htr0
        simp at htr0
  · intro k _
    have hne : nilpE k ≠ 0 := by
      intro h; have := congrFun (congrFun h 0) 1; simp [nilpE] at this
    have hsq : nilpE k * nilpE k = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [nilpE, Matrix.mul_apply]
    have htr : Matrix.trace (nilpE k) = 0 := by
      rw [Matrix.trace_fin_two]; simp [nilpE]
    have hdet : (nilpE k).det = 0 := by
      simp [nilpE, Matrix.det_fin_two]
    refine ⟨hne, hsq, htr, hdet, by simp [hitchinDisc, htr, hdet], ?_, ?_⟩
    · intro t
      exact ⟨by simp [htr], by rw [Matrix.det_smul, hdet, mul_zero]⟩
    · rintro ⟨g, hg⟩
      simp at hg
      exact hne hg.symm
