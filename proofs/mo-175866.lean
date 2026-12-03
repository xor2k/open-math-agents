import OMAStatements.S_mo_175866

open Matrix
open scoped Matrix

namespace OMA.S_mo_175866

private lemma dotProduct_self_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ u := by
  simpa [dotProduct] using Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)

private lemma eq_zero_of_dotProduct_self_eq_zero {n : ℕ} {v : Fin n → ℝ}
    (hv : v ⬝ᵥ v = 0) (k : Fin n) : v k = 0 := by
  have hsum : ∑ i : Fin n, v i * v i = 0 := by simpa [dotProduct] using hv
  have hmem := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i)) |>.mp hsum
    k (Finset.mem_univ k)
  exact mul_self_eq_zero.mp hmem

end OMA.S_mo_175866

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  constructor
  · constructor
    · rintro ⟨l, hl⟩
      by_cases hzero : ∀ i, l i = 0
      · refine ⟨0, 0, fun i k => ?_⟩
        have hself : P i ⬝ᵥ P i = 0 := by
          simpa [OMA.S_mo_175866.covariance, hzero i] using hl i i
        simpa using OMA.S_mo_175866.eq_zero_of_dotProduct_self_eq_zero hself k
      · push Not at hzero
        rcases hzero with ⟨j, hj⟩
        refine ⟨l, fun k => P j k / l j, fun i k => ?_⟩
        let v : Fin n → ℝ := fun m => l j * P i m - l i * P j m
        have hv : v ⬝ᵥ v = 0 := by
          have hii : P i ⬝ᵥ P i = l i * l i := hl i i
          have hij : P i ⬝ᵥ P j = l i * l j := hl i j
          have hji : P j ⬝ᵥ P i = l j * l i := hl j i
          have hjj : P j ⬝ᵥ P j = l j * l j := hl j j
          calc
            v ⬝ᵥ v = ∑ m : Fin n, (l j * P i m - l i * P j m) * (l j * P i m - l i * P j m) := rfl
            _ = l j * l j * (P i ⬝ᵥ P i) - 2 * l j * l i * (P i ⬝ᵥ P j) +
                l i * l i * (P j ⬝ᵥ P j) := by
              simp only [dotProduct, Finset.mul_sum]
              rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              ring
            _ = 0 := by
              rw [hii, hij, hjj]
              ring
        have hvk := OMA.S_mo_175866.eq_zero_of_dotProduct_self_eq_zero hv k
        have hmul : l j * P i k = l i * P j k := sub_eq_zero.mp hvk
        field_simp [hj]
        linarith
    · rintro ⟨a, u, hP⟩
      refine ⟨fun i => a i * Real.sqrt (u ⬝ᵥ u), fun i j => ?_⟩
      have hu : 0 ≤ u ⬝ᵥ u := OMA.S_mo_175866.dotProduct_self_nonneg u
      calc
        OMA.S_mo_175866.covariance P i j = ∑ k : Fin n, (a i * u k) * (a j * u k) := by
          simp only [OMA.S_mo_175866.covariance, dotProduct, hP]
        _ = a i * a j * (u ⬝ᵥ u) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        _ = a i * a j * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u)) := by
          rw [Real.mul_self_sqrt hu]
        _ = (a i * Real.sqrt (u ⬝ᵥ u)) * (a j * Real.sqrt (u ⬝ᵥ u)) := by ring
  · rintro j hj ⟨l, hl⟩ i k
    have hjj : l j * l j = OMA.S_mo_175866.covariance P j j := (hl j j).symm
    have hsqrt_ne : Real.sqrt (OMA.S_mo_175866.covariance P j j) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hj)
    rw [hl i k, hl i j, hl k j]
    field_simp [hsqrt_ne]
    rw [sq, Real.mul_self_sqrt (le_of_lt hj), ← hjj]
    ring
