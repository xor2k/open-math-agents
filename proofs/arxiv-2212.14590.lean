import OMAStatements.S_arxiv_2212_14590

open OMA.S_arxiv_2212_14590
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_14590.main := by
  intro c n m hc hn e
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hρ : deriv (fun ρ => (flux c (ρ, m)).2) n = c ^ 2 - (m / n) ^ 2 := by
    have h := (((hasDerivAt_const n (m ^ 2)).div (hasDerivAt_id n) hn0).add
      ((hasDerivAt_id n).mul (hasDerivAt_const n (c ^ 2)))).deriv
    change deriv (fun ρ => (flux c (ρ, m)).2) n = _ at h
    rw [h]
    simp only [id_eq]
    field_simp
    ring
  have hj : deriv (fun j => (flux c (n, j)).2) m = 2 * (m / n) := by
    have h := ((((hasDerivAt_id m).pow 2).div_const n).add
      (hasDerivAt_const m (n * c ^ 2))).deriv
    change deriv (fun j => (flux c (n, j)).2) m = _ at h
    rw [h]
    simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one, add_zero]
    ring
  have hJ : fluxJacobian c n m = !![0, 1; c ^ 2 - (m / n) ^ 2, 2 * (m / n)] := by
    unfold fluxJacobian
    rw [hρ, hj]
    simp [flux]
  have hM : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) e - fluxJacobian c n m =
      !![e, -1; -(c ^ 2 - (m / n) ^ 2), e - 2 * (m / n)] := by
    rw [hJ, Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hD : Matrix.det (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) e - fluxJacobian c n m) =
      (e - (m / n + c)) * (e - (m / n - c)) := by
    rw [hM, Matrix.det_fin_two]
    simp
    ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff, hD,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
