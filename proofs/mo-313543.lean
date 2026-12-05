import OMAStatements.S_mo_313543

open OMA.S_mo_313543

private def A : G :=
  ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two]⟩

private def J : G :=
  ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two]⟩

private theorem conjugate_inverse : MulAut.conj J A⁻¹ = A := by
  have h : A * J * A = J := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  rw [MulAut.conj_apply]
  calc
    J * A⁻¹ * J⁻¹ = (A * J * A) * A⁻¹ * J⁻¹ := by rw [h]
    _ = A := by group

private theorem power_comm (n : ℕ) : comm (A ^ n) J = (A ^ 2) ^ n := by
  have h : J * (A ^ n)⁻¹ * J⁻¹ = A ^ n := by
    rw [← MulAut.conj_apply, ← inv_pow, map_pow, conjugate_inverse]
  calc
    comm (A ^ n) J = A ^ n * (J * (A ^ n)⁻¹ * J⁻¹) := by
      simp only [OMA.S_mo_313543.comm, mul_assoc]
    _ = (A ^ n) ^ 2 := by rw [h, pow_two]
    _ = (A ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]

theorem OMA.solution : type_of% @OMA.S_mo_313543.main := by
  classical
  refine ⟨A ^ 2, ?_, ?_⟩
  · rw [pow_two, Matrix.SpecialLinearGroup.coe_mul]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, A]
  let P (n k : ℕ) := ∃ l : List (G × G), l.length = k ∧ product l = (A ^ 2) ^ n
  have hex (n : ℕ) : P n 1 :=
    ⟨[(A ^ n, J)], rfl, by simpa [product] using power_comm n⟩
  have hexists (n : ℕ) : ∃ k, P n k := ⟨1, hex n⟩
  let c (n : ℕ) := Nat.find (hexists n)
  have hc (n : ℕ) : c n ≤ 1 := Nat.find_min' (hexists n) (hex n)
  refine ⟨c, ?_, ?_⟩
  · intro n
    refine ⟨Nat.find_spec (hexists n), ?_⟩
    intro l hl
    exact Nat.find_min' (hexists n) (show P n l.length from ⟨l, rfl, hl⟩)
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc (n + 1)) (by positivity)
