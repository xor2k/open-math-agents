import OMAStatements.S_mo_342983
import Mathlib.Tactic

namespace OMA.Mo342983

private theorem probability {F : Type} [Field F] [Fintype F] (m : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin m) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (m ^ 2) =
      ∏ i ∈ Finset.Icc 1 m, (1 - (Fintype.card F : ℚ) ^ (-(i : ℤ))) := by
  let q : ℚ := Fintype.card F
  have hqNat : 1 < Fintype.card F := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hq : q ≠ 0 := by
    have h : 0 < Fintype.card F := by omega
    change (Fintype.card F : ℚ) ≠ 0
    exact_mod_cast h.ne'
  rw [Matrix.card_GL_field]
  push_cast
  change (∏ i : Fin m, ((↑(Fintype.card F ^ m - Fintype.card F ^ (i : ℕ))) : ℚ)) /
      q ^ (m ^ 2) = _
  have factor (i : Fin m) :
      ((↑(Fintype.card F ^ m - Fintype.card F ^ (i : ℕ))) : ℚ) =
        q ^ m * (1 - q ^ (-((m - (i : ℕ) : ℕ) : ℤ))) := by
    have hi : (i : ℕ) ≤ m := i.isLt.le
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) hi)]
    simp only [Nat.cast_pow]
    change q ^ m - q ^ (i : ℕ) = _
    rw [zpow_neg, zpow_natCast, mul_sub, mul_one]
    have hm : q ^ m = q ^ (i : ℕ) * q ^ (m - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    rw [show q ^ m * (q ^ (m - (i : ℕ)))⁻¹ = q ^ (i : ℕ) by
      rw [hm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_two]
  rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
  change (∏ i : Fin m, (1 - q ^ (-((m - (i : ℕ) : ℕ) : ℤ)))) =
    ∏ j ∈ Finset.Icc 1 m, (1 - q ^ (-(j : ℤ)))
  apply Finset.prod_bij (fun (i : Fin m) _ => m - (i : ℕ))
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by have := i.isLt; omega, by omega⟩
  · intro i _ j _ h
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    refine ⟨⟨m - j, by omega⟩, Finset.mem_univ _, ?_⟩
    change m - (m - j) = j
    omega
  · intro i _
    rfl

private theorem shift_product (q : ℚ) (n : ℕ) :
    (∏ i ∈ Finset.Icc 2 n, (1 - q ^ (1 - (i : ℤ)))) =
      ∏ i ∈ Finset.Icc 1 (n - 1), (1 - q ^ (-(i : ℤ))) := by
  apply Finset.prod_bij (fun i _ => i - 1)
  · intro i hi
    have := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj h
    have := Finset.mem_Icc.mp hi
    have := Finset.mem_Icc.mp hj
    omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    have := Finset.mem_Icc.mp hi
    rw [show (1 : ℤ) - (i : ℤ) = -((i - 1 : ℕ) : ℤ) by omega]

private theorem bun_identity {F : Type} [Field F] [Fintype F] (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card F : ℚ) ^ (1 - (n : ℤ) ^ 2) / ((Fintype.card F : ℚ) - 1) *
      ∏ i ∈ Finset.Icc 2 n,
        ((1 - (Fintype.card F : ℚ) ^ (-(i : ℤ))) *
          (1 - (Fintype.card F : ℚ) ^ (1 - (i : ℤ))))⁻¹ =
    (Fintype.card F : ℚ) ^ ((n - 1) ^ 2) /
      ((Nat.card (Matrix.GeneralLinearGroup (Fin (n - 1)) F) : ℚ) *
        (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ)) := by
  let q : ℚ := Fintype.card F
  have hqNat : 1 < Fintype.card F := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hq : 1 < q := by
    change (1 : ℚ) < (Fintype.card F : ℚ)
    exact_mod_cast hqNat
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hcard (m : ℕ) :
      (Nat.card (Matrix.GeneralLinearGroup (Fin m) F) : ℚ) =
        (∏ i ∈ Finset.Icc 1 m, (1 - q ^ (-(i : ℤ)))) * q ^ (m ^ 2) :=
    (div_eq_iff (pow_ne_zero _ hq0)).mp (probability m)
  have hsplit : insert 1 (Finset.Icc 2 n) = Finset.Icc 1 n := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hfirst :
      (∏ i ∈ Finset.Icc 1 n, (1 - q ^ (-(i : ℤ)))) =
        (1 - q⁻¹) * ∏ i ∈ Finset.Icc 2 n, (1 - q ^ (-(i : ℤ))) := by
    rw [← hsplit, Finset.prod_insert (by simp)]
    simp
  change q ^ (1 - (n : ℤ) ^ 2) / (q - 1) *
      ∏ i ∈ Finset.Icc 2 n, ((1 - q ^ (-(i : ℤ))) * (1 - q ^ (1 - (i : ℤ))))⁻¹ = _
  rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, shift_product, hcard, hcard n,
    hfirst, zpow_sub₀ hq0, zpow_one, ← Nat.cast_pow, zpow_natCast]
  change q / q ^ (n ^ 2) / (q - 1) * _ = q ^ ((n - 1) ^ 2) / _
  set A := ∏ i ∈ Finset.Icc 1 (n - 1), (1 - q ^ (-(i : ℤ)))
  set C := ∏ i ∈ Finset.Icc 2 n, (1 - q ^ (-(i : ℤ)))
  by_cases ha : A = 0
  · simp [ha]
  by_cases hc : C = 0
  · simp [hc]
  have hfactor : 1 - q⁻¹ = (q - 1) / q := by
    field_simp
  rw [hfactor]
  field_simp [hq0, hq1, ha, hc, pow_ne_zero]
  <;> ring

end OMA.Mo342983

theorem OMA.solution : type_of% @OMA.S_mo_342983.main := by
  intro F _ _
  exact ⟨fun m => Matrix.card_GL_field m, OMA.Mo342983.probability, OMA.Mo342983.bun_identity⟩
