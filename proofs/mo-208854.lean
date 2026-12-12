import OMAStatements.S_mo_208854

namespace OMA.S_mo_208854.Aux

private lemma abs_chi (k : ℕ) (x y : Fin k → Bool) :
    |∏ i : Fin k, if (x i && y i) then (-1 : ℝ) else 1| = 1 := by
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> cases y i <;> simp

private lemma card_prod_bool (k : ℕ) :
    (Fintype.card ((Fin k → Bool) × (Fin k → Bool)) : ℝ) = (4 : ℝ) ^ k := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [← mul_pow]
  norm_num

private lemma sum_chi_mul (k : ℕ) (ξ : (Fin k → Bool) × (Fin k → Bool)) :
    (∑ q : (Fin k → Bool) × (Fin k → Bool),
      (∏ i : Fin k, if (q.1 i && q.2 i) then (-1 : ℝ) else 1) *
      (∏ i : Fin k, if (ξ.1 i && q.1 i) then (-1 : ℝ) else 1) *
      (∏ i : Fin k, if (ξ.2 i && q.2 i) then (-1 : ℝ) else 1)) =
    (2 : ℝ) ^ k * (∏ i : Fin k, if (ξ.1 i && ξ.2 i) then (-1 : ℝ) else 1) := by
  let e : (Fin k → Bool) × (Fin k → Bool) ≃ (Fin k → Bool × Bool) :=
    { toFun := fun q i => (q.1 i, q.2 i)
      invFun := fun g => (fun i => (g i).1, fun i => (g i).2)
      left_inv := fun q => by cases q; rfl
      right_inv := fun _ => rfl }
  let g (i : Fin k) (b : Bool × Bool) : ℝ :=
    (if (b.1 && b.2) then (-1 : ℝ) else 1) *
    (if (ξ.1 i && b.1) then (-1 : ℝ) else 1) *
    (if (ξ.2 i && b.2) then (-1 : ℝ) else 1)
  have hsum (i : Fin k) :
      (∑ b : Bool × Bool, g i b) = 2 * (if (ξ.1 i && ξ.2 i) then (-1 : ℝ) else 1) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, g]
    cases ξ.1 i <;> cases ξ.2 i <;> norm_num
  calc
    _ = ∑ x : Fin k → Bool × Bool, ∏ i : Fin k, g i (x i) := by
      apply Fintype.sum_equiv e
      intro q
      simp only [← Finset.prod_mul_distrib]
      rfl
    _ = ∏ i : Fin k, ∑ b : Bool × Bool, g i b := (Fintype.prod_sum g).symm
    _ = _ := by
      simp_rw [hsum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]

private lemma abs_fhat (k : ℕ) (ξ : (Fin k → Bool) × (Fin k → Bool)) :
    |((4 : ℝ) ^ k)⁻¹ * ∑ q : (Fin k → Bool) × (Fin k → Bool),
      (∏ i : Fin k, if (q.1 i && q.2 i) then (-1 : ℝ) else 1) *
      (∏ i : Fin k, if (ξ.1 i && q.1 i) then (-1 : ℝ) else 1) *
      (∏ i : Fin k, if (ξ.2 i && q.2 i) then (-1 : ℝ) else 1)| = ((2 : ℝ) ^ k)⁻¹ := by
  rw [sum_chi_mul, abs_mul, abs_mul, abs_chi, mul_one,
    abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  rw [h4, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

end OMA.S_mo_208854.Aux

open OMA.S_mo_208854.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_208854.main := by
  intro θ hθ0 hθ1
  dsimp only
  set r : ℝ := 2 / (2 - θ)
  set p : ℝ := 2 / θ
  have h2θ_pos : 0 < 2 - θ := by linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ h2θ_pos]; linarith
  · rw [div_lt_iff₀ h2θ_pos]; linarith
  · rw [lt_div_iff₀ hθ0]; linarith
  · dsimp [r]; field_simp; ring
  · dsimp [r, p]; field_simp; ring
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [abs_chi, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, card_prod_bool, inv_mul_cancel₀ (by positivity : (4 : ℝ) ^ k ≠ 0)]
      exact Real.one_rpow _
    · have hsq : (((2 : ℝ) ^ k)⁻¹) ^ (2 : ℕ) = ((4 : ℝ) ^ k)⁻¹ := by
        rw [inv_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      simp_rw [abs_fhat, abs_chi, hsq, one_pow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, card_prod_bool,
        mul_inv_cancel₀ (by positivity : (4 : ℝ) ^ k ≠ 0),
        inv_mul_cancel₀ (by positivity : (4 : ℝ) ^ k ≠ 0)]
    · simp_rw [abs_fhat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_prod_bool]
      have h2_pos : (0 : ℝ) < 2 := by norm_num
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ ((2 : ℝ) * k) := by
        rw [Real.rpow_mul h2_pos.le, Real.rpow_natCast]
        norm_num
      rw [h4, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg h2_pos.le,
        ← Real.rpow_mul h2_pos.le, ← Real.rpow_add h2_pos, ← Real.rpow_mul h2_pos.le]
      congr 1
      dsimp [r]
      field_simp [ne_of_gt h2θ_pos]
      ring
  · intro C
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hbase : 1 < (2 : ℝ) ^ (1 - θ) := Real.one_lt_rpow (by norm_num) h1θ
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hbase
    refine ⟨k, ?_⟩
    rw [mul_comm (k : ℝ) (1 - θ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact hk
