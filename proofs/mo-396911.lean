import OMAStatements.S_mo_396911

namespace OMA

open OMA.S_mo_396911

private def sign (b : Bool) : ℝ := if b then 1 else -1

private lemma sign_sq (b : Bool) : (sign b) ^ 2 = 1 := by
  cases b <;> norm_num [sign]

private lemma sum_sign_bool : (∑ b : Bool, sign b) = 0 := by
  norm_num [sign]

private lemma sum_sign_coord {m : ℕ} (j : Fin m) :
    (∑ s : Fin m → Bool, sign (s j)) = 0 := by
  have h1 : ∀ s : Fin m → Bool,
      sign (s j) = ∏ k : Fin m, (if k = j then sign (s k) else 1) := by
    intro s
    simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun k b => if k = j then sign b else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  norm_num [sign]

private lemma sum_exp_sign {m : ℕ} (u : Fin m → ℝ) :
    (∑ s : Fin m → Bool, Real.exp (∑ j : Fin m, u j * sign (s j))) ≤
      (2 : ℝ) ^ m * Real.exp (∑ j : Fin m, (u j) ^ 2 / 2) := by
  have h1 : ∀ s : Fin m → Bool,
      Real.exp (∑ j : Fin m, u j * sign (s j)) =
        ∏ j : Fin m, Real.exp (u j * sign (s j)) := by
    intro s
    rw [Real.exp_sum]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun j b => Real.exp (u j * sign b))]
  have h2 : ∀ j : Fin m,
      (∑ b : Bool, Real.exp (u j * sign b)) = 2 * Real.cosh (u j) := by
    intro j
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp [sign]
    ring
  simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun j _ => (Real.cosh_pos (u j)).le) (fun j _ => ?_)
  exact Real.cosh_le_exp_half_sq (u j)

end OMA

open OMA

open OMA.S_mo_396911

theorem OMA.solution : type_of% @OMA.S_mo_396911.main := by
  intro K hK
  refine ⟨Nat.ceil (4 * K ^ 2) + 1, Nat.succ_pos _, ?_⟩
  set m : ℕ := Nat.ceil (4 * K ^ 2) + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  let y : Bool → (Fin m → Bool) → Bool × Fin m → ℝ :=
    fun b s i => if b = i.1 then sign (s i.2) else 0
  let w : Bool × Fin m → ℝ :=
    fun i => if i.1 = false then 1 / Real.sqrt m else 0
  refine ⟨y, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [w]
    split_ifs <;> positivity
  · simp only [w, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [Real.sq_sqrt hm_pos.le, hm_pos.ne']
  · intro i
    dsimp [mean, y]
    rcases i with ⟨c, j⟩
    cases c
    · simp [sum_sign_coord j]
    · simp [sum_sign_coord j]
  · intro b s
    simp only [y, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [sign_sq]
  · intro v t
    dsimp [mean, y]
    have h_false :
        (∑ s : Fin m → Bool, Real.exp (t * ∑ i : Bool × Fin m, v i * (if false = i.1 then sign (s i.2) else 0))) ≤
          (2 : ℝ) ^ m * Real.exp (t ^ 2 * (∑ i : Bool × Fin m, (v i) ^ 2) / 2) := by
      have h_eq : ∀ s : Fin m → Bool,
          t * ∑ i : Bool × Fin m, v i * (if false = i.1 then sign (s i.2) else 0) =
            ∑ j : Fin m, (t * v (false, j)) * sign (s j) := by
        intro s
        simp [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
      simp_rw [h_eq]
      refine (sum_exp_sign (fun j => t * v (false, j))).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsum : (∑ j : Fin m, (t * v (false, j)) ^ 2 / 2) ≤
          t ^ 2 * (∑ i : Bool × Fin m, (v i) ^ 2) / 2 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, mul_pow, ← Finset.sum_div,
          ← Finset.mul_sum]
        have hnn : 0 ≤ t ^ 2 * (∑ j : Fin m, (v (true, j)) ^ 2) / 2 := by positivity
        linarith
      exact hsum
    have h_true :
        (∑ s : Fin m → Bool, Real.exp (t * ∑ i : Bool × Fin m, v i * (if true = i.1 then sign (s i.2) else 0))) ≤
          (2 : ℝ) ^ m * Real.exp (t ^ 2 * (∑ i : Bool × Fin m, (v i) ^ 2) / 2) := by
      have h_eq : ∀ s : Fin m → Bool,
          t * ∑ i : Bool × Fin m, v i * (if true = i.1 then sign (s i.2) else 0) =
            ∑ j : Fin m, (t * v (true, j)) * sign (s j) := by
        intro s
        simp [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
      simp_rw [h_eq]
      refine (sum_exp_sign (fun j => t * v (true, j))).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsum : (∑ j : Fin m, (t * v (true, j)) ^ 2 / 2) ≤
          t ^ 2 * (∑ i : Bool × Fin m, (v i) ^ 2) / 2 := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, mul_pow, ← Finset.sum_div,
          ← Finset.mul_sum]
        have hnn : 0 ≤ t ^ 2 * (∑ j : Fin m, (v (false, j)) ^ 2) / 2 := by positivity
        linarith
      exact hsum
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have h_sq_mean : ∀ i : Bool × Fin m,
        mean (fun b' s' => (y b' s' i) ^ 2) = (1 / 2 : ℝ) := by
      intro i
      dsimp [mean, y]
      rcases i with ⟨c, j⟩
      cases c <;>
        · simp [sign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_bool]
          field_simp
    simp_rw [h_sq_mean]
    have hsqrt : (m : ℝ) * (Real.sqrt m)⁻¹ = Real.sqrt m := by
      rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_ne_zero'.mpr hm_pos), Real.mul_self_sqrt hm_pos.le]
    have h_abs_false : ∀ s : Fin m → Bool,
        |∑ i : Bool × Fin m, w i * ((y false s i) ^ 2 - (1 / 2 : ℝ))| = Real.sqrt m / 2 := by
      intro s
      simp [w, y, Fintype.sum_prod_type, sign_sq]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by norm_num)]
      calc (m : ℝ) * ((Real.sqrt m)⁻¹ * (1 - 2⁻¹))
          = ((m : ℝ) * (Real.sqrt m)⁻¹) / 2 := by ring
        _ = Real.sqrt m / 2 := by rw [hsqrt]
    have h_abs_true : ∀ s : Fin m → Bool,
        |∑ i : Bool × Fin m, w i * ((y true s i) ^ 2 - (1 / 2 : ℝ))| = Real.sqrt m / 2 := by
      intro s
      simp [w, y, Fintype.sum_prod_type]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      calc (m : ℝ) * ((Real.sqrt m)⁻¹ * 2⁻¹)
          = ((m : ℝ) * (Real.sqrt m)⁻¹) / 2 := by ring
        _ = Real.sqrt m / 2 := by rw [hsqrt]
    dsimp [mean]
    simp_rw [h_abs_false, h_abs_true]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h_mean_eq :
        ((2 : ℝ) ^ m * Real.exp (Real.sqrt m / 2 / K) +
          (2 : ℝ) ^ m * Real.exp (Real.sqrt m / 2 / K)) / (2 * 2 ^ m) =
          Real.exp (Real.sqrt m / 2 / K) := by
      field_simp
      ring
    rw [h_mean_eq]
    have hm_ge : 4 * K ^ 2 ≤ (m : ℝ) := by
      have h1 : 4 * K ^ 2 ≤ (Nat.ceil (4 * K ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * K ^ 2) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact h1.trans h2
    have hsqrt_ge : 2 * K ≤ Real.sqrt m := by
      have hsq : (2 * K) ^ 2 ≤ (m : ℝ) := by linarith
      exact (Real.le_sqrt_of_sq_le hsq)
    have hexp_ge : 1 ≤ Real.sqrt m / 2 / K := by
      rw [le_div_iff₀ hK, one_mul, le_div_iff₀ (by norm_num)]
      linarith
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    exact h2lt.trans_le (Real.exp_le_exp.mpr hexp_ge)
