import OMAStatements.S_mo_448902

open OMA.S_mo_448902

private lemma norm_pow_succ_sub_pow_succ_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ R ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : a ^ (n + 2) - b ^ (n + 2) =
        a ^ (n + 1) * (a - b) + (a ^ (n + 1) - b ^ (n + 1)) * b := by
      rw [pow_succ a (n + 1), pow_succ b (n + 1), mul_sub, sub_mul, sub_add_sub_cancel]
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha _) (norm_nonneg _)
    · rw [norm_mul, pow_succ R n, mul_right_comm (R ^ n) R]
      exact mul_le_mul ih hb (norm_nonneg _)
        (mul_nonneg (pow_nonneg ((norm_nonneg a).trans ha) n) (norm_nonneg _))

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf ε hε
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨p₀, q₀, _, ⟨C, hC⟩, h₀⟩ := hf 1 zero_lt_one
  let R := max C 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have bound {a b : K} (hb : ‖b‖ ≤ R) (hab : ‖a - b‖ ≤ 1) : ‖a‖ ≤ R := by
    calc
      ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ max ‖a - b‖ ‖b‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ R := max_le (hab.trans (le_max_right _ _)) hb
  have hf_bound (x : K) (hx : x ∈ D) : ‖f x‖ ≤ R :=
    bound ((hC x hx).trans (le_max_left _ _)) (h₀ x hx).le
  let δ := min 1 (ε / R ^ m)
  have hRm : 0 < R ^ m := pow_pos hR m
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hRm)
  obtain ⟨p, q, hq, _, herr⟩ := hf δ hδ
  have hr_bound (x : K) (hx : x ∈ D) : ‖p.eval x / q.eval x‖ ≤ R := by
    apply bound (hf_bound x hx)
    rw [norm_sub_rev]
    exact (herr x hx).le.trans (min_le_left _ _)
  refine ⟨p ^ (m + 1), q ^ (m + 1), ?_, ?_, ?_⟩
  · intro x hx
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hq x hx)
  · refine ⟨R ^ (m + 1), ?_⟩
    intro x hx
    simp only [Polynomial.eval_pow, ← div_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hr_bound x hx) _
  · intro x hx
    simp only [Polynomial.eval_pow, ← div_pow]
    refine (norm_pow_succ_sub_pow_succ_le (hf_bound x hx) (hr_bound x hx) m).trans_lt ?_
    rw [mul_comm, ← lt_div_iff₀ hRm]
    exact (herr x hx).trans_le (min_le_right _ _)
