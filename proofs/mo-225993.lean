import OMAStatements.S_mo_225993

/-- As in the argument at https://mathoverflow.net/questions/225993, evaluating
at `b` gives the larger cofactor, which is the gcd and exceeds `√n`. -/
theorem OMA.solution : type_of% @OMA.S_mo_225993.main := by
  intro k a b n hn ha hac hb P B X
  let c : ℕ := 2 ^ k * b + 1
  change n = a * c at hn
  change a < c at hac
  have hc : 1 < c := ha.trans hac
  have hcpos : 0 < c := Nat.zero_lt_one.trans hc
  have hcn : c < n := by
    simpa [hn] using Nat.mul_lt_mul_of_pos_right ha hcpos
  have hnpos : 1 < (n : ℝ) := by
    exact_mod_cast hc.trans hcn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnpos
  have hdeg : P.natDegree = 1 := Polynomial.natDegree_linear (by positivity)
  refine ⟨hdeg, ?_, ?_⟩
  · have hlogB : Real.log (n : ℝ) / 2 ≤ Real.log (B : ℝ) := by
      rw [← Real.log_sqrt (Nat.cast_nonneg n)]
      exact Real.log_le_log (Real.sqrt_pos.2 (by positivity)) (Int.le_ceil _)
    have hlogBsq : (Real.log (n : ℝ) / 2) ^ 2 ≤ Real.log (B : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogB 2
    rw [hdeg, Nat.cast_one, one_mul]
    refine (Int.floor_le _).trans_lt ?_
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hnpos), Real.exp_lt_exp]
    apply (lt_div_iff₀ hlog).2
    nlinarith [sq_pos_of_pos hlog]
  · have hdiv : c ∣ n := ⟨a, by rw [hn, Nat.mul_comm]⟩
    have heval : P.eval (b : ℤ) = (c : ℤ) := by
      simp [P, c]
    have hgcd : Int.gcd (n : ℤ) (P.eval (b : ℤ)) = c := by
      rw [heval, Int.gcd_natCast_natCast]
      exact Nat.gcd_eq_right hdiv
    refine ⟨(b : ℤ), rfl, ?_, ?_⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg b)]
      apply Int.le_floor.mpr
      exact_mod_cast hb.le
    · dsimp only
      rw [hgcd]
      refine ⟨Int.ceil_le.mpr ?_, hc, hcn, hdiv⟩
      have hnc : n < c ^ 2 := by
        simpa [hn, pow_two] using Nat.mul_lt_mul_of_pos_right hac hcpos
      have hcpos' : 0 < (c : ℝ) := by exact_mod_cast hcpos
      simpa only [Int.cast_natCast] using
        ((Real.sqrt_lt' hcpos').2 (by exact_mod_cast hnc)).le
