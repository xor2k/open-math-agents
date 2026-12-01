import OMAStatements.S_arxiv_2405_02758

open Finset OMA.S_arxiv_2405_02758

private theorem sum_card_Ioi_even (g : ℕ) :
    (∑ i : Fin (2 * g), (Ioi i).card) = g * (2 * g - 1) := by
  simp only [Fin.card_Ioi]
  rw [← Finset.sum_range (fun i => 2 * g - 1 - i),
    Finset.sum_range_reflect (fun i : ℕ => i)]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  rw [Finset.sum_range_id_mul_two]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_02758.main := by
  intro E _ _ α _ q g n _ _ pb hgen hdim e θ hθ
  dsimp only
  constructor
  · rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e, hgen]
    simp only [map_pow]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    exact sub_sq_comm _ _
  · have hcount : (∑ i : Fin pb.dim, (Ioi i).card) = g * (2 * g - 1) := by
      rw [hdim]
      exact sum_card_Ioi_even g
    have hangular (t : ℝ) : angularPart t ^ n = angularPart (n * t) := by
      simpa only [angularPart, Complex.ofReal_cos, Complex.ofReal_sin,
        Complex.ofReal_mul, Complex.ofReal_natCast] using
        Complex.cos_add_sin_mul_I_pow n (t : ℂ)
    have hsqrt : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have hscale : ((Real.sqrt q : ℂ) ^ n) ^ 2 = (q : ℂ) ^ n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, hsqrt]
    have hpow (i : Fin pb.dim) :
        e i α ^ n = (Real.sqrt q : ℂ) ^ n * angularPart (n * θ i) := by
      rw [hθ i, mul_pow, hangular]
    have hpair (i j : Fin pb.dim) :
        (e i α ^ n - e j α ^ n) ^ 2 =
          (q : ℂ) ^ n * (angularPart (n * θ i) - angularPart (n * θ j)) ^ 2 := by
      rw [hpow i, hpow j, ← mul_sub, mul_pow, hscale]
    simp_rw [hpair, prod_mul_distrib, prod_const, ← pow_mul]
    rw [prod_pow_eq_pow_sum, ← mul_sum, hcount, Nat.mul_assoc]
