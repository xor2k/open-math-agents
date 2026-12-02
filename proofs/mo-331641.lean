import OMAStatements.S_mo_331641

open Polynomial Real intervalIntegral Filter
open scoped Nat

namespace OMA.P331641

private noncomputable def cosineIntegral (p : ℤ[X]) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (p.map (Int.castRingHom ℝ)).eval x * cos ((π / 2) * x)

private lemma cosineIntegral_step (p : ℤ[X]) :
    (π / 2) ^ 2 * cosineIntegral p + cosineIntegral (derivative (derivative p)) =
      (π / 2) * (((p.eval 1 : ℤ) : ℝ) + ((p.eval (-1) : ℤ) : ℝ)) := by
  let q := p.map (Int.castRingHom ℝ)
  let t := π / 2
  have hd (x : ℝ) :
      HasDerivAt
        (fun y : ℝ => t * q.eval y * sin (t * y) + q.derivative.eval y * cos (t * y))
        ((t ^ 2 * q.eval x + q.derivative.derivative.eval x) * cos (t * x)) x := by
    have h := (hasDerivAt_id x).const_mul t
    convert (((q.hasDerivAt x).const_mul t).mul h.sin).add
      ((q.derivative.hasDerivAt x).mul h.cos) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have he := integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (show IntervalIntegrable
      (fun x : ℝ => (t ^ 2 * q.eval x + q.derivative.derivative.eval x) * cos (t * x))
      MeasureTheory.volume (-1) 1 from Continuous.intervalIntegrable (by fun_prop) _ _)
  have hc (r : ℝ[X]) : Continuous (fun x : ℝ => r.eval x * cos (t * x)) := by fun_prop
  simp_rw [add_mul, mul_assoc] at he
  rw [integral_add (((hc q).const_mul _).intervalIntegrable _ _)
    ((hc q.derivative.derivative).intervalIntegrable _ _), integral_const_mul] at he
  have hneg : (p.map (Int.castRingHom ℝ)).eval (-1) = ((p.eval (-1) : ℤ) : ℝ) := by
    simpa using (eval_intCast_map (Int.castRingHom ℝ) p (-1))
  simpa [cosineIntegral, q, t, derivative_map, hneg, cos_neg, sin_neg,
    sub_neg_eq_add, mul_add] using he

/-- If the square of the frequency is (a/b), two derivatives introduce
one factor of (b) in the integer recurrence. -/
private lemma cosineIntegral_integer {a b : ℤ} (hab : (a : ℝ) = b * (π / 2) ^ 2)
    (d m : ℕ) {p : ℤ[X]} (hp : derivative^[2 * m] p = 0)
    (hd : ∀ k : ℕ, (d : ℤ) ∣ (derivative^[k] p).eval 1 + (derivative^[k] p).eval (-1)) :
    ∃ z : ℤ, (d : ℝ) * z = (π / 2) * (a : ℝ) ^ m * cosineIntegral p := by
  induction m generalizing p with
  | zero =>
    have hp0 : p = 0 := by simpa using hp
    subst p
    exact ⟨0, by simp [cosineIntegral]⟩
  | succ m ih =>
    let q := derivative (derivative p)
    have hq (k : ℕ) : derivative^[k] q = derivative^[k + 2] p := by
      rw [Function.iterate_add_apply]
      rfl
    obtain ⟨z, hz⟩ := ih (p := q)
      (by simpa only [hq, Nat.mul_succ] using hp)
      (fun k => by simpa only [hq] using hd (k + 2))
    have h₀ := hd 0
    simp only [Function.iterate_zero, id_eq] at h₀
    obtain ⟨e, he⟩ := h₀
    have heR : ((p.eval 1 : ℤ) : ℝ) + ((p.eval (-1) : ℤ) : ℝ) = (d : ℝ) * e := by
      exact_mod_cast he
    have hstep := cosineIntegral_step p
    rw [heR, ← show q = derivative (derivative p) from rfl] at hstep
    refine ⟨a ^ (m + 1) * e - b * z, ?_⟩
    push_cast
    calc
      (d : ℝ) * ((a : ℝ) ^ (m + 1) * e - b * z) =
          (a : ℝ) ^ (m + 1) * ((d : ℝ) * e) - b * ((d : ℝ) * z) := by ring
      _ = (π / 2) * (a : ℝ) ^ (m + 1) * cosineIntegral p := by
        rw [hz, _root_.pow_succ (a : ℝ), hab]
        linear_combination -((b : ℝ) * (π / 2) * (b * (π / 2) ^ 2) ^ m) * hstep

private noncomputable def auxiliaryPoly (n : ℕ) : ℤ[X] := (1 - X ^ 2) ^ n

private lemma factorial_dvd_eval_derivative (n k : ℕ) {x : ℤ} (hx : x = 1 ∨ x = -1) :
    (n ! : ℤ) ∣ (derivative^[k] (auxiliaryPoly n)).eval x := by
  by_cases h : n ≤ k
  · have hn : (n ! : ℤ) ∣ (k ! : ℤ) := by
      exact_mod_cast Nat.factorial_dvd_factorial h
    apply hn.trans
    rw [iterate_derivative_eq_factorial_smul_sum, eval_smul, nsmul_eq_mul]
    exact dvd_mul_right _ _
  · have hroot : X - C x ∣ (1 - X ^ 2 : ℤ[X]) := by
      apply dvd_iff_isRoot.mpr
      rcases hx with rfl | rfl <;> norm_num [IsRoot]
    have hpow := pow_sub_dvd_iterate_derivative_of_pow_dvd k (pow_dvd_pow_of_dvd hroot n)
    have hzero : ((X - C x) ^ (n - k) : ℤ[X]).eval x = 0 := by
      simp [zero_pow (show n - k ≠ 0 by omega)]
    exact (eval_eq_zero_of_dvd_of_eval_eq_zero hpow hzero) ▸ dvd_zero _

private lemma cosineIntegral_auxiliaryPoly (n : ℕ) :
    cosineIntegral (auxiliaryPoly n) = ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n * cos ((π / 2) * x) := by
  simp [cosineIntegral, auxiliaryPoly, Polynomial.map_pow, Polynomial.map_sub]

private lemma cosineIntegral_auxiliaryPoly_pos (n : ℕ) : 0 < cosineIntegral (auxiliaryPoly n) := by
  rw [cosineIntegral_auxiliaryPoly]
  refine integral_pos (by norm_num) (by fun_prop) ?_ ⟨0, by simp, by simp⟩
  intro x hx
  have hx₁ := hx.1.le
  have hx₂ := hx.2
  have hs : 0 ≤ 1 - x ^ 2 := by
    simpa [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le] using And.intro hx₁ hx₂
  apply mul_nonneg (pow_nonneg hs _) (cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
  · nlinarith [mul_nonneg pi_pos.le (show 0 ≤ x + 1 by linarith)]
  · nlinarith [mul_nonneg pi_pos.le (show 0 ≤ 1 - x by linarith)]

private lemma cosineIntegral_auxiliaryPoly_le (n : ℕ) : cosineIntegral (auxiliaryPoly n) ≤ 2 := by
  rw [← norm_of_nonneg (cosineIntegral_auxiliaryPoly_pos n).le, cosineIntegral_auxiliaryPoly]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by norm_num)
  intro x hx
  have h : x ∈ Set.Ioc (-1 : ℝ) 1 := by simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hx
  have hs : 0 ≤ 1 - x ^ 2 := by
    simpa [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le] using And.intro h.1.le h.2
  rw [norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hs]
  refine mul_le_one₀ (pow_le_one₀ hs ?_) (abs_nonneg _) (abs_cos_le_one _)
  linarith [sq_nonneg x]

private lemma irrational_half_pi_squared : Irrational ((π / 2) ^ 2) := by
  rintro ⟨r, hr⟩
  change (r : ℝ) = (π / 2) ^ 2 at hr
  have hb : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hab : (r.num : ℝ) = ((r.den : ℤ) : ℝ) * (π / 2) ^ 2 := by
    rw [Rat.cast_def] at hr
    rw [Int.cast_natCast, mul_comm]
    exact (div_eq_iff hb.ne').mp hr
  have ha : (0 : ℝ) < r.num := by
    rw [hab, Int.cast_natCast]
    positivity
  have hlim : Tendsto (fun n : ℕ => (π / 2) * (r.num : ℝ) ^ (n + 1) * 2 / n !)
      atTop (nhds 0) := by
    have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (r.num : ℝ)).const_mul
      ((π / 2) * (r.num : ℝ) * 2)
    simp only [mul_zero] at h
    refine h.congr (fun n => ?_)
    rw [_root_.pow_succ]
    ring
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  have hdegree : (auxiliaryPoly n).natDegree ≤ n * 2 := by
    apply natDegree_pow_le_of_le
    exact (natDegree_sub_le _ _).trans (by simp)
  have hvanish : derivative^[2 * (n + 1)] (auxiliaryPoly n) = 0 :=
    iterate_derivative_eq_zero (by omega)
  obtain ⟨z, hz⟩ := cosineIntegral_integer hab (n !) (n + 1) hvanish
    (fun k => dvd_add (factorial_dvd_eval_derivative n k (Or.inl rfl))
      (factorial_dvd_eval_derivative n k (Or.inr rfl)))
  have hzR : (z : ℝ) = (π / 2) * (r.num : ℝ) ^ (n + 1) * cosineIntegral (auxiliaryPoly n) / n ! := by
    apply (eq_div_iff (by positivity)).mpr
    rwa [mul_comm (z : ℝ)]
  have hzpos : (0 : ℝ) < z := by
    rw [hzR]
    have := cosineIntegral_auxiliaryPoly_pos n
    positivity
  have hzlt : (z : ℝ) < 1 := by
    apply lt_of_le_of_lt ?_ hn
    rw [hzR]
    gcongr
    exact cosineIntegral_auxiliaryPoly_le n
  have hzpos' : (0 : ℤ) < z := by exact_mod_cast hzpos
  have hzlt' : z < (1 : ℤ) := by exact_mod_cast hzlt
  omega

private lemma irrational_pi_squared : Irrational (π ^ 2) := by
  apply Irrational.of_div_natCast 4
  convert irrational_half_pi_squared using 1
  push_cast
  ring

end OMA.P331641

open OMA.P331641 in
theorem OMA.solution : type_of% @OMA.S_mo_331641.main := by
  refine ⟨irrational_pi, irrational_pi_squared, ?_⟩
  rw [hasSum_zeta_two.tsum_eq]
  exact irrational_pi_squared.div_natCast (m := 6) (by decide)
