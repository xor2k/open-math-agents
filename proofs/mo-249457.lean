import OMAStatements.S_mo_249457

open OMA.S_mo_249457
open scoped Interval

namespace MO249457Proof

def test (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x) ^ (n + 2) - (1 - x)

lemma testSmooth (n : ℕ) : ContDiff ℝ ⊤ (test n) := by
  unfold test
  fun_prop

lemma linearDeriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
  change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - id) (-1) x
  simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)

lemma shiftedPowerDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - y) ^ (n + 2))
      (-((n : ℝ) + 2) * (1 - x) ^ (n + 1)) x := by
  convert (linearDeriv x).pow (n + 2) using 1 <;> try rfl
  norm_num [show n + 2 - 1 = n + 1 by omega]
  ring

lemma testDeriv (n : ℕ) (x : ℝ) :
    deriv (test n) x = 1 - ((n : ℝ) + 2) * (1 - x) ^ (n + 1) := by
  change deriv ((fun y : ℝ => (1 - y) ^ (n + 2)) - (fun y : ℝ => 1 - y)) x = _
  rw [((shiftedPowerDeriv n x).sub (linearDeriv x)).deriv]
  ring

lemma powerIntegral (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (1 - x) ^ (n + 1)) = 1 / ((n : ℝ) + 2) := by
  have hc : Continuous (fun x : ℝ => (1 - x) ^ (n + 1)) := by fun_prop
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => -((1 - x) ^ (n + 2)) / ((n : ℝ) + 2))
    (a := 0) (b := 1)
    (fun x _ => by
      convert (shiftedPowerDeriv n x).neg.div_const ((n : ℝ) + 2) using 1 <;> try rfl
      field_simp [hn])
    (hc.intervalIntegrable 0 1)
  simpa [neg_div] using he

lemma pointwise (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    test n x ^ 2 + deriv (test n) x ^ 2 ≤
      2 + ((n : ℝ) + 2) ^ 2 * (1 - x) ^ (n + 1) := by
  have ht0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have ht1 : 1 - x ≤ 1 := by linarith [hx.1]
  have hp0 (k : ℕ) : 0 ≤ (1 - x) ^ k := pow_nonneg ht0 _
  have hp1 (k : ℕ) : (1 - x) ^ k ≤ 1 := pow_le_one₀ ht0 ht1
  have hu : test n x ^ 2 ≤ 1 := by
    have hl : -(1 : ℝ) ≤ test n x := by unfold test; linarith [hp0 (n + 2)]
    have hr : test n x ≤ 1 := by unfold test; linarith [hp1 (n + 2)]
    simpa only [one_pow] using sq_le_sq' hl hr
  have ha : 0 ≤ ((n : ℝ) + 2) := by positivity
  let p := (1 - x) ^ (n + 1)
  have hprod : 0 ≤ ((n : ℝ) + 2) * p := mul_nonneg ha (hp0 _)
  have hsq : p ^ 2 ≤ p := by
    simpa [pow_two] using (mul_le_mul_of_nonneg_left (hp1 (n + 1)) (hp0 (n + 1)))
  have hb := mul_le_mul_of_nonneg_left hsq (sq_nonneg ((n : ℝ) + 2))
  rw [testDeriv]
  change test n x ^ 2 + (1 - ((n : ℝ) + 2) * p) ^ 2 ≤ 2 + ((n : ℝ) + 2) ^ 2 * p
  linarith [show test n x ^ 2 + (1 - ((n : ℝ) + 2) * p) ^ 2 =
    test n x ^ 2 + 1 - 2 * (((n : ℝ) + 2) * p) + ((n : ℝ) + 2) ^ 2 * p ^ 2 by ring]

lemma sobolevBound (n : ℕ) : sobolevSq (test n) ≤ (n : ℝ) + 4 := by
  have hleft : Continuous (fun x : ℝ => test n x ^ 2 + deriv (test n) x ^ 2) := by
    simp only [testDeriv, test]
    fun_prop
  have hp : Continuous (fun x : ℝ => ((n : ℝ) + 2) ^ 2 * (1 - x) ^ (n + 1)) := by
    fun_prop
  have hright : Continuous (fun x : ℝ => 2 + ((n : ℝ) + 2) ^ 2 * (1 - x) ^ (n + 1)) := by
    fun_prop
  calc
    sobolevSq (test n) ≤ (∫ x in (0 : ℝ)..1, 2 + ((n : ℝ) + 2) ^ 2 * (1 - x) ^ (n + 1)) :=
      intervalIntegral.integral_mono_on (by norm_num) (hleft.intervalIntegrable _ _)
        (hright.intervalIntegrable _ _) (fun x hx => pointwise n x hx)
    _ = (n : ℝ) + 4 := by
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hp.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, powerIntegral]
      simp
      field_simp
      ring

end MO249457Proof

theorem OMA.solution : type_of% @OMA.S_mo_249457.main := by
  open MO249457Proof in
  intro h
  obtain ⟨C, hC⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * max C 0)
  have h₀ : test n 0 = 0 := by simp [test]
  have h₁ : test n 1 = 0 := by simp [test]
  have hd : deriv (test n) 0 = -((n : ℝ) + 1) := by
    rw [testDeriv]
    simp
    ring
  have hbound := hC (test n) (testSmooth n) h₀ h₁
  rw [hd, neg_sq] at hbound
  have hs : 0 ≤ sobolevSq (test n) := by
    unfold sobolevSq
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have hc : C * sobolevSq (test n) ≤ max C 0 * ((n : ℝ) + 4) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hs).trans
      (mul_le_mul_of_nonneg_left (sobolevBound n) hc0)
  have hupper : max C 0 * ((n : ℝ) + 4) ≤ 4 * max C 0 * ((n : ℝ) + 1) := by
    have hh := mul_le_mul_of_nonneg_left (show (n : ℝ) + 4 ≤ 4 * ((n : ℝ) + 1) by linarith) hc0
    linarith
  have hstrict : 4 * max C 0 * ((n : ℝ) + 1) < ((n : ℝ) + 1) ^ 2 := by
    rw [pow_two]
    exact mul_lt_mul_of_pos_right (by linarith) hn1
  linarith [sq_nonneg (deriv (test n) 1)]
