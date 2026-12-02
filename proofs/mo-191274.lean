import OMAStatements.S_mo_191274

open Filter Finset
open scoped Topology

namespace OMA.S_mo_191274

/- adapted from `pP` in proofs/oeis-a076964.lean -/
private lemma two_le_p (i : ℕ) : 2 ≤ p i := by
  have hp : (Nat.nth Nat.Prime i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  unfold p
  exact_mod_cast hp.two_le

private lemma one_le_b (i : ℕ) : 1 ≤ b i := by
  fun_cases b i <;> decide

private lemma log_a_lower (k : ℕ) : (k : ℝ) * Real.log 2 ≤ Real.log (a k) := by
  have hp (i : ℕ) : 0 < p i := lt_of_lt_of_le (by norm_num) (two_le_p i)
  unfold a
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (hp i).ne')]
  calc
    (k : ℝ) * Real.log 2 = ∑ _i ∈ range k, Real.log 2 := by simp
    _ ≤ ∑ i ∈ range k, Real.log (p i ^ b i) := by
      apply sum_le_sum
      intro i _
      apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      calc
        (2 : ℝ) ≤ p i := two_le_p i
        _ = p i ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ p i ^ b i := pow_le_pow_right₀ (by linarith [two_le_p i]) (one_le_b i)

private lemma one_le_rhs (k : ℕ) (increase : Option ℕ) : 1 ≤ rhs k increase := by
  by_cases hk : k = 0
  · simp [hk, rhs, product]
  have hP : 0 < product k increase := by
    unfold product
    apply prod_pos
    intro i _
    exact sub_pos.mpr (one_lt_pow₀ (by linarith [two_le_p i]) (by omega))
  have hcast : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hpow : (product k increase ^ (1 / (k : ℝ))) ^ k = product k increase := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, one_div_mul_cancel hcast, Real.rpow_one]
  change 1 ≤ (1 + product k increase ^ (1 / (k : ℝ))) ^ k / product k increase
  apply (le_div_iff₀ hP).mpr
  rw [one_mul]
  calc
    product k increase = (product k increase ^ (1 / (k : ℝ))) ^ k := hpow.symm
    _ ≤ (1 + product k increase ^ (1 / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (Real.rpow_nonneg hP.le _) (by linarith) _

private lemma numerator_le (c : ℝ) (i : ℕ) : p i / (p i - 1) * c ≤ 2 * |c| := by
  have hp : 0 < p i - 1 := by linarith [two_le_p i]
  have hfac : p i / (p i - 1) ≤ 2 :=
    (div_le_iff₀ hp).mpr (by linarith [two_le_p i])
  calc
    p i / (p i - 1) * c ≤ p i / (p i - 1) * |c| :=
      mul_le_mul_of_nonneg_left (le_abs_self c) (div_nonneg (by linarith [two_le_p i]) hp.le)
    _ ≤ 2 * |c| := mul_le_mul_of_nonneg_right hfac (abs_nonneg c)

private lemma log_a_tendsto : Tendsto (fun k => Real.log (a k)) atTop atTop :=
  tendsto_atTop_mono log_a_lower
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num)))

end OMA.S_mo_191274

open OMA.S_mo_191274 in
theorem OMA.solution : type_of% @OMA.S_mo_191274.main := by
  intro c m hm _ _
  have hlog : Tendsto (fun n => Real.log (a (m n))) atTop atTop := log_a_tendsto.comp hm
  have hloglog : Tendsto (fun n => Real.log (Real.log (a (m n)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [hlog.eventually (eventually_gt_atTop 0),
    hloglog.eventually (eventually_gt_atTop (2 * |c|))] with n hpos hlarge
  have hden (i : ℕ) : 2 * |c| < Real.log (Real.log (a (m n)) + Real.log (p i)) :=
    hlarge.trans_le (Real.log_le_log hpos
      (le_add_of_nonneg_right (Real.log_nonneg (by linarith [two_le_p i]))))
  have hdiv (i : ℕ) (x : ℝ) (hx : x ≤ 2 * |c|) :
      x / Real.log (Real.log (a (m n)) + Real.log (p i)) < 1 := by
    have hd := hden i
    have hdpos : 0 < Real.log (Real.log (a (m n)) + Real.log (p i)) :=
      lt_of_le_of_lt (by positivity) hd
    exact (div_lt_iff₀ hdpos).mpr (by simpa using hx.trans_lt hd)
  intro q _ _
  exact ⟨(hdiv q c (by linarith [le_abs_self c, abs_nonneg c])).trans_le (one_le_rhs _ _),
    (hdiv (m n) _ (numerator_le c (m n))).trans_le (one_le_rhs _ _)⟩
