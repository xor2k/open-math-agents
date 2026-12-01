import OMAStatements.S_mo_163302

namespace OMA_mo_163302

open Complex Filter OMA.S_mo_163302
open scoped Topology

/-- The logarithmic double series is absolutely convergent by a product of geometric bounds. -/
private theorem hasProd_exp_neg_lambert {b q : ℂ} (hb : ‖b‖ < 1) (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ => 1 - b * q ^ k) (exp (-lambert b q)) := by
  let term (m k : ℕ) : ℂ := (b * q ^ k) ^ (m + 1) / (m + 1)
  have hgeomB : Summable (fun m : ℕ => ‖b‖ ^ (m + 1)) := by
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_right ‖b‖
  have hgeomQ : Summable (fun k : ℕ => ‖q‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have habs : Summable (Function.uncurry term) := by
    refine (hgeomB.mul_of_nonneg hgeomQ (fun _ => by positivity)
      (fun _ => by positivity)).of_norm_bounded ?_
    rintro ⟨m, k⟩
    change ‖(b * q ^ k) ^ (m + 1) / ((m : ℂ) + 1)‖ ≤ ‖b‖ ^ (m + 1) * ‖q‖ ^ k
    have hcast : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by simp
    rw [hcast, norm_div, Complex.norm_natCast]
    simp only [norm_pow, norm_mul, mul_pow, ← pow_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ‖b‖ ^ (m + 1) * ‖q‖ ^ (k * (m + 1)) :=
        div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg m))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right k (Nat.succ_pos m)))
        (by positivity)
  have harg (k : ℕ) : ‖b * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg b) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hb
  have hrow (k : ℕ) : HasSum (fun m => term m k) (-log (1 - b * q ^ k)) :=
    hasSum_taylorSeries_neg_log' (harg k)
  have hcol (m : ℕ) : HasSum (term m)
      (b ^ (m + 1) / (m + 1) * (1 - q ^ (m + 1))⁻¹) := by
    have hpow : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow, pow_succ]
      exact (mul_le_of_le_one_left (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
    refine ((hasSum_geometric_of_norm_lt_one hpow).mul_left
      (b ^ (m + 1) / (m + 1))).congr_fun ?_
    intro k
    simp only [term, mul_pow, ← pow_mul, Nat.mul_comm k (m + 1)]
    ring
  have hsum : HasSum (Function.uncurry term) (lambert b q) := by
    have heq : lambert b q = ∑' p, Function.uncurry term p :=
      (habs.hasSum.prod_fiberwise hcol).tsum_eq
    exact heq ▸ habs.hasSum
  have hswap : HasSum (fun p : ℕ × ℕ => term p.2 p.1) (lambert b q) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsum
  have hlogs : HasSum (fun k : ℕ => log (1 - b * q ^ k)) (-lambert b q) := by
    simpa only [neg_neg] using (hswap.prod_fiberwise hrow).neg
  refine Complex.hasProd_of_hasSum_log (fun k => ?_) hlogs
  intro hz
  have heq := sub_eq_zero.mp hz
  exact (harg k).ne (by rw [← heq, norm_one])

/-- A finite prefix retains any zero factors it contains. -/
private theorem poch_split (a q : ℂ) (N : ℕ) {c : ℂ}
    (h : HasProd (fun k : ℕ => 1 - (a * q ^ N) * q ^ k) c) :
    poch a q = initial a q N * c := by
  have htail : HasProd (fun k : ℕ => 1 - a * q ^ (k + N)) c := by
    refine h.congr_fun fun k => ?_
    rw [pow_add, mul_comm (q ^ k), mul_assoc]
  exact (HasProd.prod_range_mul (f := fun k : ℕ => 1 - a * q ^ k) (k := N) htail).tprod_eq

private theorem eventually_norm_mul_pow_lt_one (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∀ᶠ N : ℕ in atTop, ‖a * q ^ N‖ < 1 := by
  have h : Tendsto (fun N : ℕ => ‖a * q ^ N‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, norm_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul a).norm
  exact h.eventually_lt_const zero_lt_one

end OMA_mo_163302

open Complex Filter OMA.S_mo_163302 OMA_mo_163302 in
theorem OMA.solution : type_of% @OMA.S_mo_163302.main := by
  intro a z q Q
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one zero_lt_one z.im_pos
  have hQ : ‖Q‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one zero_lt_one (ModularGroup.S • z).im_pos
  refine ⟨(eventually_norm_mul_pow_lt_one a hq).and (eventually_norm_mul_pow_lt_one a hQ), ?_⟩
  intro N hb hc
  have hqtail := hasProd_exp_neg_lambert hb hq
  have hQtail := hasProd_exp_neg_lambert hc hQ
  have hqsplit := poch_split a q N hqtail
  have hQsplit := poch_split a Q N hQtail
  have hqpoch : poch (a * q ^ N) q = exp (-lambert (a * q ^ N) q) := hqtail.tprod_eq
  have hexp : exp (-lambert (a * q ^ N) q) *
      exp (lambert (a * q ^ N) q - lambert (a * Q ^ N) Q) =
      exp (-lambert (a * Q ^ N) Q) := by
    rw [← Complex.exp_add, neg_add_eq_sub, sub_sub_cancel_left]
  constructor
  · rw [hQsplit, hqpoch, mul_assoc, hexp]
  · rw [hQsplit, hqsplit, ← hexp]
    ac_rfl
