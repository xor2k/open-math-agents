import OMAStatements.S_mo_433512

open Filter
open scoped BigOperators

namespace OMA.S_mo_433512

private lemma zeta_re_limit :
    Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) atTop (nhds 1) := by
  have hSeries : Tendsto (fun s : ℝ => LSeries (1 : ℕ → ℂ) (s : ℂ))
      atTop (nhds (1 : ℂ)) := by
    simpa using LSeries.tendsto_atTop (f := (1 : ℕ → ℂ))
      (by rw [LSeries.abscissaOfAbsConv_one]; exact EReal.coe_lt_top 1)
  have hz : Tendsto (fun s : ℝ => riemannZeta (s : ℂ)) atTop (nhds (1 : ℂ)) := by
    refine hSeries.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    exact LSeries_one_eq_riemannZeta (by simpa using hs)
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto (1 : ℂ)).comp hz

private lemma reciprocal_power_limit {x : ℝ} (hx : 1 < x) :
    Tendsto (fun s : ℝ => 1 / x ^ s) atTop (nhds 0) := by
  simpa only [one_div] using! (tendsto_rpow_atTop_of_base_gt_one x hx).inv_tendsto_atTop

private lemma factor_term_limit {i q : ℕ} (hi : 2 ≤ i) (hq : q ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2)
      atTop (nhds (if q = i then 1 else 0)) := by
  have hi' : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
  have hhalf : Tendsto (fun s : ℝ => s / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hrecip : Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ (s / 2)) atTop (nhds 0) :=
    (reciprocal_power_limit hi').comp hhalf
  have hratio : Tendsto (fun s : ℝ => ((q : ℝ) / i) ^ (s / 2)) atTop
      (nhds (if q = i then 1 else 0)) := by
    rcases eq_or_lt_of_le hq with rfl | hlt
    · have hinz : (q : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans hi')
      simp [hinz]
    · rw [if_neg hlt.ne]
      have hlt' : (q : ℝ) < i := by exact_mod_cast hlt
      have hnonneg : (0 : ℝ) ≤ (q : ℝ) / i := by positivity
      exact (tendsto_rpow_atTop_of_base_lt_one ((q : ℝ) / i)
        ((by norm_num : (-1 : ℝ) < 0).trans_le hnonneg)
        ((div_lt_one (zero_lt_one.trans hi')).2 hlt')).comp hhalf
  have hdiff := (hrecip.sub hratio).pow 2
  rw [show (0 - (if q = i then 1 else 0) : ℝ) ^ 2 = (if q = i then 1 else 0) by
    split <;> norm_num] at hdiff
  -- Absorb the weight into the square to obtain powers of bases at most one.
  refine hdiff.congr fun s => ?_
  rw [Real.div_rpow (by positivity : 0 ≤ (q : ℝ)) (by positivity : 0 ≤ (i : ℝ)),
    ← sub_div, div_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (i : ℝ)),
    show s / 2 * (2 : ℕ) = s by push_cast; ring, div_eq_mul_one_div, mul_comm]

private lemma numerator_limit (n : ℕ) :
    Tendsto
      (fun s : ℝ => ∑ i ∈ Finset.Icc 2 n,
        1 / (i : ℝ) ^ s * ((Nat.primeCounting (n / i) : ℝ) + e s i))
      atTop (nhds (Nat.primeCounting n : ℝ)) := by
  classical
  have hcount (i : ℕ) (hi : 2 ≤ i) :
      Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * (Nat.primeCounting (n / i) : ℝ))
        atTop (nhds 0) := by
    have hi' : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    simpa only [zero_mul] using (reciprocal_power_limit hi').mul_const
      (Nat.primeCounting (n / i) : ℝ)
  have hfactor (i : ℕ) (hi : 2 ≤ i) :
      Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * e s i)
        atTop (nhds (if i.Prime then 1 else 0)) := by
    have h : Tendsto
        (fun s : ℝ => ∑ q ∈ i.primeFactors, 1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2)
        atTop (nhds (∑ q ∈ i.primeFactors, if q = i then (1 : ℝ) else 0)) := by
      refine tendsto_finsetSum _ fun q hq => factor_term_limit hi ?_
      exact Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hq).2.1
    have hi0 : i ≠ 0 := by omega
    simpa [Finset.sum_ite_eq', hi0, ← Finset.mul_sum, e] using h
  have hprimes : (Finset.Icc 2 n).filter Nat.Prime = Nat.primesLE n := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨hp', hprime⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hp').2, hprime⟩
    · -- adapted from `OMA.pc367997` in proofs/mo-367997.lean
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩, hp.2⟩
  have hsum : (∑ i ∈ Finset.Icc 2 n, if i.Prime then (1 : ℝ) else 0) =
      (Nat.primeCounting n : ℝ) := by
    rw [← Finset.sum_filter, hprimes]
    simp [Nat.primesLE_card_eq_primeCounting]
  rw [← hsum]
  refine tendsto_finsetSum _ fun i hi => ?_
  have hi' := (Finset.mem_Icc.mp hi).1
  simpa only [mul_add, zero_add] using (hcount i hi').add (hfactor i hi')

end OMA.S_mo_433512

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n _
  have hden : Tendsto (fun s : ℝ => 2 * (riemannZeta (s : ℂ)).re - 1) atTop (nhds 1) := by
    convert (S_mo_433512.zeta_re_limit.const_mul 2).sub_const 1 using 1
    norm_num
  have hscale : Tendsto (fun s : ℝ => 1 / (2 * (riemannZeta (s : ℂ)).re - 1))
      atTop (nhds 1) := by
    simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
  simpa only [one_mul] using hscale.mul (S_mo_433512.numerator_limit n)
