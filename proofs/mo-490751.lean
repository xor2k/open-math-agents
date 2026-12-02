import OMAStatements.S_mo_490751

open Complex Filter Topology

namespace OMA.DirichletAbsolute

private noncomputable def coeff (c : ℂ) (n : ℕ) : ℂ :=
  c ^ (n.factorization 2)

private def index (p : ℕ × ℕ) : ℕ :=
  2 ^ p.1 * (2 * p.2 + 1) - 1

private lemma index_succ (p : ℕ × ℕ) :
    index p + 1 = 2 ^ p.1 * (2 * p.2 + 1) := by
  have hp : 0 < 2 ^ p.1 * (2 * p.2 + 1) := by positivity
  unfold index
  omega

private lemma factorization_index (p : ℕ × ℕ) :
    (index p + 1).factorization 2 = p.1 := by
  have ho : ¬ 2 ∣ 2 * p.2 + 1 := by omega
  rw [index_succ, Nat.factorization_mul (by positivity) (by omega)]
  simp [Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd ho]

private lemma index_bijective : Function.Bijective index := by
  constructor
  · intro p q h
    have hk : p.1 = q.1 := by
      rw [← factorization_index p, ← factorization_index q, h]
    have he : 2 ^ p.1 * (2 * p.2 + 1) = 2 ^ q.1 * (2 * q.2 + 1) := by
      rw [← index_succ p, ← index_succ q, h]
    rw [← hk] at he
    have hj := Nat.mul_left_cancel (by positivity) he
    exact Prod.ext hk (by omega)
  · intro n
    have hd : ¬ 2 ∣ (n + 1) / 2 ^ ((n + 1).factorization 2) :=
      Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero n)
    have hodd : Odd ((n + 1) / 2 ^ ((n + 1).factorization 2)) :=
      Nat.not_even_iff_odd.mp (fun he => hd (even_iff_two_dvd.mp he))
    obtain ⟨j, hj⟩ := odd_iff_exists_bit1.mp hodd
    refine ⟨⟨(n + 1).factorization 2, j⟩, ?_⟩
    have he := Nat.ordProj_mul_ordCompl_eq_self (n + 1) 2
    change 2 ^ ((n + 1).factorization 2) * ((n + 1) / 2 ^ ((n + 1).factorization 2))
      = n + 1 at he
    rw [hj] at he
    have hi := index_succ ((n + 1).factorization 2, j)
    exact Nat.add_right_cancel (hi.trans he)

private noncomputable def q (s : ℂ) : ℂ := (2 : ℂ) ^ (-s)

private lemma nat_mul_cpow (m n : ℕ) (s : ℂ) :
    ((m * n : ℕ) : ℂ) ^ s = (m : ℂ) ^ s * (n : ℂ) ^ s := by
  simpa using Complex.mul_cpow_ofReal_nonneg (a := (m : ℝ)) (b := (n : ℝ))
    (by positivity) (by positivity) s

private lemma nat_pow_cpow (m k : ℕ) (s : ℂ) :
    ((m ^ k : ℕ) : ℂ) ^ s = ((m : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, nat_mul_cpow, ih, pow_succ]

private lemma odd_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ => ((2 * j + 1 : ℕ) : ℂ) ^ (-s))
      (riemannZeta s * (1 - q s)) := by
  let f := LSeries.term (1 : ℕ → ℂ) s
  have hζ : HasSum f (riemannZeta s) := LSeriesHasSum_one hs
  have hEven : HasSum (fun j => f (2 * j)) (q s * riemannZeta s) := by
    refine (hζ.mul_left (q s)).congr_fun ?_
    intro j
    by_cases hj : j = 0
    · simp [hj, f]
    · have hj' : 2 * j ≠ 0 := Nat.mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hj
      simp only [f, LSeries.term_of_ne_zero hj', LSeries.term_of_ne_zero hj, Pi.one_apply,
        one_div]
      rw [← Complex.cpow_neg, nat_mul_cpow, ← Complex.cpow_neg, Nat.cast_ofNat, q]
  have hOdd := (hζ.summable.comp_injective
    (i := fun j : ℕ => 2 * j + 1) (by intro m n h; change 2 * m + 1 = 2 * n + 1 at h; omega)).hasSum
  have he := (hEven.even_add_odd hOdd).unique hζ
  have ho : HasSum (fun j => f (2 * j + 1)) (riemannZeta s * (1 - q s)) := by
    have hv : riemannZeta s * (1 - q s) = ∑' j : ℕ, f (2 * j + 1) := by
      change q s * riemannZeta s + (∑' j : ℕ, f (2 * j + 1)) = riemannZeta s at he
      linear_combination -he
    rw [hv]
    exact hOdd
  refine ho.congr_fun ?_
  intro j
  rw [show f (2 * j + 1) = 1 / (((2 * j + 1 : ℕ) : ℂ) ^ s) by
    simp [f]]
  rw [one_div, Complex.cpow_neg]

private noncomputable def continuation (c s : ℂ) : ℂ :=
  riemannZeta s * (1 - q s) / (1 - c * q s)

private lemma term_index (c s : ℂ) (p : ℕ × ℕ) :
    LSeries.term (coeff c) s (index p + 1) =
      (c * q s) ^ p.1 * ((2 * p.2 + 1 : ℕ) : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _), coeff, factorization_index,
    div_eq_mul_inv, ← Complex.cpow_neg,
    show (index p).succ = 2 ^ p.1 * (2 * p.2 + 1) from index_succ p,
    nat_mul_cpow, nat_pow_cpow, mul_pow]
  simp only [q, Nat.cast_ofNat, mul_assoc]

private lemma geometric_mul_hasSum {r : ℂ} {odd : ℕ → ℂ} {z : ℂ} (hr : ‖r‖ < 1) (ho : HasSum odd z) :
    HasSum (fun p : ℕ × ℕ => r ^ p.1 * odd p.2) ((1 - r)⁻¹ * z) := by
  have hgeom : HasSum (fun k : ℕ => r ^ k) (1 - r)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hr
  have hf := summable_norm_geometric_of_norm_lt_one hr
  have hg : Summable (fun j => ‖odd j‖) := ho.summable.norm
  have hp : Summable (fun p : ℕ × ℕ => r ^ p.1 * odd p.2) :=
    summable_mul_of_summable_norm hf hg
  exact hgeom.mul ho hp

private lemma series_hasSum {c s : ℂ} (hc : ‖c‖ = 2) (hs : 1 < s.re) :
    LSeriesHasSum (coeff c) s (continuation c s) := by
  have hq : ‖q s‖ < (2 : ℝ)⁻¹ := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show (-s.re : ℝ) < -1 by linarith)
    change ‖((2 : ℝ) : ℂ) ^ (-s)‖ < _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    simpa only [Real.rpow_neg_one] using h
  have hcq : ‖c * q s‖ < 1 := by
    rw [norm_mul, hc]
    linarith
  have hprod := geometric_mul_hasSum hcq (odd_hasSum hs)
  have hvalue : (1 - c * q s)⁻¹ * (riemannZeta s * (1 - q s)) = continuation c s := by
    rw [continuation, div_eq_mul_inv]
    exact mul_comm _ _
  rw [hvalue] at hprod
  let e := Equiv.ofBijective index index_bijective
  have hshift : HasSum (fun n => LSeries.term (coeff c) s (n + 1)) (continuation c s) :=
    (e.hasSum_iff (f := fun n => LSeries.term (coeff c) s (n + 1))
      (a := continuation c s)).mp (hprod.congr_fun (term_index c s))
  exact (hasSum_nat_add_iff' (f := LSeries.term (coeff c) s)
    (g := continuation c s) 1).mp (by simpa using hshift)

private lemma continuation_orders :
    MeromorphicAt (continuation (-2)) 1 ∧
      meromorphicOrderAt (continuation (-2)) 1 = ((-1 : ℤ) : WithTop ℤ) ∧
    MeromorphicAt (continuation 2) 1 ∧
      meromorphicOrderAt (continuation 2) 1 = ((-2 : ℤ) : WithTop ℤ) := by
  have hEq : (fun s : ℂ => (s - 1)⁻¹ * riemannZeta₁ s) =ᶠ[𝓝[≠] (1 : ℂ)] riemannZeta := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (riemannZeta_eq_inv_sub_mul hs).symm
  have hζ : MeromorphicAt riemannZeta 1 := by
    apply MeromorphicAt.congr _ hEq
    exact ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
      (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt
  have hζorder : meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
    apply (meromorphicOrderAt_eq_int_iff hζ).mpr
    refine ⟨riemannZeta₁, differentiable_riemannZeta₁.analyticAt 1, by simp,
      ?_⟩
    filter_upwards [hEq.symm] with z hz
    simpa only [zpow_neg_one, smul_eq_mul] using hz
  have q_one : q 1 = (2 : ℂ)⁻¹ := by simp [q, Complex.cpow_neg]
  have hq : AnalyticAt ℂ q 1 := by
    apply Differentiable.analyticAt
    exact (differentiable_id.neg).const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
  have hnonzero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (hne : f 1 ≠ 0) :
      meromorphicOrderAt f 1 = 0 := by
    rw [hf.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hne)]
    rfl
  have hnum : AnalyticAt ℂ (fun s => 1 - q s) 1 := analyticAt_const.sub hq
  have hnumOrder : meromorphicOrderAt (fun s => 1 - q s) 1 = 0 :=
    hnonzero hnum (by norm_num [q_one])
  have hden (c : ℂ) : AnalyticAt ℂ (fun s => 1 - c * q s) 1 :=
    analyticAt_const.sub (analyticAt_const.mul hq)
  have hneg : meromorphicOrderAt (fun s => 1 - (-2) * q s) 1 = 0 :=
    hnonzero (hden (-2)) (by norm_num [q_one])
  -- Adapted from `factor_order` in proofs/mo-121148.lean.
  have hpos : meromorphicOrderAt (fun s => 1 - 2 * q s) 1 = 1 := by
    have hdq : HasDerivAt q (q 1 * Complex.log 2 * (-1)) 1 :=
      (hasDerivAt_id (1 : ℂ)).neg.const_cpow (c := 2) (Or.inl (by norm_num))
    have hd : HasDerivAt (fun s => 1 - 2 * q s) (Complex.log 2) 1 := by
      have he : -(2 * (q 1 * Complex.log 2 * (-1))) = Complex.log 2 := by
        rw [q_one]
        ring
      rw [← he]
      exact (hdq.const_mul 2).const_sub 1
    rw [(hden 2).meromorphicOrderAt_eq,
      (hden 2).analyticOrderAt_eq_one_of_zero_deriv_ne_zero]
    · rfl
    · norm_num [q_one]
    · rw [hd.deriv, ← show ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 from
        Complex.ofReal_log (by norm_num)]
      exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hm (c : ℂ) : MeromorphicAt (continuation c) 1 :=
    (hζ.mul hnum.meromorphicAt).div (hden c).meromorphicAt
  have ho (c : ℂ) : meromorphicOrderAt (continuation c) 1 =
      ((-1 : ℤ) : WithTop ℤ) - meromorphicOrderAt (fun s => 1 - c * q s) 1 := by
    change meromorphicOrderAt ((riemannZeta * (fun s => 1 - q s)) /
      (fun s => 1 - c * q s)) 1 = _
    rw [meromorphicOrderAt_div (hζ.mul hnum.meromorphicAt) (hden c).meromorphicAt,
      meromorphicOrderAt_mul hζ hnum.meromorphicAt, hζorder, hnumOrder, add_zero]
  refine ⟨hm (-2), ?_, hm 2, ?_⟩
  · rw [ho, hneg]
    decide
  · rw [ho, hpos]
    decide

end OMA.DirichletAbsolute

open OMA.DirichletAbsolute in
theorem OMA.solution : type_of% @OMA.S_mo_490751.main := by
  have hn : ‖(-2 : ℂ)‖ = 2 := by norm_num [Complex.norm_ofNat]
  have hp : ‖(2 : ℂ)‖ = 2 := by norm_num [Complex.norm_ofNat]
  have habs : (fun n => ((‖coeff (-2) n‖ : ℝ) : ℂ)) = coeff 2 := by
    funext n
    simp [coeff, norm_pow, hn]
  obtain ⟨hf, hfo, hg, hgo⟩ := continuation_orders
  refine ⟨coeff (-2), by simp [coeff], ?_, ?_, ⟨continuation (-2), hf, hfo, ?_⟩,
    ⟨continuation 2, hg, hgo, ?_⟩⟩
  · intro m n hm hn
    simp [coeff, Nat.factorization_mul hm hn, pow_add]
  · exact fun s hs => (series_hasSum hn hs).LSeriesSummable
  · exact fun s hs => (series_hasSum hn hs).LSeries_eq.symm
  · rw [habs]
    exact fun s hs => (series_hasSum hp hs).LSeries_eq.symm
