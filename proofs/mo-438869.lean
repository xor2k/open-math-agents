import OMAStatements.S_mo_438869
import Mathlib

namespace OMA.P_mo_438869

open Polynomial Finset

/-! Exact low coefficients by iterated multiplication with `1 - X ^ j`. -/

/-- Coefficients `0, ..., 5` of `P * (1 - X ^ j)` from those of `P`. -/
def step (j : ℕ) (v : List ℤ) : List ℤ :=
  (List.range 6).map (fun k => v.getD k 0 - if j ≤ k then v.getD (k - j) 0 else 0)

/-- `v` lists the coefficients `0, ..., 5` of `P`. -/
def Rep (P : ℤ[X]) (v : List ℤ) : Prop := ∀ k < 6, P.coeff k = v.getD k 0

lemma step_getD (j : ℕ) (v : List ℤ) (k : ℕ) (hk : k < 6) :
    (step j v).getD k 0 = v.getD k 0 - if j ≤ k then v.getD (k - j) 0 else 0 := by
  unfold step
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

lemma rep_step {P : ℤ[X]} {v : List ℤ} (h : Rep P v) (j : ℕ) :
    Rep (P * (1 - X ^ j)) (step j v) := by
  intro k hk
  rw [step_getD j v k hk, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', h k hk]
  split_ifs with hj
  · rw [h (k - j) (by omega)]
  · rfl

lemma rep_pow {P : ℤ[X]} {v : List ℤ} (h : Rep P v) (j t : ℕ) :
    Rep (P * (1 - X ^ j) ^ t) ((step j)^[t] v) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact rep_step ih j

/-- Coefficients `0, ..., 5` of the partial products. -/
def comp : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0, 0]
  | n + 1 => (step (n + 1))^[24] (comp n)

lemma rep_comp (n : ℕ) :
    Rep (∏ m ∈ range n, ((1 : ℤ[X]) - X ^ (m + 1)) ^ 24) (comp n) := by
  induction n with
  | zero =>
    intro k hk
    simp only [prod_range_zero, comp, coeff_one]
    interval_cases k <;> rfl
  | succ n ih =>
    rw [prod_range_succ]
    exact rep_pow ih (n + 1) 24

lemma tau_val (n : ℕ) (hn : n < 6) : OMA.S_mo_438869.tauSucc n = (comp n).getD n 0 :=
  rep_comp n n hn

lemma comp_vals : (comp 0).getD 0 0 = 1 ∧ (comp 1).getD 1 0 = -24 ∧ (comp 2).getD 2 0 = 252 ∧
    (comp 3).getD 3 0 = -1472 ∧ (comp 4).getD 4 0 = 4830 ∧ (comp 5).getD 5 0 = -6048 := by
  decide +kernel

/-! A crude bound for all coefficients. -/

/-- Coefficientwise domination. -/
def Dom (P Q : ℝ[X]) : Prop := ∀ k, |P.coeff k| ≤ Q.coeff k

lemma dom_mul {P Q P' Q' : ℝ[X]} (h : Dom P Q) (h' : Dom P' Q') : Dom (P * P') (Q * Q') := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

lemma dom_one : Dom 1 1 := by
  intro k
  rw [coeff_one]
  split_ifs <;> simp

lemma dom_pow {P Q : ℝ[X]} (h : Dom P Q) (t : ℕ) : Dom (P ^ t) (Q ^ t) := by
  induction t with
  | zero => simpa using dom_one
  | succ t ih => rw [pow_succ, pow_succ]; exact dom_mul ih h

lemma dom_prod (n : ℕ) (P Q : ℕ → ℝ[X]) (h : ∀ m, Dom (P m) (Q m)) :
    Dom (∏ m ∈ range n, P m) (∏ m ∈ range n, Q m) := by
  induction n with
  | zero => simpa using dom_one
  | succ n ih => rw [prod_range_succ, prod_range_succ]; exact dom_mul ih (h n)

lemma dom_factor (j : ℕ) (hj : 1 ≤ j) : Dom ((1 : ℝ[X]) - X ^ j) (1 + X ^ j) := by
  intro k
  rw [coeff_sub, coeff_add, coeff_one, coeff_X_pow]
  split_ifs with h1 h2 h2 <;> first | omega | simp

lemma coeff_le_eval (Q : ℝ[X]) (hQ : ∀ k, 0 ≤ Q.coeff k) (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    Q.coeff n * x ^ n ≤ Q.eval x := by
  rw [eval_eq_sum_range]
  by_cases hn : n < Q.natDegree + 1
  · exact single_le_sum (f := fun i => Q.coeff i * x ^ i)
      (fun i _ => mul_nonneg (hQ i) (pow_nonneg hx i)) (mem_range.mpr hn)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact sum_nonneg fun i _ => mul_nonneg (hQ i) (pow_nonneg hx i)

lemma geom_le (n : ℕ) : ∑ m ∈ range n, ((1 : ℝ) / 5) ^ (m + 1) ≤ 1 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∀ n : ℕ, ∑ m ∈ range n, ((1 : ℝ) / 5) ^ (m + 1) = (1 - (1 / 5) ^ n) / 4 := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [sum_range_succ, ihn]; ring
    rw [key]
    have : (0 : ℝ) ≤ (1 / 5) ^ (n + 1) := by positivity
    linarith

lemma exp_six_le : Real.exp 6 ≤ 404 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc Real.exp 1 ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 := pow_le_pow_left₀ h0 h.le 6
    _ ≤ 404 := by norm_num

lemma tau_bound (n : ℕ) : |(OMA.S_mo_438869.tauSucc n : ℝ)| ≤ 404 * 5 ^ n := by
  set P : ℝ[X] := ∏ m ∈ range n, ((1 : ℝ[X]) - X ^ (m + 1)) ^ 24
  set Q : ℝ[X] := ∏ m ∈ range n, ((1 : ℝ[X]) + X ^ (m + 1)) ^ 24
  have hcast : (OMA.S_mo_438869.tauSucc n : ℝ) = P.coeff n := by
    unfold OMA.S_mo_438869.tauSucc
    rw [show ∀ c : ℤ, (c : ℝ) = Int.castRingHom ℝ c from fun _ => rfl, ← coeff_map]
    simp [P, Polynomial.map_prod, Polynomial.map_pow]
  have hdom : Dom P Q := dom_prod n _ _ fun m => dom_pow (dom_factor (m + 1) (by omega)) 24
  have hQ : ∀ k, 0 ≤ Q.coeff k := fun k => (abs_nonneg _).trans (hdom k)
  have hev : Q.eval (1 / 5) ≤ 404 := by
    simp only [Q, eval_prod, eval_pow, eval_add, eval_one, eval_X]
    calc ∏ m ∈ range n, (1 + (1 / 5 : ℝ) ^ (m + 1)) ^ 24
        ≤ ∏ m ∈ range n, Real.exp (24 * (1 / 5 : ℝ) ^ (m + 1)) := by
          refine prod_le_prod (fun _ _ => by positivity) fun m _ => ?_
          have hy := Real.add_one_le_exp ((1 / 5 : ℝ) ^ (m + 1))
          calc (1 + (1 / 5 : ℝ) ^ (m + 1)) ^ 24 ≤ (Real.exp ((1 / 5 : ℝ) ^ (m + 1))) ^ 24 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 24
            _ = Real.exp (24 * (1 / 5 : ℝ) ^ (m + 1)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (24 * ∑ m ∈ range n, (1 / 5 : ℝ) ^ (m + 1)) := by
          rw [← Real.exp_sum, mul_sum]
      _ ≤ Real.exp 6 := by
          apply Real.exp_le_exp.mpr
          have := geom_le n
          linarith
      _ ≤ 404 := exp_six_le
  have h1 := coeff_le_eval Q hQ (1 / 5) (by norm_num) n
  have h2 := hdom n
  rw [hcast]
  have h5 : (0 : ℝ) < (1 / 5) ^ n := by positivity
  have h6 : ((1 : ℝ) / 5) ^ n * 5 ^ n = 1 := by rw [← mul_pow]; norm_num
  have : |P.coeff n| * (1 / 5) ^ n ≤ 404 := by nlinarith
  nlinarith

end OMA.P_mo_438869

open Polynomial Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438869.main) := by
  rintro ⟨D, r, -, -, h⟩
  have hq : ‖(-1 / 300 : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg, norm_one]
    norm_num
  have hs := h (-1 / 300) hq
  set P := ∏ d ∈ D, (∏' m : ℕ, (1 - (-1 / 300 : ℂ) ^ (d * (m + 1)))) ^ (r d) with hP
  set b : ℕ → ℝ := fun n => (OMA.S_mo_438869.tauSucc n : ℝ) ^ 2 * (-1 / 300 : ℝ) ^ n with hbdef
  have hfun : (fun n : ℕ => (OMA.S_mo_438869.tauSucc n : ℂ) ^ 2 * (-1 / 300 : ℂ) ^ n) =
      fun n => ((b n : ℝ) : ℂ) := by
    funext n
    simp [b]
  rw [hfun] at hs
  have hre : HasSum b P.re := by
    have := Complex.hasSum_re hs
    simpa using this
  -- the product is a nonnegative real number
  have hPnn : 0 ≤ P.re := by
    have hT : ∀ d ∈ D, ∃ t : ℝ, 0 ≤ t ∧
        (∏' m : ℕ, (1 - (-1 / 300 : ℂ) ^ (d * (m + 1)))) = (t : ℂ) := by
      intro d _
      have hfac : ∀ m : ℕ, (1 - (-1 / 300 : ℂ) ^ (d * (m + 1))) =
          ((1 - (-1 / 300 : ℝ) ^ (d * (m + 1)) : ℝ) : ℂ) := by
        intro m; push_cast; ring
      have hfac0 : ∀ m : ℕ, (0 : ℝ) ≤ 1 - (-1 / 300 : ℝ) ^ (d * (m + 1)) := by
        intro m
        have : |(-1 / 300 : ℝ) ^ (d * (m + 1))| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (by norm_num [abs_div])
        linarith [le_abs_self ((-1 / 300 : ℝ) ^ (d * (m + 1)))]
      open scoped ComplexOrder in
      have hnn : (0 : ℂ) ≤ ∏' m : ℕ, (1 - (-1 / 300 : ℂ) ^ (d * (m + 1))) := by
        apply tprod_nonneg
        intro m
        rw [hfac m]
        exact Complex.zero_le_real.mpr (hfac0 m)
      open scoped ComplexOrder in
      refine ⟨(∏' m : ℕ, (1 - (-1 / 300 : ℂ) ^ (d * (m + 1)))).re, ?_, ?_⟩
      · exact (Complex.nonneg_iff.mp hnn).1
      · exact Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hnn)
    choose! t ht0 hteq using hT
    have : P = ((∏ d ∈ D, t d ^ (r d) : ℝ) : ℂ) := by
      rw [hP, Complex.ofReal_prod]
      refine prod_congr rfl fun d hd => ?_
      rw [hteq d hd, Complex.ofReal_zpow]
    rw [this, Complex.ofReal_re]
    exact prod_nonneg fun d hd => zpow_nonneg (ht0 d hd) _
  -- the series is negative
  have hb : ∀ n, b n ≤ 163216 * (1 / 12) ^ n := by
    intro n
    have h1 := OMA.P_mo_438869.tau_bound n
    have h2 : (OMA.S_mo_438869.tauSucc n : ℝ) ^ 2 ≤ (404 * 5 ^ n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (-1 / 300 : ℝ) ^ n ≤ (1 / 300) ^ n := by
      refine (le_abs_self _).trans ?_
      rw [abs_pow]; norm_num [abs_div]
    have h4 : ((5 : ℝ) ^ n) ^ 2 * (1 / 300) ^ n = (1 / 12) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
    have h5 : (0 : ℝ) ≤ (1 / 300) ^ n := by positivity
    calc b n = (OMA.S_mo_438869.tauSucc n : ℝ) ^ 2 * (-1 / 300 : ℝ) ^ n := rfl
      _ ≤ (OMA.S_mo_438869.tauSucc n : ℝ) ^ 2 * (1 / 300) ^ n :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ ≤ (404 * 5 ^ n) ^ 2 * (1 / 300) ^ n := mul_le_mul_of_nonneg_right h2 h5
      _ = 163216 * (((5 : ℝ) ^ n) ^ 2 * (1 / 300) ^ n) := by ring
      _ = 163216 * (1 / 12) ^ n := by rw [h4]
  have hsplit := hre.summable.sum_add_tsum_nat_add 6
  have htail : ∑' i, b (i + 6) ≤ ∑' i : ℕ, 163216 * (1 / 12 : ℝ) ^ (i + 6) := by
    refine Summable.tsum_le_tsum (fun i => hb (i + 6)) ((summable_nat_add_iff 6).mpr hre.summable) ?_
    have : Summable (fun i : ℕ => (1 / 12 : ℝ) ^ i) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (summable_nat_add_iff (f := fun i : ℕ => 163216 * (1 / 12 : ℝ) ^ i) 6).mpr
      (this.mul_left 163216)
  have hgeo : ∑' i : ℕ, 163216 * (1 / 12 : ℝ) ^ (i + 6) = 163216 * (1 / 12) ^ 6 * (1 - 1 / 12)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num), ← tsum_mul_left]
    congr 1
    funext i
    ring
  have hv := OMA.P_mo_438869.comp_vals
  have t0 := OMA.P_mo_438869.tau_val 0 (by norm_num)
  have t1 := OMA.P_mo_438869.tau_val 1 (by norm_num)
  have t2 := OMA.P_mo_438869.tau_val 2 (by norm_num)
  have t3 := OMA.P_mo_438869.tau_val 3 (by norm_num)
  have t4 := OMA.P_mo_438869.tau_val 4 (by norm_num)
  have t5 := OMA.P_mo_438869.tau_val 5 (by norm_num)
  rw [hv.1] at t0
  rw [hv.2.1] at t1
  rw [hv.2.2.1] at t2
  rw [hv.2.2.2.1] at t3
  rw [hv.2.2.2.2.1] at t4
  rw [hv.2.2.2.2.2] at t5
  have hpart : ∑ i ∈ range 6, b i < -29 / 100 := by
    simp only [sum_range_succ, sum_range_zero, b, t0, t1, t2, t3, t4, t5]
    norm_num
  have := hre.tsum_eq
  rw [← hsplit] at this
  rw [hgeo] at htail
  norm_num at htail
  linarith
