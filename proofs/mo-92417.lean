import OMAStatements.S_mo_92417
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace OMA.Helper
open OMA.S_mo_92417

noncomputable def fr (n : ℕ) : ℝ :=
  if n = 0 then 0 else (Real.sqrt n)⁻¹ - (Real.sqrt ((n:ℝ) + 1))⁻¹

lemma fr_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / (6 * Real.sqrt n ^ 3) ≤ fr n ∧ fr n ≤ 1 / (2 * Real.sqrt n ^ 3) := by
  have hn0 : n ≠ 0 := by omega
  simp only [fr, hn0, if_false]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have ht2 : Real.sqrt ((n:ℝ)+1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  set s := Real.sqrt n with hs
  set t := Real.sqrt ((n:ℝ)+1) with ht
  have hs1 : 1 ≤ s := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have ht2s : t ≤ 2 * s := by nlinarith
  have key : s⁻¹ - t⁻¹ = 1 / (s * t * (s + t)) := by
    have : (t - s) * (t + s) = 1 := by nlinarith
    have e : t - s = 1 / (s + t) := by
      rw [eq_div_iff (by positivity)]; linarith
    have hs0 : s ≠ 0 := by positivity
    have ht0' : t ≠ 0 := by positivity
    calc s⁻¹ - t⁻¹ = (t - s) / (s * t) := by field_simp
      _ = 1 / (s * t * (s + t)) := by rw [e, div_div]; ring
  rw [key]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    have h1 : s * t ≤ s * (2 * s) := by nlinarith
    have h2 : s * t * (s + t) ≤ s * (2 * s) * (3 * s) := by nlinarith
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    have h1 : s * s ≤ s * t := by nlinarith
    nlinarith

lemma rp (n : ℕ) : (n:ℝ) ^ (-(1 + 1/2 : ℝ)) = 1 / Real.sqrt n ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.rpow_neg (by positivity)]
  norm_num

lemma fr_nonneg (n : ℕ) : 0 ≤ fr n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [fr, h]
  · exact le_trans (by positivity) (fr_bounds n h).1

lemma fr_partial (n : ℕ) :
    ∑ i ∈ Finset.range n, fr i = if n = 0 then 0 else 1 - (Real.sqrt n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [fr]
    · have hn0 : n ≠ 0 := by omega
      simp [fr, hn0]

lemma fr_hasSum : HasSum fr 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fr_nonneg]
  have h0 : Filter.Tendsto (fun n : ℕ => 1 - (Real.sqrt n)⁻¹) Filter.atTop (nhds 1) := by
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_sub (1:ℝ)
    simpa using this
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [fr_partial]
  simp [show n ≠ 0 by omega]

noncomputable def PP : Lattice 1 → Lattice 1 → ℝ := fun z y =>
  if z = 0 then (if 0 ≤ y 0 then fr ((y 0).toNat + 1) else 0)
  else (if y = (fun _ => z 0 - 1) then 1 else 0)

lemma PP_nonneg (z y : Lattice 1) : 0 ≤ PP z y := by
  unfold PP
  split_ifs <;> first | exact fr_nonneg _ | norm_num

lemma lat_ext (y z : Lattice 1) (h : y 0 = z 0) : y = z := by
  funext i
  rw [Fin.fin_one_eq_zero i]; exact h

lemma PP_sum (z : Lattice 1) : HasSum (PP z) 1 := by
  by_cases hz : z = 0
  · subst hz
    have hinj : Function.Injective (fun n : ℕ => (fun _ => (n:ℤ) : Lattice 1)) := by
      intro a b hab
      have := congrFun hab 0
      simpa using this
    rw [← hinj.hasSum_iff]
    · have e : (PP 0 ∘ fun n : ℕ => (fun _ => (n:ℤ) : Lattice 1)) = fun n => fr (n + 1) := by
        funext n
        simp [PP, Function.comp]
      rw [e]
      have := (hasSum_nat_add_iff' 1).mpr fr_hasSum
      rw [Finset.sum_range_one, show fr 0 = 0 by simp [fr], sub_zero] at this
      exact this
    · intro y hy
      simp only [PP, if_true]
      split_ifs with h
      · exfalso; apply hy
        refine ⟨(y 0).toNat, ?_⟩
        apply lat_ext
        simp; omega
      · rfl
  · have : PP z = fun y => if y = (fun _ => z 0 - 1) then 1 else 0 := by
      funext y; simp [PP, hz]
    rw [this]
    exact hasSum_ite_eq _ _

lemma arr (n : ℕ) (hn : 1 ≤ n) (y : Lattice 1) :
    arrival PP n y = if 0 ≤ y 0 then fr (n + (y 0).toNat) else 0 := by
  induction n, hn using Nat.le_induction generalizing y with
  | base =>
    rw [arrival]
    simp [arrival]
    simp [PP, add_comm]
  | succ n hn ih =>
    rw [arrival]
    rw [tsum_eq_single (fun _ => y 0 + 1 : Lattice 1)]
    · by_cases hy : y 0 = -1
      · have : (fun _ => y 0 + 1 : Lattice 1) = 0 := by
          funext i; simp [hy]
        rw [this]
        simp [show n ≠ 0 by omega, hy]
      · have hne : (fun _ => y 0 + 1 : Lattice 1) ≠ 0 := by
          intro h
          have := congrFun h 0
          simp at this; omega
        have hP : PP (fun _ => y 0 + 1) y = 1 := by
          simp only [PP, hne, if_false]
          rw [if_pos]
          apply lat_ext; simp
        rw [if_pos (Or.inr hne), hP, mul_one, ih]
        by_cases h0 : 0 ≤ y 0
        · rw [if_pos (by omega), if_pos h0]
          congr 1; omega
        · rw [if_neg (by omega), if_neg h0]
    · intro z hz
      by_cases hz0 : z = 0
      · simp [hz0, show n ≠ 0 by omega]
      · have : PP z y = 0 := by
          simp only [PP, hz0, if_false]
          rw [if_neg]
          intro h
          apply hz
          apply lat_ext
          have : y 0 = z 0 - 1 := congrFun h 0
          show z 0 = y 0 + 1
          omega
        rw [this, mul_zero]

lemma hFR : firstReturn PP = fr := by
  funext n
  cases n with
  | zero => simp [firstReturn, fr]
  | succ n =>
    rw [firstReturn, arr (n+1) (by omega)]
    simp

lemma conv_nonneg : ∀ k n, 0 ≤ convolution fr k n
  | 0, n => by simp only [convolution]; split_ifs <;> norm_num
  | k+1, n => by
    rw [convolution]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (fr_nonneg j) (conv_nonneg k _))

lemma conv_le_one : ∀ k n, convolution fr k n ≤ 1
  | 0, n => by simp only [convolution]; split_ifs <;> norm_num
  | k+1, n => by
    rw [convolution]
    calc ∑ j ∈ Finset.range (n+1), fr j * convolution fr k (n-j)
        ≤ ∑ j ∈ Finset.range (n+1), fr j :=
          Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (fr_nonneg j) (conv_le_one k _))
      _ ≤ 1 := sum_le_hasSum _ (fun i _ => fr_nonneg i) fr_hasSum

lemma conv_ge : ∀ j n, j ≤ n → fr 1 ^ j * fr (n - j) ≤ convolution fr (j+1) n
  | 0, n, _ => by
    rw [convolution]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    have := Finset.single_le_sum (f := fun i => fr i * convolution fr 0 (n - i))
      (fun i _ => mul_nonneg (fr_nonneg i) (conv_nonneg 0 _)) (Finset.self_mem_range_succ n)
    have e : convolution fr 0 (n - n) = 1 := by simp [convolution]
    rw [e, mul_one] at this
    exact this
  | j+1, n, h => by
    rw [convolution]
    have h1 : (1:ℕ) ∈ Finset.range (n+1) := by simp; omega
    have := Finset.single_le_sum (f := fun i => fr i * convolution fr (j+1) (n - i))
      (fun i _ => mul_nonneg (fr_nonneg i) (conv_nonneg _ _)) h1
    have ih := conv_ge j (n-1) (by omega)
    rw [Nat.sub_sub, add_comm 1 j] at ih
    calc fr 1 ^ (j+1) * fr (n - (j+1)) = fr 1 * (fr 1 ^ j * fr (n - (j+1))) := by ring
      _ ≤ fr 1 * convolution fr (j+1) (n-1) := mul_le_mul_of_nonneg_left ih (fr_nonneg 1)
      _ ≤ _ := this

lemma g_term (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : 2*k ≤ n) :
    convolution fr k n * Real.exp (-x) * x^n / n.factorial ≤ g fr k x := by
  unfold g
  have tnn : ∀ m : ℕ, 0 ≤ (if 2 * k ≤ m then
      convolution fr k m * Real.exp (-x) * x ^ m / m.factorial else 0) := by
    intro m; split_ifs
    · exact div_nonneg (mul_nonneg (mul_nonneg (conv_nonneg _ _) (Real.exp_pos _).le)
        (pow_nonneg hx _)) (by positivity)
    · exact le_rfl
  have hs : Summable (fun m : ℕ => if 2 * k ≤ m then
      convolution fr k m * Real.exp (-x) * x ^ m / m.factorial else 0) := by
    refine Summable.of_nonneg_of_le tnn (fun m => ?_)
      ((Real.summable_pow_div_factorial x).mul_left (Real.exp (-x)))
    split_ifs
    · rw [show convolution fr k m * Real.exp (-x) * x ^ m / m.factorial
          = convolution fr k m * (Real.exp (-x) * (x ^ m / m.factorial)) by ring]
      exact mul_le_of_le_one_left (by positivity) (conv_le_one _ _)
    · positivity
  have := hs.le_tsum n (fun j _ => tnn j)
  rw [if_pos h] at this
  exact this

lemma pois (N : ℕ) (hN : 1 ≤ N) :
    1 / (Real.exp 1 * Real.sqrt N) ≤ Real.exp (-(N:ℝ)) * (N:ℝ)^N / N.factorial := by
  have hS := Stirling.stirlingSeq'_antitone (Nat.zero_le (N-1))
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Nat.sub_add_cancel hN,
    Stirling.stirlingSeq_one] at hS
  rw [Stirling.stirlingSeq] at hS
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)] at hS
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans hS (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num), div_pow, Real.exp_one_pow, Real.exp_neg]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

end OMA.Helper

open OMA.Helper OMA.S_mo_92417 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92417.main) := by
  intro h
  have hpow : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n:ℝ) ^ (-(1 + (1/2:ℝ))) ≤ firstReturn PP n ∧
        firstReturn PP n ≤ C * (n:ℝ) ^ (-(1 + (1/2:ℝ))) := by
    refine ⟨1/6, 1/2, by norm_num, by norm_num, 1, fun n hn => ?_⟩
    rw [hFR, rp]
    have := fr_bounds n hn
    constructor
    · calc (1/6:ℝ) * (1 / Real.sqrt n ^ 3) = 1 / (6 * Real.sqrt n ^ 3) := by ring
        _ ≤ _ := this.1
    · calc fr n ≤ 1 / (2 * Real.sqrt n ^ 3) := this.2
        _ = (1/2:ℝ) * (1 / Real.sqrt n ^ 3) := by ring
  obtain ⟨_, a, C, ha, hC, X, hX, hb⟩ := h 1 one_pos PP PP_nonneg PP_sum (1/2)
    (by norm_num) (by norm_num) (by rw [hFR]; exact fr_hasSum) hpow
  rw [hFR] at hb
  set M : ℝ := max (max 3 X) ((10 + |Real.log C|) / a) with hM
  set m : ℕ := ⌈M⌉₊ with hmdef
  have hmM : M ≤ m := Nat.le_ceil M
  have hm3 : (3:ℝ) ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmM
  have hmX : X ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmM
  have hma : (10 + |Real.log C|) / a ≤ m := le_trans (le_max_right _ _) hmM
  have hm3' : 3 ≤ m := by exact_mod_cast hm3
  have hmpos : (0:ℝ) < m := by linarith
  have hsq : ((m:ℝ)^2) ^ (1/2:ℝ) = m := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hup := hb ((m:ℝ)^2) (by nlinarith) (m+1) (by omega) (by rw [hsq]; push_cast; linarith)
  have hmm : m * 3 ≤ m * m := Nat.mul_le_mul_left m hm3'
  have hgl := g_term (m+1) ((m:ℝ)^2) (by positivity) (m^2) (by rw [sq]; omega)
  have hcv := conv_ge m (m^2) (by rw [sq]; omega)
  have hf1 : 1/6 ≤ fr 1 := by have := (fr_bounds 1 le_rfl).1; simpa using this
  have hfm : 1 / (6 * (m:ℝ)^3) ≤ fr (m^2 - m) := by
    have h1 : 1 ≤ m^2 - m := by rw [sq]; omega
    have := (fr_bounds _ h1).1
    refine le_trans ?_ this
    apply one_div_le_one_div_of_le (by positivity)
    have hs : Real.sqrt ((m^2 - m : ℕ) : ℝ) ≤ m := by
      calc Real.sqrt ((m^2 - m : ℕ) : ℝ) ≤ Real.sqrt ((m:ℝ)^2) := by
            apply Real.sqrt_le_sqrt
            have : m^2 - m ≤ m^2 := Nat.sub_le _ _
            exact_mod_cast this
        _ = m := Real.sqrt_sq (by positivity)
    have : 0 ≤ Real.sqrt ((m^2 - m : ℕ) : ℝ) := Real.sqrt_nonneg _
    gcongr
  have hpo := pois (m^2) (by rw [sq]; omega)
  rw [show ((m^2 : ℕ):ℝ) = (m:ℝ)^2 by push_cast; ring] at hpo
  rw [Real.sqrt_sq (by positivity)] at hpo
  have hlow : (1/6:ℝ)^m * (1 / (6 * (m:ℝ)^3)) * (1 / (Real.exp 1 * m))
      ≤ g fr (m+1) ((m:ℝ)^2) := by
    refine le_trans ?_ hgl
    rw [mul_assoc (convolution fr (m+1) (m^2)), mul_div_assoc]
    apply mul_le_mul _ hpo (by positivity) (conv_nonneg _ _)
    refine le_trans ?_ hcv
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hf1 m) hfm (by positivity)
      (pow_nonneg (fr_nonneg 1) _)
  have e6 : (6:ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 1) (by norm_num)
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hmexp : (m:ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m:ℝ)]
  have hR : Real.exp (-6*m - 3) ≤ (1/6:ℝ)^m * (1 / (6 * (m:ℝ)^3)) * (1 / (Real.exp 1 * m)) := by
    have h1 : Real.exp (-2*m) ≤ (1/6:ℝ)^m := by
      rw [show -2*(m:ℝ) = m * (-2) by ring, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) e6
    have h2 : Real.exp (-2) * Real.exp (-3*m) ≤ 1 / (6 * (m:ℝ)^3) := by
      rw [← Real.exp_add, show (-2 + -3*(m:ℝ)) = -(2 + 3*m) by ring, Real.exp_neg,
        inv_eq_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      rw [Real.exp_add, show (3*(m:ℝ)) = ((3:ℕ):ℝ) * m by norm_num, Real.exp_nat_mul]
      gcongr
    have h3 : Real.exp (-1) * Real.exp (-(m:ℝ)) ≤ 1 / (Real.exp 1 * m) := by
      rw [← Real.exp_add, show (-1 + -(m:ℝ)) = -(1 + m) by ring, Real.exp_neg,
        inv_eq_one_div, Real.exp_add]
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    calc Real.exp (-6*m - 3) = Real.exp (-2*m) * (Real.exp (-2) * Real.exp (-3*m)) *
          (Real.exp (-1) * Real.exp (-(m:ℝ))) := by
            simp only [← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr
  have hL : C * Real.exp (-a * (m:ℝ)^2) < Real.exp (-6*m - 3) := by
    rw [← Real.exp_log hC, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    have h10 : 10 + |Real.log C| ≤ a * m := by rw [div_le_iff₀ ha] at hma; linarith
    have hl : Real.log C ≤ |Real.log C| := le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_right h10 hmpos.le, abs_nonneg (Real.log C),
      mul_nonneg (abs_nonneg (Real.log C)) (by linarith : (0:ℝ) ≤ m - 1)]
  linarith
