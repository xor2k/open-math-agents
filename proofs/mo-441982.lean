import OMAStatements.S_mo_441982
import Mathlib

namespace OMA.P_mo_441982

open Finset Polynomial Filter OMA.S_mo_441982
open scoped Topology

lemma inter_nonempty (d : ℕ) (s : Finset ℕ) : (intersection d s).Nonempty ↔ s.card ≤ d := by
  constructor
  · rintro ⟨p, ⟨hmon, hdeg⟩, hroot⟩
    have hp0 : p ≠ 0 := hmon.ne_zero
    have hsub : (s.image (fun i : ℕ => (i : ℝ))).val ⊆ p.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [mem_roots hp0]
      exact hroot i hi
    have := card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective] at this
    omega
  · intro h
    refine ⟨(∏ i ∈ s, (X - C (i : ℝ))) * X ^ (d - s.card), ⟨?_, ?_⟩, ?_⟩
    · exact (monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)).mul (monic_X_pow _)
    · have hA : (∏ i ∈ s, (X - C (i : ℝ))).Monic :=
        monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
      rw [hA.natDegree_mul (monic_X_pow _),
        natDegree_prod_of_monic s (fun i : ℕ => X - C (i : ℝ)) (fun i _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, natDegree_X_pow]
      omega
    · intro i hi
      rw [eval_mul, eval_prod, Finset.prod_eq_zero hi (by simp), zero_mul]

lemma coeff_eq (d j : ℕ) : OMA.S_mo_441982.coeff d j = if j ≤ d then (2 * d).choose (d - j) else 0 := by
  classical
  unfold OMA.S_mo_441982.coeff
  have e : ((range (2 * d)).powerset.filter
      (fun s => (intersection d s).Nonempty ∧ d - s.card = j)) =
      if j ≤ d then (range (2 * d)).powersetCard (d - j) else ∅ := by
    ext s
    rw [Finset.mem_filter, inter_nonempty]
    split_ifs with hj
    · rw [Finset.mem_powersetCard, Finset.mem_powerset]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
    · simp only [Finset.notMem_empty, iff_false]
      omega
  convert congrArg Finset.card e using 1
  split_ifs <;> simp

lemma choose_strict (d k : ℕ) (hk : k < d) : (2 * d).choose k < (2 * d).choose (k + 1) := by
  have e := Nat.choose_succ_right_eq (2 * d) k
  have hp : 0 < (2 * d).choose k := Nat.choose_pos (by omega)
  have h2 : k + 1 < 2 * d - k := by omega
  by_contra hc
  push Not at hc
  have := Nat.mul_le_mul hc (le_refl (k + 1))
  have h3 : (2 * d).choose k * (k + 1) < (2 * d).choose k * (2 * d - k) :=
    Nat.mul_lt_mul_of_pos_left h2 hp
  omega

lemma choose_lt_central (d k : ℕ) (hk : k < d) : (2 * d).choose k < (2 * d).choose d := by
  have : ∀ n, k + n + 1 ≤ d → (2 * d).choose k < (2 * d).choose (k + n + 1) := by
    intro n
    induction n with
    | zero => intro h; exact choose_strict d k (by omega)
    | succ n ih =>
      intro h
      exact (ih (by omega)).trans (choose_strict d _ (by omega))
  have := this (d - k - 1) (by omega)
  rwa [show k + (d - k - 1) + 1 = d by omega] at this

lemma coeff_lt (d j : ℕ) (hj : 0 < j) : OMA.S_mo_441982.coeff d j < OMA.S_mo_441982.coeff d 0 := by
  rw [coeff_eq, coeff_eq, if_pos (Nat.zero_le _), Nat.sub_zero]
  split_ifs with h
  · exact choose_lt_central d _ (by omega)
  · exact Nat.choose_pos (by omega)

lemma tele (d K : ℕ) (hK : K ≤ d + 1) :
    ∑ k ∈ range K, 2 * (d - k) * (2 * d).choose k = K * (2 * d).choose K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih (by omega)]
    have e := Nat.choose_succ_right_eq (2 * d) K
    have e2 : 2 * d - K = K + 2 * (d - K) := by omega
    rw [e2] at e
    rw [mul_comm (K + 1), e]
    ring

lemma sum_dev (d : ℕ) : 2 * ∑ k ∈ range (d + 1), (d - k) * (2 * d).choose k =
    d * (2 * d).choose d := by
  rw [Finset.mul_sum]
  have := tele d (d + 1) le_rfl
  simp only [← mul_assoc] at this ⊢
  rw [this]
  have e := Nat.choose_succ_right_eq (2 * d) d
  rw [show 2 * d - d = d by omega] at e
  rw [mul_comm, e, mul_comm]

lemma sum_half (d : ℕ) : 2 * ∑ k ∈ range (d + 1), (2 * d).choose k =
    4 ^ d + (2 * d).choose d := by
  have htot := Nat.sum_range_choose (2 * d)
  rw [show 2 * d + 1 = (d + 1) + d by omega, Finset.sum_range_add] at htot
  have hr : ∑ x ∈ range d, (2 * d).choose (d + 1 + x) = ∑ x ∈ range d, (2 * d).choose x := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_range] at hx
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [hr, sum_range_succ] at htot
  rw [sum_range_succ, show (4 : ℕ) ^ d = 2 ^ (2 * d) by rw [pow_mul]; norm_num, ← htot]
  ring

lemma mean_formula (d : ℕ) : arrangementMean d =
    (d : ℝ) * d.centralBinom / (4 ^ d + (d.centralBinom : ℝ)) := by
  have h1 : ∑ j ∈ range (d + 1), j * OMA.S_mo_441982.coeff d j =
      ∑ k ∈ range (d + 1), (d - k) * (2 * d).choose k := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [coeff_eq, if_pos (by omega)]
    congr 2 <;> omega
  have h0 : ∑ j ∈ range (d + 1), OMA.S_mo_441982.coeff d j = ∑ k ∈ range (d + 1), (2 * d).choose k := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [coeff_eq, if_pos (by omega)]
    congr 1; omega
  have a1 := sum_dev d
  have a0 := sum_half d
  rw [← h1] at a1
  rw [← h0] at a0
  unfold arrangementMean
  rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.centralBinom_eq_two_mul_choose]
  have b1 : ((∑ j ∈ range (d + 1), j * OMA.S_mo_441982.coeff d j : ℕ) : ℝ) = (d : ℝ) * ((2 * d).choose d) / 2 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) a1
    push_cast at this ⊢
    linarith
  have b0 : ((∑ j ∈ range (d + 1), OMA.S_mo_441982.coeff d j : ℕ) : ℝ) = (4 ^ d + ((2 * d).choose d : ℝ)) / 2 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) a0
    push_cast at this ⊢
    linarith
  rw [b1, b0]
  field_simp

lemma stirl_ratio (d : ℕ) (hd : d ≠ 0) :
    Stirling.stirlingSeq (2 * d) / Stirling.stirlingSeq d ^ 2 =
      (d.centralBinom : ℝ) * Real.sqrt d / 4 ^ d := by
  have hF : (((2 * d).factorial : ℕ) : ℝ) = d.centralBinom * d.factorial * d.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
    rw [show 2 * d - d = d by omega] at this
    exact_mod_cast this.symm
  unfold Stirling.stirlingSeq
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  set r := Real.sqrt (d : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hdpos
  have hr2 : r ^ 2 = d := Real.sq_sqrt hdpos.le
  have h1 : Real.sqrt (2 * ((2 * d : ℕ) : ℝ)) = 2 * r := by
    rw [show (2 : ℝ) * ((2 * d : ℕ) : ℝ) = 2 ^ 2 * d by push_cast; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (2 * (d : ℝ)) = Real.sqrt 2 * r := Real.sqrt_mul (by norm_num) _
  have h3 : ((((2 * d : ℕ) : ℝ)) / Real.exp 1) ^ (2 * d) = 4 ^ d * (((d : ℝ) / Real.exp 1) ^ d) ^ 2 := by
    rw [show (((2 * d : ℕ) : ℝ)) / Real.exp 1 = 2 * ((d : ℝ) / Real.exp 1) by push_cast; ring,
      mul_pow, ← pow_mul, pow_mul, mul_comm d 2, pow_mul]
    norm_num
  rw [hF, h1, h2, h3]
  have hx : 0 < ((d : ℝ) / Real.exp 1) ^ d := by positivity
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hs2]

lemma cb_asymp : Tendsto (fun d : ℕ => (d.centralBinom : ℝ) * Real.sqrt (Real.pi * d) / 4 ^ d)
    atTop (𝓝 1) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun d : ℕ => Stirling.stirlingSeq (2 * d)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hs.comp (tendsto_id.const_mul_atTop' two_pos)
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hlim := (h2.div (hs.pow 2) (pow_ne_zero 2 hpi)).const_mul (Real.sqrt Real.pi)
  have e : Real.sqrt Real.pi * (Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2) = 1 := by
    field_simp
  rw [e] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun d hd => ?_⟩)
  show Real.sqrt Real.pi * (Stirling.stirlingSeq (2 * d) / Stirling.stirlingSeq d ^ 2) = _
  rw [stirl_ratio d (by omega)]
  dsimp only
  rw [Real.sqrt_mul Real.pi_pos.le]
  ring

lemma sqrt_nat_top : Tendsto (fun d : ℕ => Real.sqrt (Real.pi * d)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos)

lemma mean_asymp : Tendsto (fun d : ℕ => arrangementMean d / Real.sqrt ((d : ℝ) / Real.pi))
    atTop (𝓝 1) := by
  have hx := cb_asymp
  have hy : Tendsto (fun d : ℕ => (d.centralBinom : ℝ) * Real.sqrt (Real.pi * d) / 4 ^ d *
      (Real.sqrt (Real.pi * d))⁻¹) atTop (𝓝 0) := by
    have := hx.mul (tendsto_inv_atTop_zero.comp sqrt_nat_top)
    simpa using this
  have hlim := hx.div (tendsto_const_nhds.add hy) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [add_zero, div_one] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun d hd => ?_⟩)
  simp only [Pi.div_apply]
  rw [mean_formula]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs1 : 0 < Real.sqrt (Real.pi * d) := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < Real.sqrt ((d : ℝ) / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hprod : Real.sqrt (Real.pi * d) * Real.sqrt ((d : ℝ) / Real.pi) = d := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi * d * (d / Real.pi) = (d : ℝ) ^ 2 by
      field_simp, Real.sqrt_sq hdpos.le]
  have h4 : (0 : ℝ) < 4 ^ d := by positivity
  have hc : (0 : ℝ) ≤ d.centralBinom := by positivity
  set s1 := Real.sqrt (Real.pi * d)
  set s2 := Real.sqrt ((d : ℝ) / Real.pi)
  set C := (d.centralBinom : ℝ)
  set F := (4 : ℝ) ^ d
  rw [← hprod]
  field_simp

lemma mean_top : Tendsto arrangementMean atTop atTop := by
  have h1 : Tendsto (fun d : ℕ => Real.sqrt ((d : ℝ) / Real.pi)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop).atTop_div_const Real.pi_pos)
  have := mean_asymp.pos_mul_atTop one_pos h1
  refine this.congr' (eventually_atTop.2 ⟨1, fun d hd => ?_⟩)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs2 : 0 < Real.sqrt ((d : ℝ) / Real.pi) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- moments of a weight function on 0..N -/
def mom (N : ℕ) (w : ℕ → ℝ) (e : ℕ) : ℝ := ∑ k ∈ range (N + 1), w k * (k : ℝ) ^ e

/-- the homogeneous form of 3 Var minus D squared minus D -/
def G (N m : ℕ) (w : ℕ → ℝ) : ℝ :=
  3 * (mom N w 2 * mom N w 0 - mom N w 1 ^ 2) - (mom N w 1 - m * mom N w 0) ^ 2 -
    |mom N w 1 - m * mom N w 0| * mom N w 0

lemma superG (m W1 A1 B1 W2 A2 B2 : ℝ) (hW1 : 0 < W1) (hW2 : 0 < W2)
    (g1 : 0 ≤ 3 * (B1 * W1 - A1 ^ 2) - (A1 - m * W1) ^ 2 - |A1 - m * W1| * W1)
    (g2 : 0 ≤ 3 * (B2 * W2 - A2 ^ 2) - (A2 - m * W2) ^ 2 - |A2 - m * W2| * W2) :
    0 ≤ 3 * ((B1 + B2) * (W1 + W2) - (A1 + A2) ^ 2) - (A1 + A2 - m * (W1 + W2)) ^ 2 -
      |A1 + A2 - m * (W1 + W2)| * (W1 + W2) := by
  have tri : |A1 + A2 - m * (W1 + W2)| ≤ |A1 - m * W1| + |A2 - m * W2| := by
    rw [show A1 + A2 - m * (W1 + W2) = (A1 - m * W1) + (A2 - m * W2) by ring]
    exact abs_add_le _ _
  have hp : 0 < W1 * W2 := mul_pos hW1 hW2
  have key : 0 ≤ W1 * W2 * (3 * ((B1 + B2) * (W1 + W2) - (A1 + A2) ^ 2) -
      (A1 + A2 - m * (W1 + W2)) ^ 2 - |A1 + A2 - m * (W1 + W2)| * (W1 + W2)) := by
    have e1 := mul_nonneg (by positivity : (0 : ℝ) ≤ W1 * W2 + W2 ^ 2) g1
    have e2 := mul_nonneg (by positivity : (0 : ℝ) ≤ W1 * W2 + W1 ^ 2) g2
    have e3 := mul_nonneg (by positivity : (0 : ℝ) ≤ W1 * W2 * (W1 + W2)) (sub_nonneg.2 tri)
    have e4 := sq_nonneg (A1 * W2 - A2 * W1)
    nlinarith [e1, e2, e3, e4]
  exact (mul_nonneg_iff_of_pos_left hp).1 key

lemma mom_add (N : ℕ) (u v : ℕ → ℝ) (e : ℕ) :
    mom N (fun k => u k + v k) e = mom N u e + mom N v e := by
  unfold mom; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_); ring

lemma mom_zero (N : ℕ) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (h : mom N u 0 = 0) (e : ℕ) :
    mom N u e = 0 := by
  unfold mom at h ⊢
  simp only [pow_zero, mul_one] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hu k)] at h
  exact Finset.sum_eq_zero (fun k hk => by rw [h k hk, zero_mul])

lemma mom_nonneg (N : ℕ) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) : 0 ≤ mom N u 0 := by
  unfold mom; exact Finset.sum_nonneg (fun k _ => by simp [hu k])

lemma G_add (N m : ℕ) (u v : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (gu : 0 ≤ G N m u) (gv : 0 ≤ G N m v) : 0 ≤ G N m (fun k => u k + v k) := by
  unfold G at *
  simp only [mom_add]
  rcases (mom_nonneg N u hu).eq_or_lt with h0 | h0
  · simp only [mom_zero N u hu h0.symm]; simpa using gv
  rcases (mom_nonneg N v hv).eq_or_lt with h1 | h1
  · simp only [mom_zero N v hv h1.symm]; simpa using gu
  exact superG m _ _ _ _ _ _ h0 h1 gu gv

lemma ind_sum (N l r : ℕ) (hr : r ≤ N) (f : ℕ → ℝ) :
    ∑ k ∈ range (N + 1), (if l ≤ k ∧ k ≤ r then f k else 0) =
      ∑ k ∈ range (r + 1 - l), f (l + k) := by
  rw [← Finset.sum_filter, ← Finset.sum_Ico_eq_sum_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

lemma s1 (l : ℝ) (n : ℕ) : ∑ k ∈ range n, (l + k) = n * l + n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma s2 (l : ℝ) (n : ℕ) : ∑ k ∈ range n, (l + k) ^ 2 =
    n * l ^ 2 + l * n * (n - 1) + (n - 1) * n * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma unif (N m l r : ℕ) (t : ℝ) (ht : 0 ≤ t) (hl : l ≤ m) (hm : m ≤ r) (hr : r ≤ N) :
    0 ≤ G N m (fun k => if l ≤ k ∧ k ≤ r then t else 0) := by
  have e : ∀ e : ℕ, mom N (fun k => if l ≤ k ∧ k ≤ r then t else 0) e =
      t * ∑ k ∈ range (r + 1 - l), ((l : ℝ) + k) ^ e := by
    intro e
    unfold mom
    simp only [ite_mul, zero_mul]
    rw [ind_sum N l r hr, Finset.mul_sum]
    push_cast
    rfl
  unfold G
  rw [e 0, e 1, e 2]
  simp only [pow_zero, sum_const, card_range, nsmul_eq_mul, mul_one, pow_one]
  rw [s1, s2]
  set n : ℕ := r + 1 - l with hn
  have hn' : (n : ℝ) = r + 1 - l := by rw [hn]; push_cast [show l ≤ r + 1 by omega]; ring
  set s : ℝ := l + (n - 1) / 2 - m
  have hs : |s| ≤ ((n : ℝ) - 1) / 2 := by
    rw [abs_le]
    have : (l : ℝ) ≤ m := by exact_mod_cast hl
    have : (m : ℝ) ≤ r := by exact_mod_cast hm
    constructor <;> simp only [s] <;> linarith
  have e1 : t * (n * l + n * (n - 1) / 2) - m * (t * n) = t * n * s := by simp only [s]; ring
  rw [e1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t * n)]
  have hsq : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have : 3 * (t * (n * l ^ 2 + l * n * (n - 1) + (n - 1) * n * (2 * n - 1) / 6) * (t * n) -
      (t * (n * l + n * (n - 1) / 2)) ^ 2) - (t * n * s) ^ 2 - t * n * |s| * (t * n) =
      (t * n) ^ 2 * ((((n : ℝ) - 1) / 2 - |s|) * (((n : ℝ) + 1) / 2 + |s|)) := by
    simp only [s] at hsq ⊢
    linear_combination (t * n) ^ 2 * hsq * (-1)
  rw [this]
  apply mul_nonneg (sq_nonneg _)
  apply mul_nonneg (by linarith) (by positivity)

lemma chain_up (w : ℕ → ℝ) (l m : ℕ) (h : ∀ k, l ≤ k → k < m → w k ≤ w (k + 1)) :
    ∀ j, l + j ≤ m → w l ≤ w (l + j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih => intro hj; exact (ih (by omega)).trans (h _ (by omega) (by omega))

lemma chain_down (w : ℕ → ℝ) (m r : ℕ) (h : ∀ k, m ≤ k → k < r → w (k + 1) ≤ w k) :
    ∀ j k, r = k + j → m ≤ k → w r ≤ w k := by
  intro j
  induction j with
  | zero => intro k hk _; rw [hk, add_zero]
  | succ j ih =>
    intro k hk hmk
    exact (ih (k + 1) (by omega) (by omega)).trans (h k hmk (by omega))

lemma G_zero (N m : ℕ) (v : ℕ → ℝ) (hv : ∀ k, v k = 0) : G N m v = 0 := by
  have : ∀ e, mom N v e = 0 := fun e => by unfold mom; simp [hv]
  unfold G; simp [this]

lemma core (N m l r : ℕ) (w : ℕ → ℝ) (hl : l ≤ m) (hm : m ≤ r) (hr : r ≤ N)
    (hw : ∀ k, 0 ≤ w k) (hout : ∀ k, (k < l ∨ r < k) → w k = 0)
    (hup : ∀ k, l ≤ k → k < m → w k ≤ w (k + 1))
    (hdn : ∀ k, m ≤ k → k < r → w (k + 1) ≤ w k)
    (ih : ∀ l' r' (w' : ℕ → ℝ), r' - l' < r - l → l' ≤ m → m ≤ r' → r' ≤ N →
      (∀ k, 0 ≤ w' k) → (∀ k, (k < l' ∨ r' < k) → w' k = 0) →
      (∀ k, l' ≤ k → k < m → w' k ≤ w' (k + 1)) →
      (∀ k, m ≤ k → k < r' → w' (k + 1) ≤ w' k) → 0 ≤ G N m w') :
    0 ≤ G N m w := by
  set t := min (w l) (w r) with ht
  set u : ℕ → ℝ := fun k => if l ≤ k ∧ k ≤ r then t else 0 with hu
  set v : ℕ → ℝ := fun k => w k - u k with hv
  have hlow : ∀ k, l ≤ k → k ≤ r → t ≤ w k := by
    intro k hk1 hk2
    by_cases hkm : k ≤ m
    · have := chain_up w l m hup (k - l) (by omega)
      rw [show l + (k - l) = k by omega] at this
      exact (min_le_left _ _).trans this
    · exact (min_le_right _ _).trans (chain_down w m r hdn (r - k) k (by omega) (by omega))
  have ht0 : 0 ≤ t := le_min (hw l) (hw r)
  have hvnn : ∀ k, 0 ≤ v k := by
    intro k
    simp only [hv, hu]
    split_ifs with h
    · linarith [hlow k h.1 h.2]
    · linarith [hw k]
  have hwuv : w = fun k => u k + v k := by funext k; simp only [hv]; ring
  have hunn : ∀ k, 0 ≤ u k := fun k => by simp only [hu]; split_ifs <;> linarith
  rw [hwuv]
  refine G_add N m u v hunn hvnn (unif N m l r t ht0 hl hm hr) ?_
  -- v is unimodal at m on l..r
  have vup : ∀ k, l ≤ k → k < m → v k ≤ v (k + 1) := by
    intro k h1 h2
    simp only [hv, hu, if_pos (show l ≤ k ∧ k ≤ r by omega),
      if_pos (show l ≤ k + 1 ∧ k + 1 ≤ r by omega)]
    linarith [hup k h1 h2]
  have vdn : ∀ k, m ≤ k → k < r → v (k + 1) ≤ v k := by
    intro k h1 h2
    simp only [hv, hu, if_pos (show l ≤ k ∧ k ≤ r by omega),
      if_pos (show l ≤ k + 1 ∧ k + 1 ≤ r by omega)]
    linarith [hdn k h1 h2]
  have vout : ∀ k, (k < l ∨ r < k) → v k = 0 := by
    intro k hk
    simp only [hv, hu, if_neg (show ¬ (l ≤ k ∧ k ≤ r) by omega), hout k hk, sub_zero]
  by_cases hvm : v m = 0
  · rw [G_zero N m v (fun k => ?_)]
    by_cases hk : l ≤ k ∧ k ≤ r
    · apply le_antisymm _ (hvnn k)
      rw [← hvm]
      by_cases hkm : k ≤ m
      · have := chain_up v k m (fun j h1 h2 => vup j (by omega) h2) (m - k) (by omega)
        rwa [show k + (m - k) = m by omega] at this
      · exact chain_down v m k (fun j h1 h2 => vdn j h1 (by omega)) (k - m) m (by omega) le_rfl
    · exact vout k (by omega)
  · have hvl : v l = 0 ∨ v r = 0 := by
      simp only [hv, hu, if_pos (show l ≤ l ∧ l ≤ r by omega),
        if_pos (show l ≤ r ∧ r ≤ r by omega), ht]
      rcases le_total (w l) (w r) with h | h
      · left; rw [min_eq_left h]; ring
      · right; rw [min_eq_right h]; ring
    rcases hvl with h0 | h0
    · have hlm : l ≠ m := fun h => hvm (h ▸ h0)
      exact ih (l + 1) r v (by omega) (by omega) hm hr hvnn
        (fun k hk => by
          rcases hk with hk | hk
          · rcases (show k < l ∨ k = l by omega) with h | h
            · exact vout k (Or.inl h)
            · rw [h]; exact h0
          · exact vout k (Or.inr hk))
        (fun k h1 h2 => vup k (by omega) h2) vdn
    · have hrm : r ≠ m := fun h => hvm (h ▸ h0)
      exact ih l (r - 1) v (by omega) hl (by omega) (by omega) hvnn
        (fun k hk => by
          rcases hk with hk | hk
          · exact vout k (Or.inl hk)
          · rcases (show r < k ∨ k = r by omega) with h | h
            · exact vout k (Or.inr h)
            · rw [h]; exact h0)
        vup (fun k h1 h2 => vdn k h1 (by omega))

lemma peel (N m : ℕ) : ∀ n l r (w : ℕ → ℝ), r - l = n → l ≤ m → m ≤ r → r ≤ N →
    (∀ k, 0 ≤ w k) → (∀ k, (k < l ∨ r < k) → w k = 0) →
    (∀ k, l ≤ k → k < m → w k ≤ w (k + 1)) →
    (∀ k, m ≤ k → k < r → w (k + 1) ≤ w k) → 0 ≤ G N m w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l r w hn hl hm hr hw hout hup hdn
    exact core N m l r w hl hm hr hw hout hup hdn
      (fun l' r' w' hlt => ih (r' - l') (by omega) l' r' w' rfl)

lemma unimodal_bound (P : ℤ[X]) (hP : P ≠ 0) (m : ℕ) (hm : m ≤ P.natDegree)
    (h1 : ∀ i < m, coeffLaw P i ≤ coeffLaw P (i+1))
    (h2 : ∀ i, m ≤ i → i < P.natDegree → coeffLaw P (i+1) ≤ coeffLaw P i) :
    |mean (coeffLaw P) P.natDegree - m| * (|mean (coeffLaw P) P.natDegree - m| + 1) ≤
      3 * variance (coeffLaw P) P.natDegree := by
  set N := P.natDegree
  set p := coeffLaw P
  set Ssum := ∑ i ∈ range (N + 1), |(P.coeff i : ℝ)|
  have hS : 0 < Ssum := by
    have hle : |(P.coeff N : ℝ)| ≤ Ssum :=
      Finset.single_le_sum (f := fun i => |(P.coeff i : ℝ)|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have : (P.coeff N : ℝ) ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.2 hP
      exact_mod_cast this
    have := abs_pos.2 this
    linarith
  have hpnn : ∀ k, 0 ≤ p k := fun k => div_nonneg (abs_nonneg _) hS.le
  have hm0 : mom N p 0 = 1 := by
    unfold mom
    simp only [pow_zero, mul_one]
    simp only [p, coeffLaw]
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hout : ∀ k, (k < 0 ∨ N < k) → p k = 0 := by
    intro k hk
    rcases hk with hk | hk
    · omega
    · simp only [p, coeffLaw]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      simp
  have hG := peel N m (N - 0) 0 N p rfl (Nat.zero_le _) hm le_rfl hpnn hout
    (fun k _ h => h1 k h) (fun k h h' => h2 k h h')
  have hmean : mean p N = mom N p 1 := by
    unfold mean mom; simp
  have hvar : variance p N = mom N p 2 - 2 * mean p N * mom N p 1 + mean p N ^ 2 * mom N p 0 := by
    unfold variance
    simp only [mom, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  unfold G at hG
  rw [hm0, ← hmean] at hG
  rw [hvar, hm0, ← hmean]
  simp only [mul_one] at hG
  have := sq_abs (mean p N - m)
  nlinarith [this]

theorem sol : type_of% @OMA.S_mo_441982.main :=
  ⟨coeff_eq, coeff_lt, mean_formula, mean_top, mean_asymp,
    fun P hP m hm h1 h2 => unimodal_bound P hP m hm h1 h2⟩

end OMA.P_mo_441982

theorem OMA.solution : type_of% @OMA.S_mo_441982.main := OMA.P_mo_441982.sol
