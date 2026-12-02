import OMAStatements.S_mo_149604
import Mathlib

open scoped Interval

namespace OMA.Aux149
open OMA.S_mo_149604

theorem gderiv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ)) x := by
  induction k with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have h2 : HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k + 1).factorial : ℝ))
        (x ^ k / (k.factorial : ℝ)) x := by
      have := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
      refine this.congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      have : ((k:ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have := ih.add h2
    have e : (fun x : ℝ => ∑ j ∈ Finset.range (k + 1 + 1), x ^ j / (j.factorial : ℝ)) =
        (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)) + (fun x : ℝ => x ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      funext y
      simp [Finset.sum_range_succ]
    rw [e, Finset.sum_range_succ _ k]
    exact this

theorem fderiv_ (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ))
      (-(Real.exp (-x) * x ^ k / (k.factorial : ℝ))) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
    have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    exact this.congr_deriv (by ring)
  have := h1.mul (gderiv k x)
  refine this.congr_deriv ?_
  rw [Finset.sum_range_succ]
  ring

theorem Iform (k : ℕ) (t : ℝ) :
    ∫ x in (0:ℝ)..t, Real.exp (-x) * x ^ k =
      (k.factorial : ℝ) * (1 - Real.exp (-t) * ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)) := by
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => -((k.factorial : ℝ) * (Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ))))
    (f' := fun x => Real.exp (-x) * x ^ k) (a := 0) (b := t)
    (fun x _ => by
      have := ((fderiv_ k x).const_mul (k.factorial : ℝ)).neg
      refine this.congr_deriv ?_
      field_simp)
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [this]
  have h0 : ∑ j ∈ Finset.range (k + 1), (0:ℝ) ^ j / (j.factorial : ℝ) = 1 := by
    rw [Finset.sum_range_succ']
    simp
  simp only [neg_zero, Real.exp_zero, h0]
  ring

theorem Pform (k : ℕ) (t : ℝ) :
    P k t = 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
  cases k with
  | zero => simp [P]
  | succ k =>
    simp only [P]
    rw [Iform, Real.Gamma_nat_eq_factorial]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp

end OMA.Aux149

namespace OMA.Aux149
open OMA.S_mo_149604

theorem tail_eq (x : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ) + ∑' i : ℕ, x ^ (i + k) / ((i + k).factorial : ℝ)
      = Real.exp x := by
  have hs := Real.summable_pow_div_factorial x
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact hs.sum_add_tsum_nat_add k

theorem tail_summable (x : ℝ) (k : ℕ) :
    Summable (fun i : ℕ => x ^ (i + k) / ((i + k).factorial : ℝ)) :=
  (summable_nat_add_iff k).2 (Real.summable_pow_div_factorial x)

theorem tail_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ∑' i : ℕ, x ^ (i + k) / ((i + k).factorial : ℝ) ≤ Real.exp x := by
  have := tail_eq x k
  have h0 : 0 ≤ ∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  linarith

theorem c_le_one {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤ 1 := by
  have := Real.sum_le_exp_of_nonneg ht k
  calc _ ≤ Real.exp (-t) * Real.exp t := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp

theorem c_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) :=
  mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun j _ => by positivity))

theorem c_mono {t : ℝ} (ht : 0 ≤ t) {k l : ℕ} (h : k ≤ l) :
    Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (-t) * ∑ j ∈ Finset.range l, t ^ j / (j.factorial : ℝ) := by
  gcongr

theorem c_lower {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (m : ℕ) :
    Real.exp (-t) * ∑ j ∈ Finset.range (m + 1), t ^ j / (j.factorial : ℝ) ≤
      Real.exp (t * (r - 1)) / r ^ m := by
  have h1 : ∑ j ∈ Finset.range (m + 1), t ^ j / (j.factorial : ℝ) ≤
      (∑ j ∈ Finset.range (m + 1), (t * r) ^ j / (j.factorial : ℝ)) / r ^ m := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hrm : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1 hj'
    have hf : (0:ℝ) < (j.factorial : ℝ) := by positivity
    rw [mul_pow, div_div, div_le_div_iff₀ hf (by positivity)]
    have : 0 ≤ t ^ j := by positivity
    calc t ^ j * (↑j.factorial * r ^ m) = (t ^ j * r ^ m) * ↑j.factorial := by ring
      _ ≤ (t ^ j * r ^ j) * ↑j.factorial := by gcongr
  have h2 := Real.sum_le_exp_of_nonneg (mul_pos ht hr).le (m + 1)
  have hrm : (0:ℝ) < r ^ m := by positivity
  calc Real.exp (-t) * ∑ j ∈ Finset.range (m + 1), t ^ j / (j.factorial : ℝ)
      ≤ Real.exp (-t) * ((Real.exp (t * r)) / r ^ m) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = Real.exp (t * (r - 1)) / r ^ m := by
        rw [← mul_div_assoc, ← Real.exp_add]; ring_nf

theorem c_upper {t s : ℝ} (ht : 0 < t) (hs : 1 ≤ s) (m k : ℕ) (hk : m + 1 ≤ k) :
    1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  have hs0 : 0 < s := by linarith
  have e := tail_eq t k
  have hT : 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) =
      Real.exp (-t) * ∑' i : ℕ, t ^ (i + k) / ((i + k).factorial : ℝ) := by
    have : ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) = Real.exp t - ∑' i : ℕ, t ^ (i + k) / ((i + k).factorial : ℝ) := by linarith
    rw [this]
    have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-1 : ℝ) * this
  rw [hT]
  have h3 : ∑' i : ℕ, t ^ (i + k) / ((i + k).factorial : ℝ) ≤
      (Real.exp (t * s)) / s ^ (m + 1) := by
    have hsum : Summable (fun i : ℕ => (t * s) ^ (i + k) / ((i + k).factorial : ℝ) / s ^ (m + 1)) :=
      (tail_summable (t * s) k).div_const _
    calc ∑' i : ℕ, t ^ (i + k) / ((i + k).factorial : ℝ)
        ≤ ∑' i : ℕ, (t * s) ^ (i + k) / ((i + k).factorial : ℝ) / s ^ (m + 1) := by
          refine Summable.tsum_le_tsum (fun i => ?_) (tail_summable t k) hsum
          have hf : (0:ℝ) < ((i + k).factorial : ℝ) := by positivity
          have hsp : s ^ (m + 1) ≤ s ^ (i + k) := pow_le_pow_right₀ hs (by omega)
          rw [mul_pow, div_div, div_le_div_iff₀ hf (by positivity)]
          have : 0 ≤ t ^ (i + k) := by positivity
          calc t ^ (i + k) * (↑(i + k).factorial * s ^ (m + 1)) = (t ^ (i + k) * s ^ (m + 1)) * ↑(i + k).factorial := by ring
            _ ≤ (t ^ (i + k) * s ^ (i + k)) * ↑(i + k).factorial := by gcongr
      _ = (∑' i : ℕ, (t * s) ^ (i + k) / ((i + k).factorial : ℝ)) / s ^ (m + 1) := by
          rw [tsum_div_const]
      _ ≤ Real.exp (t * s) / s ^ (m + 1) := by
          gcongr
          exact tail_le_exp (by positivity) k
  calc Real.exp (-t) * ∑' i : ℕ, t ^ (i + k) / ((i + k).factorial : ℝ)
      ≤ Real.exp (-t) * (Real.exp (t * s) / s ^ (m + 1)) := by gcongr
    _ = _ := by rw [← mul_div_assoc, ← Real.exp_add]; ring_nf

end OMA.Aux149

namespace OMA.Aux149
open OMA.S_mo_149604

theorem part1 (n : ℕ) (a t : ℝ) :
    S n a t = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k *
        (1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
  unfold S
  exact Finset.sum_congr rfl (fun k _ => by rw [Pform])

theorem part2 : S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have he : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hp : 0 < Real.exp 1 := Real.exp_pos 1
  rw [part1, part1]
  simp only [binomCut, Finset.sum_range_succ, Finset.sum_range_zero, he]
  norm_num [Nat.choose, Nat.factorial, Finset.sum_filter, Finset.sum_range_succ]
  constructor
  · rw [← sub_pos]
    have : (0:ℝ) < Real.exp 1 := hp
    field_simp
    nlinarith
  · rw [← sub_pos]
    field_simp
    nlinarith

theorem part3 (n m : ℕ) (a t r s : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 1 ≤ s) :
    (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤ S n a t ∧
      S n a t ≤ binomCut n m a + Real.exp (t * (s - 1)) / s ^ (m + 1) *
        ((1 + a) ^ n - binomCut n m a) := by
  set f : ℕ → ℝ := fun k => (n.choose k : ℝ) * a ^ k with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; positivity
  have hP : ∀ k, 0 ≤ P k t ∧ P k t ≤ 1 := by
    intro k
    rw [Pform]
    constructor
    · linarith [c_le_one ht.le k]
    · linarith [c_nonneg ht.le k]
  have hSdef : S n a t = ∑ k ∈ Finset.range (n + 1), f k * P k t := rfl
  have hbc : binomCut n m a = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), f k := rfl
  have hall : ∑ k ∈ Finset.range (n + 1), f k = (1 + a) ^ n := by
    have h := add_pow a 1 n
    rw [add_comm a 1] at h
    rw [h]
    exact Finset.sum_congr rfl (fun k _ => by simp [hf]; ring)
  have hsplit : ∑ k ∈ Finset.range (n + 1), f k =
      binomCut n m a + ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), f k := by
    rw [hbc, Finset.sum_filter_add_sum_filter_not]
  constructor
  · rw [hSdef, hbc, Finset.mul_sum]
    calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), (1 - Real.exp (t * (r - 1)) / r ^ m) * f k
        ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), f k * P k t := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkm : k ≤ m := (Finset.mem_filter.1 hk).2
          rw [Pform]
          have h1 := c_mono ht.le (show k ≤ m + 1 by omega)
          have h2 := c_lower ht hr hr1 m
          have := hf0 k
          nlinarith
      _ ≤ ∑ k ∈ Finset.range (n + 1), f k * P k t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => mul_nonneg (hf0 k) (hP k).1)
  · rw [hSdef, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m)]
    have e : (1 + a) ^ n - binomCut n m a = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), f k := by
      rw [← hall, hsplit]; ring
    rw [e, Finset.mul_sum]
    refine add_le_add ?_ ?_
    · rw [hbc]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have := (hP k).2
      have := hf0 k
      nlinarith
    · refine Finset.sum_le_sum (fun k hk => ?_)
      have hkm : m + 1 ≤ k := by have := (Finset.mem_filter.1 hk).2; omega
      rw [Pform]
      have := c_upper ht hs m k hkm
      have := hf0 k
      nlinarith


end OMA.Aux149

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨fun n a t ht => OMA.Aux149.part1 n a t, OMA.Aux149.part2, ?_⟩
  intro n m a t r s ha ht hr hr1 hs
  exact OMA.Aux149.part3 n m a t r s ha ht hr hr1 hs
