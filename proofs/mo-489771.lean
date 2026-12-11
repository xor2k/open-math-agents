import OMAStatements.S_mo_489771
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace OMA.S_mo_489771.Proof

private theorem sum_eq_range (n : ℕ) (f : ℕ → ℚ) :
    sumUpTo n f = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, Finset.sum_range_succ, ih]

private theorem sum_congr {n : ℕ} {f g : ℕ → ℚ}
    (h : ∀ i, i ≤ n → f i = g i) : sumUpTo n f = sumUpTo n g := by
  rw [sum_eq_range, sum_eq_range]
  exact Finset.sum_congr rfl fun i hi => h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem binom_eq_choose (n i : ℕ) : binom n i = n.choose i := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [binom, Nat.choose_succ_succ, ih]

private theorem binomial_sum (x y : ℚ) (n : ℕ) :
    sumUpTo n (fun i => (binom n i : ℚ) * x ^ i * y ^ (n - i)) = (x + y) ^ n := by
  rw [sum_eq_range, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [binom_eq_choose]
  ring

private theorem eval_basis {N i : ℕ} (hi : i ≤ N) (x : ℚ) :
    evalPoly N (basis i) x = x ^ i := by
  rw [evalPoly, sum_eq_range, Finset.sum_eq_single i]
  · simp [basis]
  · intro j _ hji
    simp [basis, hji]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim

private theorem w_chain (u m v : ℚ) (hm : m ≠ 0) :
    wGen u v = wGen u m * wGen m v := by
  simp only [wGen]
  calc
    u⁻¹ * v = u⁻¹ * ((m * m⁻¹) * v) := by rw [mul_inv_cancel₀ hm, one_mul]
    _ = _ := by simp only [mul_assoc]

private theorem t_chain (u m v : ℚ) :
    tGen u v = tGen u m + tGen m v := by
  unfold tGen
  ring

private theorem conv_mul_eq (N : ℕ) (c : ℕ → ℚ) (k l : ℚ) :
    convMul N (fun f => evalPoly N f k) (fun f => evalPoly N f l) c =
      evalPoly N c (k * l) := by
  change sumUpTo N _ = sumUpTo N _
  apply sum_congr
  intro n hn
  simp only [eval_basis hn, mul_pow, mul_assoc]

private theorem conv_add_eq (N : ℕ) (c : ℕ → ℚ) (k l : ℚ) :
    convAdd N (fun f => evalPoly N f k) (fun f => evalPoly N f l) c =
      evalPoly N c (k + l) := by
  change sumUpTo N _ = sumUpTo N _
  apply sum_congr
  intro n hn
  rw [← binomial_sum k l n]
  congr 1
  apply sum_congr
  intro i hi
  simp only [eval_basis (hi.trans hn), eval_basis ((Nat.sub_le n i).trans hn)]

private theorem unit_mul {p : ℕ} (hp : IsEuclidPrime p) {x y : ℚ}
    (hx : IsPLocalUnit p x) (hy : IsPLocalUnit p y) : IsPLocalUnit p (x * y) := by
  obtain ⟨a, b, ha, hb, hpa, hpb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, hpc, hpd, rfl⟩ := hy
  refine ⟨a * c, b * d, mul_ne_zero ha hc, mul_ne_zero hb hd, ?_, ?_, ?_⟩
  · exact fun h => (hp.2 a c h).elim hpa hpc
  · rw [Nat.cast_mul]
    exact fun h => (hp.2 (b : ℤ) (d : ℤ) h).elim hpb hpd
  · simp only [Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

private theorem unit_inv {p : ℕ} {x : ℚ} (hx : IsPLocalUnit p x) :
    IsPLocalUnit p x⁻¹ := by
  obtain ⟨a, b, ha, hb, hpa, hpb, rfl⟩ := hx
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb
  have ha' : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  rcases Int.natAbs_eq a with h | h
  · have hq : (a : ℚ) = (a.natAbs : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) h
    refine ⟨b, a.natAbs, hb', ha', ?_, ?_, ?_⟩
    · exact hpb
    · simpa only [← h] using hpa
    · rw [inv_div, hq, Int.cast_natCast]
  · have hq : (a : ℚ) = -(a.natAbs : ℚ) := by exact_mod_cast h
    refine ⟨-(b : ℤ), a.natAbs, neg_ne_zero.mpr hb', ha', ?_, ?_, ?_⟩
    · simpa only [dvd_neg] using hpb
    · exact fun hdvd => hpa (h ▸ dvd_neg.mpr hdvd)
    · rw [inv_div, hq, Int.cast_neg, Int.cast_natCast, div_neg_eq_neg_div, neg_div]

private theorem unit_one {p : ℕ} (hp : IsEuclidPrime p) : IsPLocalUnit p 1 := by
  have h : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro hdvd
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd
    have hp2 := hp.1
    omega
  exact ⟨1, 1, one_ne_zero, one_ne_zero, h, h, by norm_num⟩

end OMA.S_mo_489771.Proof

open OMA.S_mo_489771 OMA.S_mo_489771.Proof

theorem OMA.solution : type_of% @OMA.S_mo_489771.main := by
  refine ⟨?_, ?_, ?_, ?_, conv_mul_eq, conv_add_eq, ?_, ?_⟩
  · intro u m v _ hm
    exact ⟨w_chain u m v hm, fun n => by rw [w_chain u m v hm, mul_pow]⟩
  · intro u m v
    exact ⟨t_chain u m v, fun n => by
      rw [binomial_sum, ← t_chain u m v]⟩
  · intro u m₁ m₂ v hu hm₁ hm₂
    have h : wGen u m₁ * (wGen m₁ m₂ * wGen m₂ v) = wGen u v := by
      rw [← w_chain m₁ m₂ v hm₂, ← w_chain u m₁ v hm₁]
    exact ⟨h, by rw [mul_assoc]; exact h, inv_mul_cancel₀ hu⟩
  · intro u m₁ m₂ v
    unfold tGen
    exact ⟨by ring, by ring, sub_self u⟩
  · rw [conv_mul_eq, conv_add_eq]
    norm_num [evalPoly, sumUpTo, basis]
  · intro p hp
    exact ⟨unit_one hp, fun _ _ => unit_mul hp, fun _ => unit_inv,
      fun _ _ hc x y hx hy => hc (x * y) (unit_mul hp hx hy)⟩
