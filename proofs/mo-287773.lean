import OMAStatements.S_mo_287773
import Mathlib

namespace OMA.Aux287773

open Polynomial

open OMA.S_mo_287773

theorem p4 : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ∑ i, |rts i * n - round (rts i * n)| := by
  rintro ⟨c, hc, h⟩
  set m : ℕ := ⌈4 / c⌉₊ + 1 with hm
  have hm1 : (4 / c : ℝ) ≤ m := by
    have := Nat.le_ceil (4 / c); rw [hm]; push_cast; linarith
  have hmpos : (0:ℝ) < m := by positivity
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (√2) (n := m ^ 3) (by positivity)
  have hk0' : 0 < k.toNat := by omega
  have hkc : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0.le
    exact_mod_cast this
  have hsum : ∑ i, |rts i * (k.toNat : ℝ) - round (rts i * (k.toNat : ℝ))| ≤ 4 * (1 / ((m ^ 3 : ℕ) + 1)) := by
    have hz : ∀ x : ℝ, |x - round x| ≤ |x - j| := fun x => round_le x j
    have hkR : ((k.toNat : ℕ) : ℝ) = (k:ℝ) := hkc
    have hjk' : |(k:ℝ) * √2 - j| ≤ 1 / (((m ^ 3 : ℕ) : ℝ) + 1) := hjk
    have a1 : |√2 * (k.toNat : ℝ) - round (√2 * (k.toNat : ℝ))| ≤ 1 / (((m ^ 3 : ℕ) : ℝ) + 1) := by
      refine (hz _).trans ?_; rw [hkR, mul_comm]; exact hjk'
    have a2 : |-(√2 * (k.toNat : ℝ)) - round (-(√2 * (k.toNat : ℝ)))| ≤ 1 / (((m ^ 3 : ℕ) : ℝ) + 1) := by
      refine (round_le _ (-j)).trans ?_
      have : |-(√2 * (k.toNat : ℝ)) - ((-j : ℤ) : ℝ)| = |(k:ℝ) * √2 - j| := by
        rw [hkR, ← abs_neg]; congr 1; push_cast; ring
      rw [this]; exact hjk'
    simp only [rts, Fin.sum_univ_four]
    simp
    push_cast at a1 a2
    rw [one_div] at a1 a2
    linarith
  have h1 := h k.toNat hk0'
  have h2 : ((m:ℝ) ^ 3) ^ (-(1/3:ℝ)) ≤ (k.toNat : ℝ) ^ (-(1/3:ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hk0') _ (by norm_num)
    rw [hkc]; exact_mod_cast hkN
  have h3 : ((m:ℝ) ^ 3) ^ (-(1/3:ℝ)) = 1 / m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]
    norm_num
    rw [Real.rpow_neg_one]
  have hm1' : 4 ≤ c * m := by
    have := (div_le_iff₀ hc).1 hm1; linarith
  have hm2 : (1:ℝ) ≤ m := by rw [hm]; push_cast; have : (0:ℝ) ≤ ⌈4 / c⌉₊ := by positivity
                             linarith
  have key : c * (1 / (m:ℝ)) ≤ 4 * (1 / ((m:ℝ) ^ 3 + 1)) := by
    have := h2.trans' (le_of_eq h3.symm) |>.trans' (le_refl _)
    have h4 : c * (1 / (m:ℝ)) ≤ c * (k.toNat : ℝ) ^ (-(1/3:ℝ)) := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hc.le
    push_cast at hsum
    linarith
  rw [mul_one_div, mul_one_div, div_le_div_iff₀ hmpos (by positivity)] at key
  nlinarith [mul_pos hc hmpos, mul_nonneg hc.le (sq_nonneg ((m:ℝ) - 1)), sq_nonneg (m:ℝ)]

theorem p1 : (∏ i, (X - C (rts i))) = ((X ^ 2 - 2) ^ 2 : ℤ[X]).map (Int.castRingHom ℝ) := by
  have h2 : (C (√2) : ℝ[X]) * C (√2) = C 2 := by
    rw [← C_mul]; congr 1; exact Real.mul_self_sqrt (by norm_num)
  simp only [rts, Fin.prod_univ_four]
  simp [Polynomial.map_pow, Polynomial.map_sub]
  have : (2 : ℝ[X]) = C 2 := (map_ofNat C 2).symm
  rw [this, ← h2]
  ring

theorem p2 : ∀ i, Irrational (rts i) := by
  intro i
  fin_cases i <;> simp [rts, irrational_sqrt_two]

theorem p3 : (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (rts i - rts j)) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (Finset.prod_eq_zero (show (1:Fin 4) ∈ Finset.Ioi 0 by decide) (by simp [rts]))

theorem main' :
    (∏ i, (X - C (rts i))) = ((X ^ 2 - 2) ^ 2 : ℤ[X]).map (Int.castRingHom ℝ) ∧
    (∀ i, Irrational (rts i)) ∧
    (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (rts i - rts j)) = 0 ∧
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ∑ i, |rts i * n - round (rts i * n)| := ⟨p1, p2, p3, p4⟩

end OMA.Aux287773

theorem OMA.solution : type_of% @OMA.S_mo_287773.main := OMA.Aux287773.main'
