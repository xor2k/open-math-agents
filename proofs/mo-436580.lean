import OMAStatements.S_mo_436580
import Mathlib

namespace OMA.P_mo_436580

open OMA.S_mo_436580

lemma sin_pi_div_five_sq : (2 * Real.sin (Real.pi / 5)) ^ 2 = (5 - Real.sqrt 5) / 2 := by
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hsq : Real.sin (Real.pi / 5) ^ 2 = 1 - Real.cos (Real.pi / 5) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
  rw [mul_pow, hsq, hcos]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith [hs5]

lemma sin_two_pi_div_five_sq : (2 * Real.sin (2 * Real.pi / 5)) ^ 2 = (5 + Real.sqrt 5) / 2 := by
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hdouble : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  have hsq : Real.sin (2 * Real.pi / 5) ^ 2 = 1 - Real.cos (2 * Real.pi / 5) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * Real.pi / 5)]
  rw [mul_pow, hsq, hdouble, hcos]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h1 : (2 * ((1 + Real.sqrt 5) / 4) ^ 2 - 1) = (Real.sqrt 5 - 1) / 4 := by
    nlinarith [hs5]
  rw [h1]; nlinarith [hs5]

end OMA.P_mo_436580

open OMA.P_mo_436580 OMA.S_mo_436580 in
theorem OMA.solution : type_of% @OMA.S_mo_436580.main := by
  intro ℓ g a b c
  have hsin_pi3 : 2 * Real.sin (Real.pi / 3) = Real.sqrt 3 := by
    rw [Real.sin_pi_div_three]; ring
  have hsin_2pi3 : 2 * Real.sin (2 * Real.pi / 3) = Real.sqrt 3 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]; ring
  have hsin_pi4 : 2 * Real.sin (Real.pi / 4) = Real.sqrt 2 := by
    rw [Real.sin_pi_div_four]; ring
  have hsin_3pi4 : 2 * Real.sin (3 * Real.pi / 4) = Real.sqrt 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]; ring
  have hsin_pi2 : 2 * Real.sin (Real.pi / 2) = 2 := by
    rw [Real.sin_pi_div_two]; norm_num
  have hpow_even_sqrt : ∀ (x : ℝ) (hx : 0 ≤ x) (g : ℕ),
      (Real.sqrt x) ^ ((2 : ℤ) - 2 * (g : ℤ)) = x ^ ((1 : ℤ) - (g : ℤ)) := fun x hx g => by
    have hsq : (Real.sqrt x) ^ (2 : ℤ) = x := by
      rw [zpow_two, ← sq, Real.sq_sqrt hx]
    rw [show (2 : ℤ) - 2 * (g : ℤ) = 2 * (1 - (g : ℤ)) by ring, zpow_mul, hsq]
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hℓ1 : verlindeSL2 1 g = (2 : ℝ) ^ g := by
    unfold verlindeSL2
    dsimp only
    rw [show (1 + 2 - 1 : ℕ) = 2 by norm_num, hIcc2, Finset.sum_pair (by decide)]
    rw [show Real.pi * ((1 : ℕ) : ℝ) / ((1 + 2 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
      show Real.pi * ((2 : ℕ) : ℝ) / ((1 + 2 : ℕ) : ℝ) = 2 * Real.pi / 3 by push_cast; ring,
      hsin_pi3, hsin_2pi3, hpow_even_sqrt 3 (by norm_num) g]
    have h2 : (2 * ((1 + 2 : ℕ) : ℝ)) ^ ((g : ℤ) - 1) = (2 : ℝ) ^ ((g : ℤ) - 1) * (3 : ℝ) ^ ((g : ℤ) - 1) := by
      rw [show (2 * ((1 + 2 : ℕ) : ℝ)) = 2 * 3 by norm_num, mul_zpow]
    rw [h2]
    have h3 : (3 : ℝ) ^ ((g : ℤ) - 1) * (3 : ℝ) ^ ((1 : ℤ) - (g : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), show (g : ℤ) - 1 + (1 - g) = 0 by ring, zpow_zero]
    calc (2 : ℝ) ^ ((g : ℤ) - 1) * (3 : ℝ) ^ ((g : ℤ) - 1) *
          ((3 : ℝ) ^ ((1 : ℤ) - (g : ℤ)) + (3 : ℝ) ^ ((1 : ℤ) - (g : ℤ)))
        = (2 : ℝ) ^ ((g : ℤ) - 1) * 2 * ((3 : ℝ) ^ ((g : ℤ) - 1) * (3 : ℝ) ^ ((1 : ℤ) - (g : ℤ))) := by ring
      _ = (2 : ℝ) ^ ((g : ℤ) - 1) * (2 : ℝ) ^ (1 : ℤ) := by rw [h3, mul_one, zpow_one]
      _ = (2 : ℝ) ^ ((g : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (g : ℤ) - 1 + 1 = g by ring]
      _ = (2 : ℝ) ^ g := zpow_natCast 2 g
  have hℓ2_pos : 1 ≤ g → verlindeSL2 2 g = (2 : ℝ) ^ (g - 1) * ((2 : ℝ) ^ g + 1) := fun hg => by
    unfold verlindeSL2
    dsimp only
    rw [show (2 + 2 - 1 : ℕ) = 3 by norm_num, hIcc3,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show Real.pi * ((1 : ℕ) : ℝ) / ((2 + 2 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring,
      show Real.pi * ((2 : ℕ) : ℝ) / ((2 + 2 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      show Real.pi * ((3 : ℕ) : ℝ) / ((2 + 2 : ℕ) : ℝ) = 3 * Real.pi / 4 by push_cast; ring,
      hsin_pi4, hsin_pi2, hsin_3pi4, hpow_even_sqrt 2 (by norm_num) g]
    have h8 : (2 * ((2 + 2 : ℕ) : ℝ)) ^ ((g : ℤ) - 1) = (2 : ℝ) ^ (3 * (g - 1)) := by
      rw [show (2 * ((2 + 2 : ℕ) : ℝ)) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        show (g : ℤ) - 1 = ((g - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← pow_mul]
    have hp1 : (2 : ℝ) ^ ((1 : ℤ) - (g : ℤ)) = ((2 : ℝ) ^ (g - 1))⁻¹ := by
      rw [show (1 : ℤ) - (g : ℤ) = -((g - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hp2 : (2 : ℝ) ^ ((2 : ℤ) - 2 * (g : ℤ)) = ((2 : ℝ) ^ (2 * (g - 1)))⁻¹ := by
      rw [show (2 : ℤ) - 2 * (g : ℤ) = -((2 * (g - 1) : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [h8, hp1, hp2]
    have h2ne : (2 : ℝ) ^ (g - 1) ≠ 0 := by positivity
    have h2ne2 : (2 : ℝ) ^ (2 * (g - 1)) ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (3 * (g - 1)) = (2 : ℝ) ^ (g - 1) * (2 : ℝ) ^ (2 * (g - 1)) := by
      rw [← pow_add]; congr 1; omega
    have hpowg : (2 : ℝ) ^ g = 2 * (2 : ℝ) ^ (g - 1) := by
      calc (2 : ℝ) ^ g = (2 : ℝ) ^ ((g - 1) + 1) := by congr 1; omega
        _ = 2 * (2 : ℝ) ^ (g - 1) := by rw [pow_succ]; ring
    rw [hpow2, hpowg]
    have hsq_eq : (2 : ℝ) ^ (2 * (g - 1)) = (2 : ℝ) ^ (g - 1) * (2 : ℝ) ^ (g - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hsq_eq]
    field_simp [h2ne]
    ring
  have hℓ2_0 : verlindeSL2 2 0 = 1 := by
    unfold verlindeSL2
    dsimp only
    rw [show (2 + 2 - 1 : ℕ) = 3 by norm_num, hIcc3,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (2 * ((2 + 2 : ℕ) : ℝ)) = 8 by norm_num,
      show Real.pi * ((1 : ℕ) : ℝ) / ((2 + 2 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring,
      show Real.pi * ((2 : ℕ) : ℝ) / ((2 + 2 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      show Real.pi * ((3 : ℕ) : ℝ) / ((2 + 2 : ℕ) : ℝ) = 3 * Real.pi / 4 by push_cast; ring,
      hsin_pi4, hsin_pi2, hsin_3pi4]
    simp only [Nat.cast_zero, zero_sub, sub_zero, zpow_neg_one, zpow_two, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hℓ_g1 : verlindeSL2 ℓ 1 = (ℓ : ℝ) + 1 := by
    unfold verlindeSL2
    dsimp only
    simp only [Nat.cast_one, sub_self, mul_one, zpow_zero, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, one_mul]
    rw [show ℓ + 2 - 1 + 1 - 1 = ℓ + 1 by omega]
    push_cast; ring
  have hℓ0_0 : verlindeSL2 0 0 = 1 := by
    unfold verlindeSL2; dsimp only
    rw [show (0 + 2 - 1 : ℕ) = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton]
    rw [show (2 * ((0 + 2 : ℕ) : ℝ)) = 4 by norm_num,
      show Real.pi * ((1 : ℕ) : ℝ) / ((0 + 2 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring, hsin_pi2]
    norm_num
  have hsin_3pi5 : 2 * Real.sin (3 * Real.pi / 5) = 2 * Real.sin (2 * Real.pi / 5) := by
    rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub]
  have hsin_4pi5 : 2 * Real.sin (4 * Real.pi / 5) = 2 * Real.sin (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  have hℓ3_0 : verlindeSL2 3 0 = 1 := by
    unfold verlindeSL2; dsimp only
    rw [show (3 + 2 - 1 : ℕ) = 4 by norm_num, hIcc4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (2 * ((3 + 2 : ℕ) : ℝ)) = 10 by norm_num,
      show Real.pi * ((1 : ℕ) : ℝ) / ((3 + 2 : ℕ) : ℝ) = Real.pi / 5 by push_cast; ring,
      show Real.pi * ((2 : ℕ) : ℝ) / ((3 + 2 : ℕ) : ℝ) = 2 * Real.pi / 5 by push_cast; ring,
      show Real.pi * ((3 : ℕ) : ℝ) / ((3 + 2 : ℕ) : ℝ) = 3 * Real.pi / 5 by push_cast; ring,
      show Real.pi * ((4 : ℕ) : ℝ) / ((3 + 2 : ℕ) : ℝ) = 4 * Real.pi / 5 by push_cast; ring,
      hsin_3pi5, hsin_4pi5]
    have h0_1 : (2 * Real.sin (Real.pi / 5)) ^ ((2 : ℤ) - 2 * ((0 : ℕ) : ℤ)) = (5 - Real.sqrt 5) / 2 := by
      rw [show ((2 : ℤ) - 2 * ((0 : ℕ) : ℤ)) = (2 : ℕ) by norm_num, zpow_natCast, sin_pi_div_five_sq]
    have h0_2 : (2 * Real.sin (2 * Real.pi / 5)) ^ ((2 : ℤ) - 2 * ((0 : ℕ) : ℤ)) = (5 + Real.sqrt 5) / 2 := by
      rw [show ((2 : ℤ) - 2 * ((0 : ℕ) : ℤ)) = (2 : ℕ) by norm_num, zpow_natCast, sin_two_pi_div_five_sq]
    rw [h0_1, h0_2]
    norm_num
    ring
  have hℓ3_2 : verlindeSL2 3 2 = 20 := by
    unfold verlindeSL2; dsimp only
    rw [show (3 + 2 - 1 : ℕ) = 4 by norm_num, hIcc4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (2 * ((3 + 2 : ℕ) : ℝ)) = 10 by norm_num,
      show Real.pi * ((1 : ℕ) : ℝ) / ((3 + 2 : ℕ) : ℝ) = Real.pi / 5 by push_cast; ring,
      show Real.pi * ((2 : ℕ) : ℝ) / ((3 + 2 : ℕ) : ℝ) = 2 * Real.pi / 5 by push_cast; ring,
      show Real.pi * ((3 : ℕ) : ℝ) / ((3 + 2 : ℕ) : ℝ) = 3 * Real.pi / 5 by push_cast; ring,
      show Real.pi * ((4 : ℕ) : ℝ) / ((3 + 2 : ℕ) : ℝ) = 4 * Real.pi / 5 by push_cast; ring,
      hsin_3pi5, hsin_4pi5]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hinv1 : ((5 - Real.sqrt 5) / 2)⁻¹ = (5 + Real.sqrt 5) / 10 :=
      inv_eq_of_mul_eq_one_right (by nlinarith [hs5])
    have hinv2 : ((5 + Real.sqrt 5) / 2)⁻¹ = (5 - Real.sqrt 5) / 10 :=
      inv_eq_of_mul_eq_one_right (by nlinarith [hs5])
    have h2_1 : (2 * Real.sin (Real.pi / 5)) ^ ((2 : ℤ) - 2 * ((2 : ℕ) : ℤ)) = (5 + Real.sqrt 5) / 10 := by
      rw [show ((2 : ℤ) - 2 * ((2 : ℕ) : ℤ)) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
        sin_pi_div_five_sq, hinv1]
    have h2_2 : (2 * Real.sin (2 * Real.pi / 5)) ^ ((2 : ℤ) - 2 * ((2 : ℕ) : ℤ)) = (5 - Real.sqrt 5) / 10 := by
      rw [show ((2 : ℤ) - 2 * ((2 : ℕ) : ℤ)) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
        sin_two_pi_div_five_sq, hinv2]
    rw [h2_1, h2_2]
    norm_num
    ring
  refine ⟨hℓ1, hℓ2_pos, hℓ2_0, hℓ_g1, ⟨hℓ0_0, hℓ3_0, hℓ3_2⟩, ?_, ?_, ?_⟩
  · constructor <;> (unfold fusionSL2; congr 1; apply propext; omega)
  · unfold fusionSL2; split_ifs <;> omega
  · intro ha hc; unfold fusionSL2
    by_cases h : a = c
    · subst h; simp only [ite_true]; split_ifs with hp
      · rfl
      · exfalso; apply hp; omega
    · simp only [h, ite_false]; split_ifs with hp
      · exfalso; omega
      · rfl
