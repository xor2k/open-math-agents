import OMAStatements.S_oeis_a230059

namespace OMA.S_oeis_a230059_proof

open PowerSeries

private noncomputable def b (n : ℕ) : ℚ :=
  if n ≤ 1 then 0 else (((n - 1) ^ 2 - 1) / 12 : ℕ)

private lemma b_shift (n : ℕ) (hn : 8 ≤ n) :
    b n = b (n - 6) + ((n : ℚ) - 4) := by
  have h1 : ¬ (n ≤ 1) := by omega
  have h2 : ¬ (n - 6 ≤ 1) := by omega
  simp only [b, h1, h2, ↓reduceIte]
  have hnat : ((n - 1) ^ 2 - 1) / 12 = ((n - 6 - 1) ^ 2 - 1) / 12 + (n - 4) := by
    have hsq : (n - 1) ^ 2 - 1 = (n - 6 - 1) ^ 2 - 1 + (n - 4) * 12 := by
      have hge1 : 1 ≤ (n - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hge2 : 1 ≤ (n - 6 - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      zify [hge1, hge2, show 1 ≤ n by omega, show 6 ≤ n by omega, show 1 ≤ n - 6 by omega,
        show 4 ≤ n by omega]
      ring
    rw [hsq, Nat.add_mul_div_right _ _ (by norm_num)]
  rw [hnat]
  push_cast [show 4 ≤ n by omega]
  ring

private noncomputable def D : PowerSeries ℚ :=
  (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)

private lemma D_eq :
    D = 1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 4 +
      PowerSeries.X ^ 5 - PowerSeries.X ^ 6 := by
  dsimp [D]; ring

private lemma const_D : constantCoeff D ≠ 0 := by
  dsimp [D]
  simp

private lemma mk_b_mul_D :
    mk b * D = (PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℚ) := by
  ext n
  rw [D_eq]
  have hL :
      mk b * (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 4 +
          PowerSeries.X ^ 5 - PowerSeries.X ^ 6) =
        mk b - mk b * PowerSeries.X ^ 1 - mk b * PowerSeries.X ^ 2 +
          mk b * PowerSeries.X ^ 4 + mk b * PowerSeries.X ^ 5 - mk b * PowerSeries.X ^ 6 := by
    ring
  have hR :
      (PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℚ) =
        PowerSeries.X ^ 5 + PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
    ring
  rw [hL, hR]
  simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 14
    · interval_cases n <;> simp [b] <;> norm_num
    · have ih6 := ih (n - 6) (by omega)
      have h5 : ¬ (n = 5) := by omega
      have h6 : ¬ (n = 6) := by omega
      have h7 : ¬ (n = 7) := by omega
      have h5' : ¬ (n - 6 = 5) := by omega
      have h6' : ¬ (n - 6 = 6) := by omega
      have h7' : ¬ (n - 6 = 7) := by omega
      simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 4 ≤ n by omega,
        show 5 ≤ n by omega, show 6 ≤ n by omega, ↓reduceIte, h5, h6, h7]
      simp only [show 1 ≤ n - 6 by omega, show 2 ≤ n - 6 by omega, show 4 ≤ n - 6 by omega,
        show 5 ≤ n - 6 by omega, show 6 ≤ n - 6 by omega, ↓reduceIte, h5', h6', h7'] at ih6
      have hs0 := b_shift n (by omega)
      have hs1 := b_shift (n - 1) (by omega)
      have hs2 := b_shift (n - 2) (by omega)
      have hs4 := b_shift (n - 4) (by omega)
      have hs5 := b_shift (n - 5) (by omega)
      have hs6 := b_shift (n - 6) (by omega)
      simp only [Nat.sub_right_comm] at ih6 hs1 hs2 hs4 hs5 hs6
      push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 4 ≤ n by omega,
        show 5 ≤ n by omega, show 6 ≤ n by omega] at ih6 hs0 hs1 hs2 hs4 hs5 hs6
      linarith

private lemma a_eq_b (n : ℕ) : OMA.S_oeis_a230059.a n = b n := by
  have hinv : D * D⁻¹ = 1 := by
    rw [mul_comm]
    exact PowerSeries.inv_mul_cancel D const_D
  have hmk : mk b =
      (PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℚ) * D⁻¹ := by
    calc mk b = mk b * (D * D⁻¹) := by rw [hinv, mul_one]
      _ = (mk b * D) * D⁻¹ := by rw [mul_assoc]
      _ = (PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℚ) * D⁻¹ := by
        rw [mk_b_mul_D]
  rw [OMA.S_oeis_a230059.a]
  change coeff n ((PowerSeries.X ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2) : PowerSeries ℚ) * D⁻¹) = b n
  rw [← hmk, PowerSeries.coeff_mk]

private lemma b_rec (n : ℕ) (hn : 5 ≤ n) :
    b n = (1 / 2 : ℚ) * (-2 * b (n - 3) - 4 * b (n - 2) - 4 * b (n - 1) +
      (n : ℚ) ^ 2 - 5 * (n : ℚ) + 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h11 : n < 11
    · interval_cases n <;> simp [b] <;> norm_num
    · have ih6 := ih (n - 6) (by omega) (by omega)
      have hs0 := b_shift n (by omega)
      have hs1 := b_shift (n - 1) (by omega)
      have hs2 := b_shift (n - 2) (by omega)
      have hs3 := b_shift (n - 3) (by omega)
      simp only [Nat.sub_right_comm] at ih6 hs1 hs2 hs3
      push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
        show 6 ≤ n by omega] at ih6 hs0 hs1 hs2 hs3
      linarith

end OMA.S_oeis_a230059_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [OMA.S_oeis_a230059_proof.a_eq_b]
    have hnot : ¬ (n ≤ 1) := by omega
    simp [OMA.S_oeis_a230059_proof.b, hnot]
  · have hmk : PowerSeries.mk OMA.S_oeis_a230059.a =
        PowerSeries.mk OMA.S_oeis_a230059_proof.b := by
      ext n
      simp [PowerSeries.coeff_mk, OMA.S_oeis_a230059_proof.a_eq_b]
    rw [hmk]
    exact OMA.S_oeis_a230059_proof.mk_b_mul_D
  · intro n hn
    simp only [OMA.S_oeis_a230059_proof.a_eq_b]
    exact OMA.S_oeis_a230059_proof.b_rec n hn
