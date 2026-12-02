import OMAStatements.S_mo_288164

namespace OMA.P_mo_288164

open Set Polynomial
open OMA.S_mo_288164 (count)

/-- If the reciprocal of `α` is between 3 and 4, each square plus one
  yields at least three hits for the polynomial `X + 1`. -/
private theorem count_lower_bound {β : ℝ} (hβ₃ : 3 < β) (hβ₄ : β < 4)
    {j : ℕ} (hj : 1 ≤ j) :
    3 * j ≤ count β⁻¹ (X + 1) 2 ((2 * j + 2) ^ 2) := by
  let S : Set (ℕ × ℕ) := Iio j ×ˢ Iio 3
  let T : Set ℕ := {n | 1 ≤ n ∧ n ≤ (2 * j + 2) ^ 2 ∧
    ∃ m : ℕ, ⌊((n : ℝ) + 1) * β⁻¹⌋ = (m : ℤ) ^ 2 + 1}
  let f (p : ℕ × ℕ) : ℕ := ⌊(((p.1 : ℝ) + 1) ^ 2 + 1) * β⌋₊ + p.2
  have hβ : 0 < β := by linarith
  have hhit (p : ℕ × ℕ) (hp : p ∈ S) :
      ⌊((f p : ℝ) + 1) * β⁻¹⌋ = ((p.1 : ℤ) + 1) ^ 2 + 1 := by
    have hb' : (p.2 : ℝ) ≤ 2 := by
      exact_mod_cast (show p.2 ≤ 2 by exact Nat.le_of_lt_succ hp.2)
    let q : ℝ := ((p.1 : ℝ) + 1) ^ 2 + 1
    have hq : 0 ≤ q * β := mul_nonneg (by dsimp [q]; positivity) hβ.le
    rw [Int.floor_eq_iff]
    simp only [f, Nat.cast_add]
    push_cast
    change q ≤ ((⌊q * β⌋₊ : ℝ) + p.2 + 1) * β⁻¹ ∧
      ((⌊q * β⌋₊ : ℝ) + p.2 + 1) * β⁻¹ < q + 1
    rw [← div_eq_mul_inv, le_div_iff₀ hβ, div_lt_iff₀ hβ]
    constructor
    · linarith [Nat.lt_floor_add_one (q * β), Nat.cast_nonneg (α := ℝ) p.2]
    · linarith [Nat.floor_le hq, hb', hβ₃]
  have hsub : f '' S ⊆ T := by
    rintro _ ⟨p, hp, rfl⟩
    have hm : (p.1 : ℝ) + 1 ≤ j := by
      exact_mod_cast (show p.1 + 1 ≤ j by exact Nat.succ_le_of_lt hp.1)
    have hb : (p.2 : ℝ) ≤ 2 := by
      exact_mod_cast (show p.2 ≤ 2 by exact Nat.le_of_lt_succ hp.2)
    let q : ℝ := ((p.1 : ℝ) + 1) ^ 2 + 1
    have hq : 1 ≤ q := le_add_of_nonneg_left (sq_nonneg _)
    have hqβ : 0 ≤ q * β := mul_nonneg (by linarith) hβ.le
    refine ⟨?_, ?_, p.1 + 1, ?_⟩
    · change 1 ≤ ⌊q * β⌋₊ + p.2
      have hfloor : 1 ≤ ⌊q * β⌋₊ := (Nat.le_floor_iff' (by decide)).2 (by
        push_cast
        exact one_le_mul_of_one_le_of_one_le hq (by linarith))
      omega
    · have hqj : q ≤ (j : ℝ) ^ 2 + 1 := by
        dsimp [q]
        gcongr
      have hqβj : q * β ≤ ((j : ℝ) ^ 2 + 1) * 4 := by
        gcongr
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hbound : (⌊q * β⌋₊ : ℝ) + p.2 ≤ (2 * (j : ℝ) + 2) ^ 2 := by
        nlinarith [Nat.floor_le hqβ]
      change ⌊q * β⌋₊ + p.2 ≤ (2 * j + 2) ^ 2
      exact_mod_cast hbound
    · simpa only [Nat.cast_add, Nat.cast_one] using hhit p hp
  have hinj : InjOn f S := by
    intro p hp p' hp' heq
    have hsquare : ((p.1 : ℤ) + 1) ^ 2 + 1 = ((p'.1 : ℤ) + 1) ^ 2 + 1 :=
      (hhit p hp).symm.trans (heq ▸ hhit p' hp')
    have hsquareInt := add_right_cancel hsquare
    have hsquareNat : (p.1 + 1) ^ 2 = (p'.1 + 1) ^ 2 := by
      exact_mod_cast hsquareInt
    have hfst := Nat.pow_left_injective (by decide : 2 ≠ 0) hsquareNat
    have hp₁ : p.1 = p'.1 := by omega
    refine Prod.ext hp₁ ?_
    simpa [f, hp₁] using heq
  have hfin : T.Finite :=
    (finite_Icc 1 ((2 * j + 2) ^ 2)).subset fun _ hn => ⟨hn.1, hn.2.1⟩
  have hc := Set.ncard_le_ncard hsub hfin
  rw [hinj.ncard_image] at hc
  simpa [S, T, count, mul_comm, Polynomial.eval_add] using hc

end OMA.P_mo_288164

/-- For `α = 1 / (2 + √2)`, there are at least `3j` hits up to `(2j + 2)^2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288164.main) := by
  intro h
  let β : ℝ := 2 + Real.sqrt 2
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsqrt₀ := Real.sqrt_nonneg 2
  have hβ₃ : 3 < β := by dsimp [β]; nlinarith
  have hβ₄ : β < 4 := by dsimp [β]; nlinarith
  have hirr : Irrational β⁻¹ := by
    apply (irrational_inv_iff).2
    simpa [β] using irrational_sqrt_two.intCast_add 2
  have ht := h β⁻¹ hirr (Polynomial.X + 1) 2 (by decide)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (ht.eventually_lt_const (show (1 : ℝ) < 5 / 4 by norm_num))
  let j := N₀ + 5
  have hj : 5 ≤ j := by dsimp [j]; omega
  have hN : N₀ ≤ (2 * j + 2) ^ 2 := by dsimp [j]; nlinarith
  have hub := hN₀ _ hN
  have hlb := OMA.P_mo_288164.count_lower_bound hβ₃ hβ₄ (show 1 ≤ j by omega)
  have hroot : (((2 * j + 2) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) =
      2 * (j : ℝ) + 2 := by
    push_cast
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [hroot, div_lt_iff₀ (by positivity)] at hub
  have hlb' : (3 : ℝ) * j ≤ (OMA.S_mo_288164.count β⁻¹ (Polynomial.X + 1) 2
      ((2 * j + 2) ^ 2) : ℝ) := by exact_mod_cast hlb
  have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
  linarith
