import OMAStatements.S_mo_181713
open OMA.S_mo_181713

lemma OMA.mo181713_finite_product {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℂ)
    (h : ∀ i ∈ S, Multipliable (f i)) :
    Multipliable (fun n => ∏ i ∈ S, f i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      simpa only [Finset.prod_insert hi] using
        (h i (Finset.mem_insert_self i S)).mul
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma OMA.mo181713_inverse_product (f : ℕ → ℂ)
    (hf : Summable (fun n => ‖f n‖)) (hsmall : ∀ n, ‖f n‖ ≤ 1 / 2) :
    Multipliable (fun n => (1 - f n)⁻¹) := by
  have hden (n : ℕ) : 1 / 2 ≤ ‖1 - f n‖ := by
    have hh : 1 - ‖f n‖ ≤ ‖1 - f n‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (f n)
    linarith [hsmall n]
  have hsum : Summable (fun n => ‖f n / (1 - f n)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ (hf.mul_left 2)
    intro n
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden n))]
    have hh := mul_le_mul_of_nonneg_left (hden n) (norm_nonneg (f n))
    linarith
  have heq (n : ℕ) : 1 + f n / (1 - f n) = (1 - f n)⁻¹ := by
    have hn : (1 - f n : ℂ) ≠ 0 := by
      intro hz
      have hh := hden n
      rw [hz, norm_zero] at hh
      norm_num at hh
    rw [← one_div]
    field_simp [hn]
    ring
  simpa only [heq] using multipliable_one_add_of_summable hsum

theorem OMA.solution : type_of% @OMA.S_mo_181713.main := by
  classical
  intro g α hg hα s hs
  obtain ⟨C, hC⟩ := hg
  let p : ℝ := 1 / 2 - s.re
  have hp : p < -1 := by
    dsimp [p]
    linarith
  let b : ℕ → ℝ := fun n => (n : ℝ) ^ p
  have hb : Summable b := Real.summable_nat_rpow.mpr hp
  have hb₀ (n : ℕ) : 0 ≤ b n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hterm (n : ℕ) (hn : 2 ≤ n) (i : Fin (g n)) :
      ‖α n i * Complex.cpow (n : ℂ) (-s)‖ ≤ b n := by
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpow : ‖Complex.cpow (n : ℂ) (-s)‖ = (n : ℝ) ^ (-s.re) :=
      Complex.norm_cpow_eq_rpow_re_of_pos hn₀ _
    rw [norm_mul, hpow]
    calc
      ‖α n i‖ * (n : ℝ) ^ (-s.re) ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (hα n hn i) (Real.rpow_nonneg hn₀.le _)
      _ = b n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn₀]
        rfl
  have hbhalf (n : ℕ) (hn : 2 ≤ n) : b n ≤ 1 / 2 := by
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₁ : (1 : ℝ) ≤ n := by linarith
    calc
      b n ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ hp.le
      _ = (n : ℝ)⁻¹ := by rw [Real.rpow_neg (by positivity), Real.rpow_one]
      _ ≤ 1 / 2 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn₂
  constructor
  · refine Summable.of_nonneg_of_le ?_ ?_ (hb.mul_left (C : ℝ))
    · intro n
      split_ifs
      · exact Finset.sum_nonneg fun i hi => norm_nonneg _
      · exact le_rfl
    · intro n
      by_cases hn : 2 ≤ n
      · rw [if_pos hn]
        calc
          _ ≤ ∑ _i : Fin (g n), b n := Finset.sum_le_sum fun i _ => hterm n hn i
          _ = (g n : ℝ) * b n := by simp
          _ ≤ (C : ℝ) * b n :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hC n) (hb₀ n)
      · rw [if_neg hn]
        exact mul_nonneg (Nat.cast_nonneg C) (hb₀ n)
  · let z (i n : ℕ) : ℂ :=
      if hn : 2 ≤ n then
        if hi : i < g n then α n ⟨i, hi⟩ * Complex.cpow (n : ℂ) (-s) else 0
      else 0
    have hz (i n : ℕ) : ‖z i n‖ ≤ b n := by
      by_cases hn : 2 ≤ n
      · by_cases hi : i < g n
        · simpa [z, hn, hi] using hterm n hn ⟨i, hi⟩
        · simpa [z, hn, hi] using hb₀ n
      · simpa [z, hn] using hb₀ n
    have hzhalf (i n : ℕ) : ‖z i n‖ ≤ 1 / 2 := by
      by_cases hn : 2 ≤ n
      · exact (hz i n).trans (hbhalf n hn)
      · simp [z, hn]
    have hprod : Multipliable (fun n => ∏ i ∈ Finset.range C, (1 - z i n)⁻¹) :=
      OMA.mo181713_finite_product _ _ fun i _ =>
        OMA.mo181713_inverse_product (z i)
          (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hz i) hb) (hzhalf i)
    have heq (n : ℕ) :
        (∏ i ∈ Finset.range C, (1 - z i n)⁻¹) =
          if 2 ≤ n then
            ∏ i : Fin (g n), (1 - α n i * Complex.cpow (n : ℂ) (-s))⁻¹
          else 1 := by
      by_cases hn : 2 ≤ n
      · rw [if_pos hn, ← Finset.prod_subset (Finset.range_mono (hC n))]
        · rw [← Fin.prod_univ_eq_prod_range]
          apply Finset.prod_congr rfl
          intro i _
          simp [z, hn, i.isLt]
        · intro i _ hi
          have hi' : ¬ i < g n := by simpa using hi
          simp [z, hn, hi']
      · simp [z, hn]
    simpa only [heq] using hprod
