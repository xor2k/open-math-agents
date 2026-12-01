import OMAStatements.S_arxiv_2312_08842

open Finset

private lemma paired_fractions (a b : ℂ) (hab : a ≠ b) :
    a / (a - b) + b / (b - a) = 1 := by
  rw [← neg_sub a b, div_neg, ← sub_eq_add_neg, ← sub_div, div_self (sub_ne_zero.mpr hab)]

private lemma twice_same_family_sum {n : ℕ} (u : Fin n → ℂ) (hu : Function.Injective u) :
    2 * (∑ i, ∑ j ∈ univ.erase i, u i / (u i - u j)) = (n : ℂ) * ((n : ℂ) - 1) := by
  have erase_eq (i : Fin n) :
      (∑ j ∈ univ.erase i, u i / (u i - u j)) = ∑ j, u i / (u i - u j) := by
    rw [← sum_erase_add univ (fun j => u i / (u i - u j)) (mem_univ i)]
    simp
  simp_rw [erase_eq, two_mul]
  calc
    _ = ∑ i, ∑ j, (u i / (u i - u j) + u j / (u j - u i)) := by
      simp only [sum_add_distrib]
      congr 1
      exact sum_comm
    _ = ∑ _i : Fin n, ((n : ℂ) - 1) := by
      apply sum_congr rfl
      intro i _
      have pair (j : Fin n) :
          u i / (u i - u j) + u j / (u j - u i) = 1 - (if i = j then 1 else 0) := by
        by_cases hij : i = j
        · simp [hij]
        · simpa [hij] using paired_fractions (u i) (u j) (fun h => hij (hu h))
      simp_rw [pair, sum_sub_distrib]
      simp
    _ = _ := by simp [nsmul_eq_mul, mul_sub]

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs_inj ht_inj hst hs₀ _hs₁ ht₀ hs ht
  dsimp only
  have weight_s (i : Fin d₀) :
      (1 / 2) * (s i / (s i - 1)) + m + (∑ j, s i / (s i - t j)) -
        (∑ j ∈ univ.erase i, s i / (s i - s j)) = 0 := by
    have h := congrArg (fun z => s i * z) (hs i)
    simp only [mul_zero, mul_sub, mul_add, mul_sum, ← mul_div_assoc, mul_one,
      mul_div_cancel_left₀ m (hs₀ i)] at h
    have normalize : s i / 2 / (s i - 1) = (1 / 2) * (s i / (s i - 1)) := by ring
    rwa [normalize] at h
  have weight_t (j : Fin d₁) :
      l + (∑ i, t j / (t j - s i)) - (∑ i ∈ univ.erase j, t j / (t j - t i)) = 0 := by
    have h := congrArg (fun z => t j * z) (ht j)
    simpa only [mul_zero, mul_sub, mul_add, mul_sum, ← mul_div_assoc, mul_one,
      mul_div_cancel_left₀ l (ht₀ j)] using h
  have sum_s := sum_congr (s₁ := univ) rfl (fun i _ => weight_s i)
  have sum_t := sum_congr (s₁ := univ) rfl (fun j _ => weight_t j)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const_zero,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sum_s sum_t
  have cross_pair :
      (∑ i, ∑ j, s i / (s i - t j)) + (∑ j, ∑ i, t j / (t j - s i)) =
        (d₀ : ℂ) * (d₁ : ℂ) := by
    rw [sum_comm (f := fun j i => t j / (t j - s i)), ← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Fin d₀, ∑ _j : Fin d₁, (1 : ℂ) := by
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
          paired_fractions (s i) (t j) (hst i j)
      _ = _ := by simp [nsmul_eq_mul]
  linear_combination 2 * sum_s + 2 * sum_t - 2 * cross_pair +
    twice_same_family_sum s hs_inj + twice_same_family_sum t ht_inj
