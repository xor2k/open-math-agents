import OMAStatements.S_mo_360991

/-!
Source: https://mathoverflow.net/questions/360991
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the flat/once-punctured torus model case. Simple closed curves on the
torus correspond to primitive slopes (p, q); the number of primitive pairs
with 1 <= p, q <= n is proved to satisfy n^2 / 4 <= count <= n^2, i.e. exact
quadratic growth of order L^(6g-6+2n) for g = 1, n = 1. Elementary sieve proof;
the general Mirzakhani asymptotic and its ergodic-theoretic proof on M_(g,n)
are not formalized.
-/

open OMA.S_mo_360991

theorem OMA.solution : type_of% @OMA.S_mo_360991.main := by
  intro n
  classical
  set S := Finset.Ioc 0 n ×ˢ Finset.Ioc 0 n with hS
  have hScard : S.card = n ^ 2 := by simp [hS, sq]
  have hbasel : ∀ m : ℕ, ∑ d ∈ Finset.Icc 2 (m + 2), (1 : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 4 - 1 / ((m : ℝ) + 2) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 from rfl, Finset.sum_Icc_succ_top (by omega)]
      have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep : (1 : ℝ) / (((m + 2 + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((m : ℝ) + 2) - 1 / (((m + 1 : ℕ) : ℝ) + 2) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hsum : ∑ d ∈ Finset.Icc 2 n, ((n / d : ℕ) : ℝ) ^ 2 ≤ 3 / 4 * (n : ℝ) ^ 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [Finset.Icc_eq_empty (by omega)]; simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      calc ∑ d ∈ Finset.Icc 2 (m + 2), (((m + 2) / d : ℕ) : ℝ) ^ 2
          ≤ ∑ d ∈ Finset.Icc 2 (m + 2), ((m + 2 : ℕ) : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro d hd
            have h1 : (((m + 2) / d : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
            have h2 : (0 : ℝ) ≤ (((m + 2) / d : ℕ) : ℝ) := Nat.cast_nonneg _
            calc (((m + 2) / d : ℕ) : ℝ) ^ 2 ≤ (((m + 2 : ℕ) : ℝ) / (d : ℝ)) ^ 2 := by
                  exact pow_le_pow_left₀ h2 h1 2
              _ = ((m + 2 : ℕ) : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by rw [div_pow]; ring
        _ = ((m + 2 : ℕ) : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 2 (m + 2), (1 : ℝ) / (d : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (3 / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := hbasel m
            have hp : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
            linarith
        _ = 3 / 4 * ((m + 2 : ℕ) : ℝ) ^ 2 := by ring
  have hsub : S.filter (fun x : ℕ × ℕ => ¬ Nat.Coprime x.1 x.2) ⊆
      (Finset.Icc 2 n).biUnion (fun d => S.filter (fun x : ℕ × ℕ => d ∣ x.1 ∧ d ∣ x.2)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hnc⟩ := hx
    rw [hS, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hxS
    rw [Finset.mem_biUnion]
    refine ⟨Nat.gcd x.1 x.2, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hg1 : Nat.gcd x.1 x.2 ≠ 1 := hnc
      have hg0 : 0 < Nat.gcd x.1 x.2 := Nat.gcd_pos_of_pos_left _ hxS.1.1
      have hgle : Nat.gcd x.1 x.2 ≤ x.1 := Nat.gcd_le_left _ hxS.1.1
      omega
    · rw [Finset.mem_filter]
      exact ⟨by rw [hS, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc]; exact hxS,
        Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have hcardd : ∀ d : ℕ, (S.filter (fun x : ℕ × ℕ => d ∣ x.1 ∧ d ∣ x.2)).card = (n / d) ^ 2 := by
    intro d
    rw [hS, Finset.filter_product (fun a : ℕ => d ∣ a) (fun a : ℕ => d ∣ a), Finset.card_product,
      Nat.Ioc_filter_dvd_card_eq_div, sq]
  have hnon : ((S.filter (fun x : ℕ × ℕ => ¬ Nat.Coprime x.1 x.2)).card : ℝ) ≤ 3 / 4 * (n : ℝ) ^ 2 := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    simp only [hcardd] at h1
    have h2 : ((S.filter (fun x : ℕ × ℕ => ¬ Nat.Coprime x.1 x.2)).card : ℝ) ≤
        ((∑ d ∈ Finset.Icc 2 n, (n / d) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hsplit : (S.filter (fun x : ℕ × ℕ => Nat.Coprime x.1 x.2)).card +
      (S.filter (fun x : ℕ × ℕ => ¬ Nat.Coprime x.1 x.2)).card = S.card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : Nat.Coprime x.1 x.2 <;> simp [h]
  have hpc : primCount n = (S.filter (fun x : ℕ × ℕ => Nat.Coprime x.1 x.2)).card := rfl
  rw [hScard] at hsplit
  constructor
  · have h3 : ((primCount n : ℕ) : ℝ) + ((S.filter (fun x : ℕ × ℕ => ¬ Nat.Coprime x.1 x.2)).card : ℝ)
        = (n : ℝ) ^ 2 := by rw [hpc]; exact_mod_cast hsplit
    have h4 : ((n ^ 2 : ℕ) : ℝ) ≤ ((4 * primCount n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  · rw [hpc]; omega
