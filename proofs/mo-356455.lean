import OMAStatements.S_mo_356455

open OMA.S_mo_356455

private theorem evolve_le_add_births (cap x : ℕ) (path : List Bool) :
    evolve cap x path ≤ x + births path := by
  induction path generalizing x with
  | nil => simp [evolve, births]
  | cons b path ih =>
      cases b with
      | false =>
          have h := ih (x - 1)
          simp [evolve, births]
          omega
      | true =>
          have h := ih (min cap (x + 1))
          have hmin := min_le_right cap (x + 1)
          simp [evolve, births]
          omega

private theorem add_births_le_evolve_add_deaths (cap x : ℕ) (path : List Bool)
    (hcap : x + births path ≤ cap) :
    x + births path ≤ evolve cap x path + deaths path := by
  induction path generalizing x with
  | nil => simp [evolve, births, deaths]
  | cons b path ih =>
      cases b with
      | false =>
          simp [evolve, births, deaths] at hcap ⊢
          have h := ih (x - 1) (by omega)
          omega
      | true =>
          simp [evolve, births, deaths] at hcap ⊢
          have hstep : x + 1 ≤ cap := by omega
          rw [min_eq_right hstep]
          have h := ih (x + 1) (by omega)
          omega

theorem OMA.solution : type_of% @OMA.S_mo_356455.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r i
    exact (pow_succ r i).symm
  · intro cap r α M hr hα f g hf hg hrec
    let C : ℝ := 2 * M / (r - 1)
    have hrpos : 0 < r := zero_lt_one.trans hr
    have hrsub : 0 < r - 1 := sub_pos.mpr hr
    have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
    have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) hM) hrsub.le
    have hCeq : (r - 1) * C = 2 * M := by
      rw [mul_comm (r - 1) C]
      exact div_mul_cancel₀ _ hrsub.ne'
    have forcing (i : ℕ) : |α * g i - f i| ≤ 2 * M := by
      have hαg : |α * g i| ≤ M := by
        rw [abs_mul, abs_of_pos hα, mul_comm α]
        exact (le_div_iff₀ hα).mp (hg i)
      calc
        |α * g i - f i| ≤ |α * g i| + |f i| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (α * g i) (-f i)
        _ ≤ M + M := add_le_add hαg (hf i)
        _ = 2 * M := (two_mul M).symm
    have step (i : ℕ) (hi : i < cap)
        (hprev : |if i = 0 then 0 else g i - g (i - 1)| ≤ C) :
        |g (i + 1) - g i| ≤ C := by
      apply (mul_le_mul_iff_right₀ hrpos).mp
      calc
        r * |g (i + 1) - g i| = |r * (g (i + 1) - g i)| := by
          rw [abs_mul, abs_of_pos hrpos]
        _ = |α * g i - f i + (if i = 0 then 0 else g i - g (i - 1))| := by
          rw [hrec i hi]
        _ ≤ |α * g i - f i| + |if i = 0 then 0 else g i - g (i - 1)| :=
          abs_add_le _ _
        _ ≤ 2 * M + C := add_le_add (forcing i) hprev
        _ = r * C := by rw [← hCeq]; ring
    have adjacent : ∀ i < cap, |g (i + 1) - g i| ≤ C := by
      intro i
      induction i with
      | zero =>
          intro hi
          exact step 0 hi (by simpa using hC)
      | succ i ih =>
          intro hi
          exact step (i + 1) hi (by simpa using ih (by omega))
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
        intro hik
        change |g (i + k + 1) - g i| ≤ ((k + 1 : ℕ) : ℝ) * C
        calc
          |g (i + k + 1) - g i| =
              |(g (i + k + 1) - g (i + k)) + (g (i + k) - g i)| := by
            congr 1
            ring
          _ ≤ |g (i + k + 1) - g (i + k)| + |g (i + k) - g i| := abs_add_le _ _
          _ ≤ C + (k : ℝ) * C := add_le_add (adjacent (i + k) (by omega)) (ih (by omega))
          _ = ((k + 1 : ℕ) : ℝ) * C := by rw [Nat.cast_add, Nat.cast_one]; ring
  · intro r j path h
    have he := evolve_le_add_births (4 * r) 0 path
    omega
  · intro r j path hcap hbirths hdeaths
    have he := add_births_le_evolve_add_deaths (4 * r) j path hcap
    omega
  · intro low high hgap δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (max (8 : ℝ) (1 / δ))
    have hm8 : 8 ≤ m := by
      exact_mod_cast (le_max_left (8 : ℝ) (1 / δ)).trans hm.le
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hrecip : 1 / δ < (m : ℝ) := (le_max_right (8 : ℝ) (1 / δ)).trans_lt hm
    refine ⟨m, hm8, (div_lt_iff₀ hmpos).mpr ?_, (hgap m hm8).trans (le_abs_self _)⟩
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hrecip
