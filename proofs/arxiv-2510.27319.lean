import OMAStatements.S_arxiv_2510_27319

open OMA.S_arxiv_2510_27319

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27319.main := by
  intro play arm t scope β ζ ψ ρ ν qρ qν hβ hζ hψ hψT hρν hν hq hgap hcompare
  let T : ℝ := ρ * t
  let d : ℝ := qρ - qν
  let S := scopedPulls play arm t scope
  change ψ ≤ T at hψT
  change qν + ζ * Real.sqrt (ν * ψ / T) ≤ qρ at hgap
  change (S.card : ℝ) ≤ 4 * ζ ^ 2 * β / d ^ 2 + 1 ∧
    (S.card : ℝ) ≤ 4 * β * T / (ψ * ν) + 1 ∧
    (S.card : ℝ) ≤ 8 * β * T / (ψ * ν)
  have hψpos : 0 < ψ := by linarith
  have hT : 0 < T := hψpos.trans_le hψT
  have hρ : 0 < ρ := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg t))) hT
  have hνpos : 0 < ν := hρ.trans hρν
  have hden : 0 < ψ * ν := mul_pos hψpos hνpos
  have hβpos : 0 < β := by linarith
  have hd : 0 < d := sub_pos.mpr hq
  have hd2 : 0 < d ^ 2 := by positivity
  have hfirst : (S.card : ℝ) ≤ 4 * ζ ^ 2 * β / d ^ 2 + 1 := by
    by_cases hS : S.Nonempty
    · let s := S.max' hS
      have hs : s ∈ S := Finset.max'_mem S hS
      have hsubset : S.erase s ⊆ (Finset.range s).filter (fun j => play j = arm) := by
        intro j hj
        have hje := Finset.mem_erase.mp hj
        have hjle : j ≤ s := Finset.le_max' S j hje.2
        have hja : play j = arm :=
          (Finset.mem_filter.mp (show j ∈ scopedPulls play arm t scope from hje.2)).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hjle hje.1), hja⟩
      let p := priorPulls play arm s
      have hn : S.card ≤ p + 1 := by
        have hc : (S.erase s).card ≤ p := Finset.card_le_card hsubset
        have he := Finset.card_erase_add_one hs
        omega
      have hpbound : (p : ℝ) ≤ 4 * ζ ^ 2 * β / d ^ 2 := by
        by_cases hp : 0 < p
        · have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
          have hc := hcompare s hs hp
          have hdiff : d ≤ 2 * Real.sqrt (ζ ^ 2 * β / (p : ℝ)) := sub_le_iff_le_add.mpr (by
            simpa only [add_comm] using hc)
          have hsq : d ^ 2 ≤ 4 * ζ ^ 2 * β / (p : ℝ) := by
            calc
              d ^ 2 ≤ (2 * Real.sqrt (ζ ^ 2 * β / (p : ℝ))) ^ 2 :=
                (sq_le_sq₀ hd.le (by positivity)).mpr hdiff
              _ = 4 * ζ ^ 2 * β / (p : ℝ) := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]
                ring
          exact (le_div_iff₀ hd2).mpr (by
            simpa only [mul_comm (p : ℝ) (d ^ 2)] using (le_div_iff₀ hpR).mp hsq)
        · have hpzero : p = 0 := by omega
          rw [hpzero, Nat.cast_zero]
          positivity
      have hnR : (S.card : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hn
      exact hnR.trans (add_le_add hpbound le_rfl)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
      positivity
  have hratio : 4 * ζ ^ 2 * β / d ^ 2 ≤ 4 * β * T / (ψ * ν) := by
    have hdiff : ζ * Real.sqrt (ν * ψ / T) ≤ d := by
      dsimp [d]
      linarith only [hgap]
    have hsq : ζ ^ 2 * (ν * ψ / T) ≤ d ^ 2 := by
      calc
        ζ ^ 2 * (ν * ψ / T) = (ζ * Real.sqrt (ν * ψ / T)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ d ^ 2 := (sq_le_sq₀ (by positivity) hd.le).mpr hdiff
    have hmul : ζ ^ 2 * (ν * ψ) ≤ d ^ 2 * T := by
      apply (div_le_iff₀ hT).mp
      rwa [mul_div_assoc]
    apply (div_le_div_iff₀ hd2 hden).mpr
    convert mul_le_mul_of_nonneg_left hmul (show 0 ≤ 4 * β by positivity) using 1 <;> ring
  have hone : 1 ≤ 4 * β * T / (ψ * ν) := by
    apply (le_div_iff₀ hden).mpr
    calc
      1 * (ψ * ν) ≤ ψ := by
        simpa using mul_le_mul_of_nonneg_left hν hψpos.le
      _ ≤ T := hψT
      _ ≤ 4 * β * T := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ 4 * β by linarith) hT.le
  have hsecond := hfirst.trans (add_le_add hratio le_rfl)
  refine ⟨hfirst, hsecond, hsecond.trans ?_⟩
  calc
    4 * β * T / (ψ * ν) + 1 ≤ 4 * β * T / (ψ * ν) + 4 * β * T / (ψ * ν) :=
      add_le_add le_rfl hone
    _ = 8 * β * T / (ψ * ν) := by ring
