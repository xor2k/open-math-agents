import OMAStatements.S_oeis_a181776

open OMA.S_oeis_a181776
open Filter Set

lemma a181776_carmichael_le (n : ℕ) : carmichael n ≤ n := by
  by_cases hn : n = 0
  · subst n
    simp [carmichael]
  let : NeZero n := ⟨hn⟩
  rw [carmichael, if_neg hn]
  have hcard : Fintype.card (ZMod n)ˣ ≤ Fintype.card (ZMod n) :=
    Fintype.card_le_of_injective (fun u : (ZMod n)ˣ => (u : ZMod n)) Units.val_injective
  rw [ZMod.card] at hcard
  refine le_trans (Nat.le_of_dvd Fintype.card_pos ?_) hcard
  exact?

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181776.main) := by
  classical
  rintro ⟨s, ε, hden, hε, hs⟩
  have he : ∀ᶠ n in atTop, (-1 : ℝ) < ε n :=
    hε.eventually (Ioi_mem_nhds (by norm_num))
  have hl : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hl' : ∀ᶠ n : ℕ in atTop, 1 < Real.log (Real.log (n : ℝ)) :=
    hl.eventually (eventually_gt_atTop 1)
  have hn' : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hfinite : ∀ᶠ n : ℕ in atTop, n ∉ s := by
    filter_upwards [he, hl', hn'] with n hen hln hn hns
    have hexp : 0 < (1 + ε n) * (Real.log (Real.log (n : ℝ))) ^ 2 *
        Real.log (Real.log (Real.log (n : ℝ))) :=
      mul_pos (mul_pos (by linarith) (pow_pos (by linarith) _)) (Real.log_pos hln)
    have hlt : (n : ℝ) < (carmichael (carmichael n) : ℝ) := by
      rw [hs n hns]
      have h := Real.exp_lt_exp.mpr hexp
      rw [Real.exp_zero] at h
      simpa only [mul_one] using mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hn)
    have hle : (carmichael (carmichael n) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (a181776_carmichael_le (carmichael n)).trans (a181776_carmichael_le n)
    exact (not_lt_of_ge hle) hlt
  obtain ⟨K, hK⟩ := eventually_atTop.1 hfinite
  have hcount (N : ℕ) : countBelow s N ≤ K := by
    unfold countBelow
    calc
      _ ≤ (Finset.range K).card := Finset.card_le_card (by
        intro n hn
        have hns := (Finset.mem_filter.mp hn).2
        exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hK n h hns)))
      _ = K := Finset.card_range K
  have hd : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) < (countBelow s N : ℝ) / N :=
    hden.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨L, hL⟩ := eventually_atTop.1 hd
  let N := max L (2 * K + 1)
  have hN : 2 * K + 1 ≤ N := le_max_right _ _
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  have hc : (countBelow s N : ℝ) ≤ K := by exact_mod_cast hcount N
  have hlarge : (2 : ℝ) * K + 1 ≤ N := by exact_mod_cast hN
  have hsmall := (lt_div_iff₀ hNpos).mp (hL N (le_max_left _ _))
  linarith
