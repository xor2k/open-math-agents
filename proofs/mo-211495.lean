import OMAStatements.S_mo_211495

open Filter Set
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_211495.main := by
  classical
  intro f a b x₀ _ _ _ _ _ hx₀ _ G hG
  have hax : a < x₀ := hx₀.1
  have hxb : x₀ < b := hx₀.2
  let spike (n : ℕ) : ℝ := x₀ - (x₀ - a) / ((n : ℝ) + 2)
  have hdenom (n : ℕ) : (1 : ℝ) < (n : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_spike (n : ℕ) : a < spike n := by
    have h := div_lt_div_of_pos_left (sub_pos.mpr hax) zero_lt_one (hdenom n)
    simp only [div_one] at h
    dsimp [spike]
    linarith
  have hspike_x (n : ℕ) : spike n < x₀ :=
    sub_lt_self _ (div_pos (sub_pos.mpr hax) (zero_lt_one.trans (hdenom n)))
  have hspike : StrictMono spike := by
    intro m n hmn
    have hcast : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    exact sub_lt_sub_left (div_lt_div_of_pos_left (sub_pos.mpr hax)
      (zero_lt_one.trans (hdenom m)) (by linarith)) x₀
  let H (n : ℕ) (d : Fin (2 * n + 1) → ℂ) (x : ℝ) : ℝ :=
    if x = spike n then G n d a + n else G n d x
  have hagree (x : ℝ) : ∀ᶠ n in atTop, ∀ d, H n d x = G n d x := by
    by_cases hx : ∃ m, x = spike m
    · obtain ⟨m, hm⟩ := hx
      filter_upwards [eventually_ne_atTop m] with n hn d
      have hne : x ≠ spike n := fun heq => hn (hspike.injective (heq.symm.trans hm))
      simp only [H, if_neg hne]
    · exact Eventually.of_forall fun n d => if_neg (fun heq => hx ⟨n, heq⟩)
  refine ⟨H, hagree, fun x => (hG x).congr' ((hagree x).mono fun n hn =>
    (hn (OMA.S_mo_211495.data f n)).symm), ?_⟩
  refine tendsto_nhds_top_mono' ENNReal.tendsto_nat_nhds_top fun n => ?_
  let d := OMA.S_mo_211495.data f n
  have hdist : edist (H n d (spike n)) (H n d a) = (n : ℝ≥0∞) := by
    simp only [H, if_pos rfl, if_neg (ha_spike n).ne, edist_dist, Real.dist_eq,
      add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ENNReal.ofReal_natCast]
  rw [← hdist]
  exact eVariationOn.edist_le (H n d) ⟨(ha_spike n).le, ((hspike_x n).trans hxb).le⟩
    ⟨le_rfl, (hax.trans hxb).le⟩
