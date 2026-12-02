import OMAStatements.S_mo_433945

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_433945

/-- The interval above the upper cut is fixed and has measure strictly between zero and one. -/
private theorem not_weakMixing_shuffle {a b : ℝ} (hab : a ≤ b) (hb₀ : 0 < b) (hb₁ : b < 1) :
    ¬ WeakMixing (shuffle a b) := by
  intro hmix
  let A := Ioc b 1
  have hA : MeasurableSet A := measurableSet_Ioc
  have hmass : (deck A).toReal = 1 - b := by
    have hsub : A ⊆ Icc 0 1 := fun _ hx => ⟨hb₀.le.trans hx.1.le, hx.2⟩
    rw [deck, Measure.restrict_apply hA, inter_eq_left.mpr hsub, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hb₁.le)]
  have hfixed : ∀ x ∈ A, shuffle a b x = x := by
    intro x hx
    have hbx : b < x := hx.1
    simp [shuffle, not_lt.mpr (hab.trans hbx.le), hbx.not_ge]
  have hcorr (k : ℕ) : A ∩ ((shuffle a b)^[k]) ⁻¹' A = A := by
    refine inter_eq_left.mpr fun x hx => ?_
    change (shuffle a b)^[k] x ∈ A
    rwa [Function.iterate_fixed (hfixed x hx)]
  let c := b * (1 - b)
  have hc : 0 < c := mul_pos hb₀ (sub_pos.mpr hb₁)
  have herror : |(1 - b) - (1 - b) * (1 - b)| = c := by
    have heq : (1 - b) - (1 - b) * (1 - b) = c := by
      dsimp [c]
      ring
    rw [heq, abs_of_pos hc]
  have hlim := hmix A A hA hA
  simp only [hcorr, hmass, herror, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlim
  have hlim' : Tendsto (fun _ : ℕ => c) atTop (𝓝 0) :=
    hlim.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      exact mul_div_cancel_left₀ c hn')
  -- adapted from `OMA.solution` in mo-386858.lean
  exact hc.ne' (tendsto_nhds_unique tendsto_const_nhds hlim')

end OMA.S_mo_433945

open OMA.S_mo_433945 in
theorem OMA.solution : type_of% @OMA.S_mo_433945.main := by
  have hinterior : ∀ᵐ x ∂deck, x ∈ Ioo (0 : ℝ) 1 := by
    rw [deck, ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hinterior] with y hy
  filter_upwards [hinterior] with z hz
  exact not_weakMixing_shuffle (le_trans (min_le_left y z) (le_max_left y z))
    (hy.1.trans_le (le_max_left y z)) (max_lt hy.2 hz.2)
