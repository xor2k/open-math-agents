import OMAStatements.S_mo_438284
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_438284 in
theorem OMA.solution : type_of% @OMA.S_mo_438284.main := by
  intro t ht0 ht1 hd
  set s0 := 1 - t with hs0def
  have hs0 : 0 < s0 := by linarith
  have hle : ∀ s, ballMean t s ≤ 1 := by
    intro s
    unfold ballMean
    have h1 : volume.real {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} ≤
        volume.real (Icc (-1 : ℝ) 1) := by
      apply measureReal_mono
      · intro u hu; exact ⟨hu.1, hu.2.1⟩
      · exact measure_Icc_lt_top.ne
    rw [Real.volume_real_Icc_of_le (by norm_num)] at h1
    linarith
  have h0 : ballMean t s0 = 1 := by
    unfold ballMean
    have : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s0^2 + 2*s0*t*u + t^2 ≤ 1} = Icc (-1 : ℝ) 1 := by
      ext u
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, ?_⟩
        have : s0 * t * u ≤ s0 * t := by
          have := mul_pos hs0 ht0
          nlinarith
        nlinarith
    rw [this, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hmax : IsLocalMax (ballMean t) s0 :=
    Filter.Eventually.of_forall (fun s => by rw [h0]; exact hle s)
  have hD : deriv (ballMean t) s0 = 0 := hmax.deriv_eq_zero
  have hf : HasDerivAt (ballMean t) 0 s0 := hD ▸ hd.hasDerivAt
  let k : ℝ → ℝ := fun s => (s + t + 1) / (4 * s * t)
  let g : ℝ → ℝ := fun s => 1 - (s - s0) * k s
  have hk : DifferentiableAt ℝ k s0 := by
    apply DifferentiableAt.div (by fun_prop) (by fun_prop)
    positivity
  have hg : HasDerivAt g (-(k s0)) s0 := by
    have := (((hasDerivAt_id s0).sub_const s0).mul hk.hasDerivAt).const_sub 1
    simpa using this
  have heq : ∀ s ∈ Icc s0 1, ballMean t s = g s := by
    intro s hs
    have hs1 : s0 ≤ s := hs.1
    have hs2 : s ≤ 1 := hs.2
    have hsp : 0 < s := by linarith
    have hst : 0 < 2 * s * t := by positivity
    set c := (1 - s^2 - t^2) / (2 * s * t) with hc
    have hc1 : c ≤ 1 := by
      rw [hc, div_le_one hst]; nlinarith
    have hc2 : -1 ≤ c := by
      rw [hc, le_div_iff₀ hst]; nlinarith
    have hset : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} = Icc (-1 : ℝ) c := by
      ext u
      simp only [mem_ofPred_eq, mem_Icc]
      have key : s^2 + 2*s*t*u + t^2 ≤ 1 ↔ u ≤ c := by
        rw [hc, le_div_iff₀ hst]
        constructor <;> intro h <;> nlinarith
      rw [key]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, h3.trans hc1, h3⟩
    unfold ballMean
    rw [hset, Real.volume_real_Icc_of_le hc2]
    simp only [g, k, hc]
    field_simp
    ring
  have hfg : HasDerivWithinAt g 0 (Ici s0) s0 := by
    apply hf.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Icc_mem_nhdsGE (show s0 < 1 by linarith)] with s hs
      exact (heq s hs).symm
    · exact (heq s0 ⟨le_rfl, by linarith⟩).symm
  have := (uniqueDiffWithinAt_Ici s0).eq_deriv _ hfg hg.hasDerivWithinAt
  have hkpos : 0 < k s0 := by
    simp only [k]; positivity
  linarith
