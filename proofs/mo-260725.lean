import OMAStatements.S_mo_260725
import Mathlib

open OMA.S_mo_260725

theorem OMA.solution : type_of% @OMA.S_mo_260725.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Duistermaat-Heckman exactness on S^2
    intro t ht
    have hinner : ∀ θ : ℝ,
        (∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.exp (-t * Real.cos θ) * Real.sin θ) =
        2 * Real.pi * (Real.exp (-t * Real.cos θ) * Real.sin θ) := fun θ => by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    congr 1
    let F : ℝ → ℝ := fun θ => Real.exp (-t * Real.cos θ) / t
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt F (Real.exp (-t * Real.cos θ) * Real.sin θ) θ := fun θ _ => by
      have hin : HasDerivAt (fun s : ℝ => -t * Real.cos s) (t * Real.sin θ) θ := by
        have h := (Real.hasDerivAt_cos θ).const_mul (-t)
        have hv : -t * -Real.sin θ = t * Real.sin θ := by ring
        rwa [hv] at h
      have h := hin.exp.div_const t
      have hv : Real.exp (-t * Real.cos θ) * (t * Real.sin θ) / t =
          Real.exp (-t * Real.cos θ) * Real.sin θ := by field_simp [ht]
      rwa [hv] at h
    have hc : ContinuousOn (fun θ : ℝ => Real.exp (-t * Real.cos θ) * Real.sin θ)
        (Set.uIcc (0 : ℝ) Real.pi) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable]
    dsimp only [F]
    rw [Real.cos_pi, Real.cos_zero]
    field_simp [ht]; ring
  · -- (2) Limit t -> 0 recovers Area(S^2) = 4 pi
    constructor
    · have hd_sinh : HasDerivAt (fun t : ℝ => Real.exp t - Real.exp (-t)) 2 0 := by
        have h1 : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).fun_neg.exp
        have h := h1.fun_sub h2
        have hv : (1 : ℝ) - (-1) = 2 := by norm_num
        rwa [hv] at h
      have hslope : Filter.Tendsto (fun t : ℝ => (Real.exp t - Real.exp (-t)) / t)
          (nhdsWithin 0 ({(0 : ℝ)}ᶜ)) (nhds 2) := by
        have h := hd_sinh.tendsto_slope_zero
        exact h.congr fun t => by simp [smul_eq_mul, div_eq_inv_mul]
      have hm := hslope.const_mul (2 * Real.pi)
      rw [show 2 * Real.pi * 2 = 4 * Real.pi by ring] at hm
      exact hm.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        field_simp [ht0]; ring)
    · have hinner : ∀ θ : ℝ, (∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ) =
          2 * Real.pi * Real.sin θ := fun θ => by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      simp_rw [hinner, intervalIntegral.integral_const_mul]
      rw [integral_sin, Real.cos_zero, Real.cos_pi]; ring
  · -- (3) CP^1 localization identities
    intro lam0 lam1 h01
    have h1 : lam1 - lam0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
    have h2 : lam0 - lam1 ≠ 0 := sub_ne_zero.mpr h01
    exact ⟨by field_simp [h1, h2]; ring, by field_simp [h1, h2]; ring⟩
  · -- (4) CP^2 localization identities
    intro lam0 lam1 lam2 h01 h12 h02
    dsimp only
    have h10 : lam1 - lam0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
    have h01' : lam0 - lam1 ≠ 0 := sub_ne_zero.mpr h01
    have h21 : lam2 - lam1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
    have h12' : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr h12
    have h20 : lam2 - lam0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h02)
    have h02' : lam0 - lam2 ≠ 0 := sub_ne_zero.mpr h02
    exact ⟨by field_simp [h01', h02', h10, h12', h20, h21]; ring,
      by field_simp [h01', h02', h10, h12', h20, h21]; ring,
      by field_simp [h01', h02', h10, h12', h20, h21]; ring⟩
