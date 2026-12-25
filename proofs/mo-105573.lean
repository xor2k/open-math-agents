import OMAStatements.S_mo_105573
import Mathlib

open OMA.S_mo_105573

theorem OMA.solution : type_of% @OMA.S_mo_105573.main := by
  have hsd : ∀ (lam t : ℝ), HasDerivAt (einsteinScale lam) (-2 * lam) t := fun lam t => by
    unfold einsteinScale
    have h := ((hasDerivAt_id' t).const_mul (2 * lam)).const_sub 1
    have hv : -(2 * lam * 1) = -2 * lam := by ring
    rwa [hv] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact Einstein Ricci flow ODEs: g' = -2λ, V' = -R V, R' = (2/3) R²
    intro lam V₀ t hs
    have hV : HasDerivAt (einsteinVol lam V₀) (-(einsteinScal lam t * einsteinVol lam V₀ t)) t := by
      unfold einsteinVol einsteinScal
      have hp := ((hsd lam t).rpow_const (p := (3 : ℝ) / 2) (Or.inl hs.ne')).mul_const V₀
      have hpow : (einsteinScale lam t) ^ ((3 : ℝ) / 2) =
          einsteinScale lam t * (einsteinScale lam t) ^ ((3 : ℝ) / 2 - 1) := by
        conv_lhs => rw [show (3 : ℝ) / 2 = 1 + ((3 : ℝ) / 2 - 1) by ring]
        rw [Real.rpow_add hs, Real.rpow_one]
      have hv : (-2 * lam) * ((3 : ℝ) / 2) * (einsteinScale lam t) ^ ((3 : ℝ) / 2 - 1) * V₀ =
          -(3 * lam / einsteinScale lam t * ((einsteinScale lam t) ^ ((3 : ℝ) / 2) * V₀)) := by
        rw [hpow]; field_simp [hs.ne']
      rwa [hv] at hp
    have hR : HasDerivAt (einsteinScal lam) ((2 / 3 : ℝ) * (einsteinScal lam t) ^ 2) t := by
      unfold einsteinScal
      have h := (hasDerivAt_const t (3 * lam)).fun_div (hsd lam t) hs.ne'
      have hv : (0 * einsteinScale lam t - 3 * lam * (-2 * lam)) / (einsteinScale lam t) ^ 2 =
          (2 / 3 : ℝ) * (3 * lam / einsteinScale lam t) ^ 2 := by
        field_simp [hs.ne']; ring
      rwa [hv] at h
    exact ⟨hsd lam t, hV, hR⟩
  · -- (2) S³ (λ > 0): finite-time extinction at T = 1 / (2 λ)
    intro lam V₀ hlam hV₀
    set T : ℝ := 1 / (2 * lam)
    have hpos : ∀ t : ℝ, 0 ≤ t → t < T → 0 < einsteinScale lam t := fun t _ ht => by
      unfold einsteinScale; dsimp only [T] at ht
      have := (lt_div_iff₀ (by positivity : 0 < 2 * lam)).mp ht
      linarith
    have hs_tend0 : Filter.Tendsto (einsteinScale lam) (nhdsWithin T (Set.Iio T))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (einsteinScale lam) := by unfold einsteinScale; fun_prop
        have hT0 : einsteinScale lam T = 0 := by
          unfold einsteinScale; dsimp only [T]; field_simp [hlam.ne']; ring
        simpa [hT0] using (hc.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        change 0 < einsteinScale lam t
        unfold einsteinScale; dsimp only [T] at ht
        have := (lt_div_iff₀ (by positivity : 0 < 2 * lam)).mp ht
        linarith
    have hV0 : Filter.Tendsto (einsteinVol lam V₀) (nhdsWithin T (Set.Iio T)) (nhds 0) := by
      unfold einsteinVol
      have hrp : Filter.Tendsto (fun x : ℝ => x ^ ((3 : ℝ) / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc := Real.continuousAt_rpow_const 0 ((3 : ℝ) / 2) (Or.inr (by norm_num))
        simpa [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hcomp := (hrp.comp hs_tend0).mul_const V₀
      simpa [Function.comp_def] using hcomp
    have hRtop : Filter.Tendsto (einsteinScal lam) (nhdsWithin T (Set.Iio T)) Filter.atTop := by
      unfold einsteinScal
      have hinv := tendsto_inv_nhdsGT_zero.comp hs_tend0
      have hm := Filter.Tendsto.const_mul_atTop (by linarith : 0 < 3 * lam) hinv
      exact hm.congr fun t => by simp [div_eq_mul_inv]
    exact ⟨hpos, hV0, hRtop⟩
  · -- (3) ℝ³ (λ = 0): stationary
    intro V₀ t; exact ⟨by simp [einsteinScale], by simp [einsteinVol, einsteinScale], by simp [einsteinScal]⟩
  · -- (4) ℍ³ (λ < 0): immortal expansion
    intro lam V₀ hlam hV₀
    have hge1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ einsteinScale lam t := fun t ht => by
      unfold einsteinScale; nlinarith
    have hs_top : Filter.Tendsto (einsteinScale lam) Filter.atTop Filter.atTop := by
      unfold einsteinScale
      have hm := Filter.Tendsto.const_mul_atTop (by linarith : 0 < -2 * lam) Filter.tendsto_id
      have hadd := hm.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      exact hadd.congr fun t => by simp only [id_eq]; ring
    have hVtop : Filter.Tendsto (einsteinVol lam V₀) Filter.atTop Filter.atTop := by
      unfold einsteinVol
      have hrp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)).comp hs_top
      have hm := Filter.Tendsto.atTop_mul_const hV₀ hrp
      exact hm.congr fun t => rfl
    have hR0 : Filter.Tendsto (einsteinScal lam) Filter.atTop (nhds 0) := by
      unfold einsteinScal
      have hinv := tendsto_inv_atTop_zero.comp hs_top
      simpa [Function.comp_def, div_eq_mul_inv] using hinv.const_mul (3 * lam)
    exact ⟨hge1, hVtop, hR0⟩
  · -- (5) S² × ℝ product neckpinch
    intro lam t
    refine ⟨(hsd lam t).prodMk (hasDerivAt_const t (1 : ℝ)), fun hlam => ?_⟩
    unfold einsteinScale; field_simp [hlam.ne']; ring
