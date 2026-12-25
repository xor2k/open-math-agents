import OMAStatements.S_mo_392781
import Mathlib

open OMA.S_mo_392781

theorem OMA.solution : type_of% @OMA.S_mo_392781.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hazzidakis area formula via double FTC
    intro s1 s2 t1 t2 ω _ _ hmix hcsin hds hcds
    have hinner : ∀ s ∈ Set.uIcc s1 s2,
        (∫ t in t1..t2, Real.sin (ω s t)) =
          deriv (fun σ => ω σ t2) s - deriv (fun σ => ω σ t1) s := fun s hs =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt (hmix s hs) (hcsin s hs).intervalIntegrable
    rw [intervalIntegral.integral_congr hinner]
    have houter : ∀ s ∈ Set.uIcc s1 s2,
        HasDerivAt (fun σ => ω σ t2 - ω σ t1)
          (deriv (fun σ => ω σ t2) s - deriv (fun σ => ω σ t1) s) s := fun s hs =>
      (hds s hs).1.fun_sub (hds s hs).2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt houter hcds.intervalIntegrable]
    ring
  · -- (2) Hazzidakis sharp upper bound < 2 pi
    intro w11 w12 w21 w22 h11l h11u h12l h12u h21l h21u h22l h22u
    linarith
  · -- (3) Exact sine-Gordon kink soliton ω(s, t) = 4 arctan(exp(a s + t / a))
    intro a s t ha
    have hdt : ∀ σ : ℝ, deriv (fun τ : ℝ => sgKink a σ τ) t =
        4 / a * (Real.exp (a * σ + t / a) / (1 + (Real.exp (a * σ + t / a)) ^ 2)) := fun σ => by
      unfold sgKink
      have hin : HasDerivAt (fun τ : ℝ => a * σ + τ / a) (1 / a) t := by
        have h := ((hasDerivAt_id' t).div_const a).const_add (a * σ)
        simpa using h
      have he := hin.exp
      have hat := he.arctan.const_mul (4 : ℝ)
      have hv : 4 * (1 / (1 + (Real.exp (a * σ + t / a)) ^ 2) * (Real.exp (a * σ + t / a) * (1 / a))) =
          4 / a * (Real.exp (a * σ + t / a) / (1 + (Real.exp (a * σ + t / a)) ^ 2)) := by
        field_simp [ha]
      exact (hv ▸ hat).deriv
    have hfn : (fun σ => deriv (fun τ => sgKink a σ τ) t) =
        fun σ => 4 / a * (Real.exp (a * σ + t / a) / (1 + (Real.exp (a * σ + t / a)) ^ 2)) :=
      funext hdt
    rw [hfn]
    set e : ℝ := Real.exp (a * s + t / a)
    have hden : 0 < 1 + e ^ 2 := by positivity
    have hd_num : HasDerivAt (fun σ : ℝ => Real.exp (a * σ + t / a)) (a * e) s := by
      have hin : HasDerivAt (fun σ : ℝ => a * σ + t / a) a s := by
        simpa using ((hasDerivAt_id' s).const_mul a).add_const (t / a)
      have h := hin.exp
      have hv : Real.exp (a * s + t / a) * a = a * e := mul_comm _ _
      rwa [hv] at h
    have hd_den : HasDerivAt (fun σ : ℝ => 1 + (Real.exp (a * σ + t / a)) ^ 2) (2 * a * e ^ 2) s := by
      have h := (hd_num.fun_pow 2).const_add 1
      have hv : (2 : ℕ) * e ^ (2 - 1) * (a * e) = 2 * a * e ^ 2 := by norm_num; ring
      rwa [hv] at h
    have hq := (hd_num.fun_div hd_den hden.ne').const_mul (4 / a)
    have hsin : Real.sin (sgKink a s t) = 4 * e * (1 - e ^ 2) / (1 + e ^ 2) ^ 2 := by
      unfold sgKink
      set θ : ℝ := Real.arctan e
      have htan : Real.tan θ = e := Real.tan_arctan e
      have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_arctan_pos e).ne'
      have hsec2 : (Real.cos θ) ^ 2 = 1 / (1 + e ^ 2) := by
        have h1 : 1 + e ^ 2 = 1 / (Real.cos θ) ^ 2 := by
          rw [← htan, Real.tan_eq_sin_div_cos, div_pow]
          field_simp [hcos_ne]
          linarith [Real.sin_sq_add_cos_sq θ]
        rw [h1, one_div_one_div]
      have hsin_eq : Real.sin θ = e * Real.cos θ := by
        rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
      have h2s : Real.sin (2 * θ) = 2 * e / (1 + e ^ 2) := by
        rw [Real.sin_two_mul, hsin_eq]
        calc 2 * (e * Real.cos θ) * Real.cos θ = 2 * e * (Real.cos θ) ^ 2 := by ring
          _ = 2 * e * (1 / (1 + e ^ 2)) := by rw [hsec2]
          _ = 2 * e / (1 + e ^ 2) := by ring
      have h2c : Real.cos (2 * θ) = (1 - e ^ 2) / (1 + e ^ 2) := by
        rw [Real.cos_two_mul, hsec2]
        field_simp [hden.ne']; ring
      rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, h2s, h2c]
      field_simp [hden.ne']; ring
    have hv : 4 / a * ((a * e * (1 + e ^ 2) - e * (2 * a * e ^ 2)) / (1 + e ^ 2) ^ 2) =
        Real.sin (sgKink a s t) := by
      rw [hsin]; field_simp [ha, hden.ne']; ring
    have hode : HasDerivAt (fun σ => 4 / a * (Real.exp (a * σ + t / a) / (1 + (Real.exp (a * σ + t / a)) ^ 2)))
        (Real.sin (sgKink a s t)) s := hv ▸ hq
    have hpos_e : 0 < e := Real.exp_pos _
    have hlo : 0 < sgKink a s t := by
      unfold sgKink
      have : 0 < Real.arctan e := Real.arctan_pos.mpr hpos_e
      linarith
    have hhi : sgKink a s t < 2 * Real.pi := by
      unfold sgKink
      have : Real.arctan e < Real.pi / 2 := Real.arctan_lt_pi_div_two e
      linarith
    exact ⟨hode, hlo, hhi⟩
  · -- (4) Chebyshev-net metric determinant = sin^2 ω > 0
    intro ω h0 hpi
    have hd : (Matrix.of ![![1, Real.cos ω], ![Real.cos ω, 1]]).det = (Real.sin ω) ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have := Real.sin_sq_add_cos_sq ω
      linarith
    exact ⟨hd, sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi h0 hpi)⟩
