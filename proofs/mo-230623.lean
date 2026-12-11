import OMAStatements.S_mo_230623
import Mathlib

open OMA.S_mo_230623 Complex Topology

noncomputable def coefficient (z : ℂ) : ℝ := (1 + normSq z)⁻¹

theorem coefficient_smooth : ContDiff ℝ ⊤ coefficient := by
  unfold coefficient
  apply ContDiff.inv
  · change ContDiff ℝ ⊤ (fun z : ℂ => 1 + (reCLM z * reCLM z + imCLM z * imCLM z))
    fun_prop
  · intro x; linarith [normSq_nonneg x]

theorem no_map (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (h0 : (0:ℂ) ∈ U) (hf : DifferentiableOn ℂ f U)
    (h : ∀ z ∈ U, normSq (deriv f z) = coefficient z) : False := by
  have hfac (z : ℂ) : coefficient z ≤ 1 := by
    unfold coefficient
    exact inv_le_one_of_one_le₀ (by linarith [normSq_nonneg z])
  have hnorm (z : ℂ) (hz : z ∈ U) : ‖deriv f z‖ ≤ 1 := by
    have hh := h z hz
    rw [normSq_eq_norm_sq] at hh
    nlinarith [hfac z, norm_nonneg (deriv f z)]
  have hnorm0 : ‖deriv f 0‖ = 1 := by
    have hh := h 0 h0
    simp [coefficient, normSq_eq_norm_sq] at hh
    rcases hh with h | h <;> nlinarith [norm_nonneg (deriv f 0)]
  have hm : IsLocalMax (fun z => ‖deriv f z‖) 0 := by
    filter_upwards [hU.mem_nhds h0] with z hz
    simpa [hnorm0] using hnorm z hz
  have hd : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (deriv f) z := by
    filter_upwards [hU.mem_nhds h0] with z hz using (hf.deriv hU z hz).differentiableAt (hU.mem_nhds hz)
  have he := Complex.eventually_eq_of_isLocalMax_norm hd hm
  have he' : ∀ᶠ z in 𝓝 0, coefficient z = 1 := by
    filter_upwards [he, hU.mem_nhds h0] with z hz hzu
    simp [← h z hzu, hz, normSq_eq_norm_sq, hnorm0]
  obtain ⟨ε,hε,heps⟩ := Metric.eventually_nhds_iff.1 he'
  have ht := heps (y := ((ε/2:ℝ):ℂ)) (by
    simpa [Complex.dist_eq, Complex.norm_real, abs_of_pos hε] using half_lt_self hε)
  simp [coefficient, Complex.normSq_apply] at ht
  exact hε.ne' ht

theorem OMA.solution : type_of% @OMA.S_mo_230623.main := by
  let K : ConformalKahlerPlane := ⟨coefficient, coefficient_smooth, fun z => by
    unfold coefficient
    exact inv_pos.mpr (by linarith [normSq_nonneg z])⟩
  refine ⟨K, ?_⟩
  rintro ⟨U,f,hU,h0,hf,hpres⟩
  apply no_map f U hU h0 hf
  intro z hz
  have hh := hpres z hz 1 I
  simpa [omega, K, Complex.mul_im, Complex.mul_re, Complex.normSq_apply] using hh.symm
