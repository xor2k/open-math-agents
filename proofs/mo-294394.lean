import OMAStatements.S_mo_294394
open MeasureTheory
open scoped FourierTransform

namespace OMA.S_mo_294394

lemma moment_scale (k : ℕ) (h : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, |x| ^ k * ‖h (a * x)‖ ^ 2 = (a ^ (k+1))⁻¹ * ∫ y : ℝ, |y| ^ k * ‖h y‖ ^ 2 := by
  have e : ∀ x : ℝ, |x| ^ k * ‖h (a * x)‖ ^ 2 = (a ^ k)⁻¹ * (|a * x| ^ k * ‖h (a * x)‖ ^ 2) := by
    intro x
    rw [abs_mul, abs_of_pos ha, mul_pow]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => |y| ^ k * ‖h y‖ ^ 2) a]
  rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul, pow_succ]
  field_simp

lemma fourier_scale (h : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    𝓕 (fun x => h (c * x)) ξ = ((c⁻¹ : ℝ) : ℂ) * 𝓕 h (c⁻¹ * ξ) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  set G : ℝ → ℂ := fun y => Real.fourierChar (-(y * (c⁻¹ * ξ))) • h y with hG
  calc ∫ v : ℝ, Real.fourierChar (-(v * ξ)) • h (c * v) = ∫ v : ℝ, G (c * v) := by
        congr 1; funext v; simp only [G]; congr 3; field_simp
    _ = _ := by
        rw [Measure.integral_comp_mul_left G c, abs_of_pos (inv_pos.mpr hc), Complex.real_smul]

lemma exists_scale (f : SchwartzMap ℝ ℂ) {c : ℝ} (hc : 0 < c) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x, g x = f (c * x) := by
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.smulOfNeZero ℝ ℝ c hc.ne').toContinuousLinearEquiv f, ?_⟩
  intro x
  simp

lemma exists_ne_zero' : ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 := by
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h₂' : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  refine ⟨h₂'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff), ?_⟩
  intro h
  have := congrArg (fun F : SchwartzMap ℝ ℂ => F 0) h
  have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  simp [h1] at this

end OMA.S_mo_294394

open OMA.S_mo_294394 in
theorem OMA.solution : type_of% @OMA.S_mo_294394.main := by
  have hmom_nn : ∀ k f, 0 ≤ moment k f := fun k f => integral_nonneg (fun x => by positivity)
  have hpos_nn : ∀ f, 0 ≤ position f := fun f => div_nonneg (hmom_nn _ _) (hmom_nn _ _)
  have hmomen_nn : ∀ f, 0 ≤ momentum f := fun f => mul_nonneg (by positivity) (hpos_nn _)
  set S := {e | ∃ f : SchwartzMap ℝ ℂ, f ≠ 0 ∧ position f + momentum f = e} with hS
  have hg_def : groundEnergy = sInf S := rfl
  have hSnn : ∀ e ∈ S, 0 ≤ e := by
    rintro e ⟨f, -, rfl⟩; exact add_nonneg (hpos_nn f) (hmomen_nn f)
  have hbdd : BddBelow S := ⟨0, hSnn⟩
  have hg0 : 0 ≤ groundEnergy := Real.sInf_nonneg hSnn
  have hscale : ∀ f : SchwartzMap ℝ ℂ, f ≠ 0 → ∀ c : ℝ, 0 < c →
      groundEnergy ≤ c⁻¹ * position f + c * momentum f := by
    intro f hf c hc
    obtain ⟨g, hg⟩ := exists_scale f hc
    have hgne : g ≠ 0 := by
      intro h; apply hf; ext x
      have := hg (c⁻¹ * x); rw [h] at this
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
      simp [← this]
    have hgfun : (g : ℝ → ℂ) = fun x => f (c * x) := funext hg
    have hm : ∀ k, moment k g = (c ^ (k+1))⁻¹ * moment k f := by
      intro k; unfold moment; rw [hgfun]; exact moment_scale k f hc
    have hmF : ∀ k, moment k (𝓕 g) = (c^2)⁻¹ * (((c⁻¹) ^ (k+1))⁻¹ * moment k (𝓕 f)) := by
      intro k
      have e : ∀ x : ℝ, |x|^k * ‖(𝓕 g) x‖^2
          = (c^2)⁻¹ * (|x|^k * ‖(𝓕 (f : ℝ → ℂ)) (c⁻¹ * x)‖^2) := by
        intro x
        rw [SchwartzMap.fourier_coe, hgfun, fourier_scale _ hc, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_pos.mpr hc).le]
        ring
      unfold moment
      simp_rw [e]
      rw [integral_const_mul, moment_scale k _ (inv_pos.mpr hc), SchwartzMap.fourier_coe]
    have hp : position g = c⁻¹ * position f := by
      unfold position
      rw [hm, hm, mul_div_mul_comm]
      congr 1; field_simp; ring
    have hpF : momentum g = c * momentum f := by
      unfold momentum position
      rw [hmF, hmF, mul_div_mul_left _ _ (by positivity), mul_div_mul_comm]
      have hc2 : (c⁻¹ ^ (1 + 1))⁻¹ / (c⁻¹ ^ (0 + 1))⁻¹ = c := by
        rw [div_eq_iff (by positivity)]
        simp only [inv_pow, inv_inv]
        ring
      rw [hc2]
      ring
    have := csInf_le hbdd (show position g + momentum g ∈ S from ⟨g, hgne, rfl⟩)
    rw [hp, hpF] at this
    exact this
  have hlow : ∀ f : SchwartzMap ℝ ℂ, f ≠ 0 → groundEnergy^2 ≤ 4 * (position f * momentum f) := by
    intro f hf
    have H := hscale f hf
    have hQ := hpos_nn f
    have hP := hmomen_nn f
    set Q := position f
    set P := momentum f
    set g0 := groundEnergy
    rcases hg0.eq_or_lt with h0 | h0
    · have h00 : g0 = 0 := h0.symm
      rw [h00]; nlinarith [mul_nonneg hQ hP]
    rcases hP.eq_or_lt with hP0 | hPpos
    · exfalso
      have h1 := H (2*(Q+1)/g0) (by positivity)
      rw [← hP0, inv_div, mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
      nlinarith
    · have h1 := H (g0/(2*P)) (by positivity)
      rw [inv_div] at h1
      have e1 : g0 / (2*P) * P = g0/2 := by field_simp
      rw [e1] at h1
      have h2 : g0/2 ≤ 2*P/g0*Q := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ h0] at h2
      nlinarith
  constructor
  · rintro u ⟨f, hf, rfl⟩
    have := hlow f hf
    unfold uncertainty
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  · intro b hb
    by_cases hb0 : b ≤ 0
    · exact hb0.trans (by positivity)
    push_neg at hb0
    obtain ⟨f0, hf0⟩ := exists_ne_zero'
    have hne : S.Nonempty := ⟨_, f0, hf0, rfl⟩
    have hs : Real.sqrt (4*b/Real.pi) ≤ groundEnergy := by
      apply le_csInf hne
      rintro e ⟨f, hf, rfl⟩
      rw [Real.sqrt_le_iff]
      refine ⟨add_nonneg (hpos_nn f) (hmomen_nn f), ?_⟩
      have h1 : b ≤ uncertainty f := hb ⟨f, hf, rfl⟩
      unfold uncertainty at h1
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (position f - momentum f))]
    have h2 : 4*b/Real.pi ≤ groundEnergy^2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ Real.pi_pos] at h2
    linarith
