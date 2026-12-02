import OMAStatements.S_mo_303349
import Mathlib

namespace OMA.S_mo_303349

noncomputable def ff (q : Cusp) : ℂ := q.val.2 / q.val.1

lemma ff_norm (q : Cusp) : ‖ff q‖ = Real.sqrt ‖q.val.1‖ := by
  obtain ⟨p, z, hz⟩ := q
  subst hz
  simp only [ff, param, norm_div, norm_pow]
  by_cases h0 : z = 0
  · subst h0; simp
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr h0
    rw [show ‖z‖ ^ 3 / ‖z‖ ^ 2 = ‖z‖ by field_simp]
    rw [show ‖z‖ ^ 2 = ‖z‖ ^ 2 from rfl, Real.sqrt_sq hn.le]

lemma ff_cont : Continuous ff := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨z, hz⟩ := p.2
  by_cases h0 : z = 0
  · have hp : p = origin := by
      apply Subtype.ext
      simp [origin, ← hz, param, h0]
    have h00 : ff p = 0 := by
      subst hp; simp [ff, origin]
    rw [ContinuousAt, h00, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun q => ‖ff q‖) = fun q : Cusp => Real.sqrt ‖q.val.1‖ := funext ff_norm
    rw [this]
    have hc : Continuous fun q : Cusp => Real.sqrt ‖q.val.1‖ :=
      Real.continuous_sqrt.comp (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
    have := hc.continuousAt (x := p)
    have e : Real.sqrt ‖p.val.1‖ = 0 := by
      rw [← ff_norm, h00]; simp
    rw [ContinuousAt, e] at this
    exact this
  · have hx : p.val.1 ≠ 0 := by
      rw [← hz]; simp [param, h0]
    exact ((continuous_snd.comp (continuous_subtype_val)).continuousAt.div
      (continuous_fst.comp (continuous_subtype_val)).continuousAt hx)

lemma ff_param (z : ℂ) : ff ⟨param z, z, rfl⟩ = z := by
  by_cases h : z = 0
  · subst h; simp [ff, param]
  · simp only [ff, param]
    field_simp

end OMA.S_mo_303349

theorem OMA.solution : type_of% @OMA.S_mo_303349.main := by
  refine ⟨OMA.S_mo_303349.ff, OMA.S_mo_303349.ff_cont, ?_, ?_⟩
  · intro p hp
    have hx : p.val.1 ≠ 0 := by
      intro h
      apply hp
      obtain ⟨z, hz⟩ := p.2
      have : z = 0 := by
        rw [← hz] at h
        simpa [OMA.S_mo_303349.param] using h
      apply Subtype.ext
      simp [OMA.S_mo_303349.origin, ← hz, OMA.S_mo_303349.param, this]
    refine ⟨{x | x.1 ≠ 0}, fun x => x.2 / x.1, ?_, hx, ?_, fun q _ => rfl⟩
    · exact isOpen_ne_fun continuous_fst continuous_const
    · intro x hx'
      have hd : DifferentiableAt ℂ (fun x : ℂ × ℂ => x.2 / x.1) x := by
        simp only [div_eq_mul_inv]
        exact (differentiableAt_snd).mul ((differentiableAt_inv hx').comp x differentiableAt_fst)
      exact hd.differentiableWithinAt
  · rintro ⟨U, F, hU, h0, hF, hFq⟩
    have hdiff : DifferentiableAt ℂ F (0, 0) :=
      (hF _ h0).differentiableAt (hU.mem_nhds h0)
    have hγ : HasDerivAt OMA.S_mo_303349.param ((0:ℂ), (0:ℂ)) 0 := by
      have h2 : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0:ℂ))
      have h3 : HasDerivAt (fun z : ℂ => z ^ 3) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0:ℂ))
      exact h2.prodMk h3
    have hγ0 : OMA.S_mo_303349.param 0 = (0, 0) := by simp [OMA.S_mo_303349.param]
    have hd : HasDerivAt (fun z => F (OMA.S_mo_303349.param z)) 0 0 := by
      have h1 : HasFDerivAt F (fderiv ℂ F (0,0)) (OMA.S_mo_303349.param 0) := by
        rw [hγ0]; exact hdiff.hasFDerivAt
      have := h1.comp_hasDerivAt (0:ℂ) hγ
      have e : fderiv ℂ F (0,0) (0,0) = 0 := map_zero _
      rw [e] at this
      exact this
    have hev : (fun z => F (OMA.S_mo_303349.param z)) =ᶠ[nhds 0] fun z => z := by
      have hcont : ContinuousAt OMA.S_mo_303349.param 0 := hγ.continuousAt
      have : ∀ᶠ z in nhds (0:ℂ), OMA.S_mo_303349.param z ∈ U := by
        apply hcont.preimage_mem_nhds
        rw [hγ0]; exact hU.mem_nhds h0
      filter_upwards [this] with z hz
      have := hFq ⟨OMA.S_mo_303349.param z, z, rfl⟩ hz
      rw [OMA.S_mo_303349.ff_param] at this
      exact this
    have hid : HasDerivAt (fun z : ℂ => z) 1 0 := hasDerivAt_id 0
    have := (hd.congr_of_eventuallyEq hev.symm).unique hid
    exact zero_ne_one this
