import OMAStatements.S_mo_486996

open OMA.S_mo_486996
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_486996.main := by
  intro G E _ _ _ act η X Ω hbump
  constructor
  · rintro ⟨f, _, hfI, hfX, _, hfAct⟩ g
    have hX : f X = 1 := mem_of_mem_nhds (s := {Y | f Y = 1}) hfX
    obtain ⟨r, hr, hrf⟩ := hfI (act g X)
    have hc : (r : ℂ) = (η g : ℂ) := by
      rw [hrf, hfAct, hX, mul_one]
    have hn : ‖(r : ℂ)‖ = 1 := by
      rw [hc]
      exact Circle.norm_coe _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1] at hn
    apply Subtype.ext
    simpa [hn] using hc.symm
  · intro hη
    obtain ⟨b, hb, hbI, hbX, hbSupp, hbAct⟩ := hbump
    refine ⟨fun Y => (b Y : ℂ), Complex.ofRealCLM.contDiff.comp hb, ?_, ?_, ?_, ?_⟩
    · intro Y
      exact ⟨b Y, hbI Y, rfl⟩
    · filter_upwards [hbX] with Y hY
      simp [hY]
    · have hsupport : Function.support (fun Y => (b Y : ℂ)) = Function.support b := by
        ext Y
        simp [Function.support]
      simpa only [tsupport, hsupport] using hbSupp
    · intro g Y
      simp [hbAct, hη]
