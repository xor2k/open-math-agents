import OMAStatements.S_mo_272240

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_272240.main := by
  intro Γ X _ _ _ _ M rep ν ν' hν hν' hnorm hequiv hinj hM hrep hnoninv hclosure hinv hclosed
  have hrep' : rep ν' = fun _ => 1 := by
    funext γ
    have h := hequiv γ⁻¹ ν' 1
    rw [hinv γ⁻¹, inv_inv, mul_one, hnorm ν' hν'] at h
    exact h.symm
  have hM' : ν' Mᶜ = 0 := by
    simpa only [hclosed.closure_eq] using hclosure
  have heq : ν = ν' := hinj ν ν' hν hν' hM hM' (hrep.trans hrep'.symm)
  obtain ⟨g, hg⟩ := hnoninv
  exact hg (heq ▸ hinv g)
