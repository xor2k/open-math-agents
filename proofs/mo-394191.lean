import OMAStatements.S_mo_394191
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394191.main := by
  intro G P X _ _ pr hfree hfib
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨g, p⟩ _
    exact (hfib p (g • p)).mpr ⟨g, rfl⟩
  · rintro ⟨g1, p1⟩ _ ⟨g2, p2⟩ _ hEq
    simp only [OMA.S_mo_394191.comparison, Prod.mk.injEq] at hEq
    obtain ⟨hp, hg⟩ := hEq
    subst hp
    have : (g2⁻¹ * g1) • p1 = p1 := by rw [mul_smul, hg, inv_smul_smul]
    have h1 := hfree _ _ this
    have : g1 = g2 := by
      calc g1 = g2 * (g2⁻¹ * g1) := by group
        _ = g2 * 1 := by rw [h1]
        _ = g2 := mul_one _
    exact Prod.ext this rfl
  · rintro ⟨p, q⟩ hpq
    obtain ⟨g, hg⟩ := (hfib p q).mp hpq
    exact ⟨(g, p), Set.mem_univ _, by simp [OMA.S_mo_394191.comparison, hg]⟩
  · intro g p; rfl
  · intro h g p; simp [OMA.S_mo_394191.comparison, mul_smul]
