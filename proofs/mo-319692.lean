import OMAStatements.S_mo_319692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319692.main := by
  intro X h ε hfin
  constructor
  · intro hne
    have hn : hfin.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hfin.mem_toFinset.mpr hx⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hfin.toFinset.exists_min_image h hn
    refine ⟨x₀, fun x => ?_⟩
    by_cases hx : h x < ε
    · exact hmin x (hfin.mem_toFinset.mpr hx)
    · exact le_trans (le_of_lt (hfin.mem_toFinset.mp hx₀ : h x₀ < ε)) (le_of_not_gt hx)
  · intro hne
    refine le_csInf hne ?_
    intro r hr
    by_contra! hlt
    exact hr (hfin.subset fun x hx => lt_of_le_of_lt hx hlt)
