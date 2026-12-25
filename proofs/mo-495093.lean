import OMAStatements.S_mo_495093
import Mathlib

open OMA.S_mo_495093

theorem OMA.solution : type_of% @OMA.S_mo_495093.main := by
  intro X M G
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Degree-1 simplicial identities
    intro g
    exact ⟨rfl, G.id_comp g, rfl, rfl, G.comp_id g, rfl⟩
  · -- (2) Degree-2 simplicial identities
    intro ⟨⟨f, g, h⟩, hfg, hgh⟩
    exact ⟨rfl, rfl, rfl, (G.comp_assoc f g h hfg hgh).symm, rfl, rfl⟩
  · -- (3) Groupoid inverse 2-simplices
    intro g
    exact ⟨G.comp_inv g, G.inv_comp g⟩
