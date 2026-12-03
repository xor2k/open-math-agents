import OMAStatements.S_mo_427978
import Mathlib

open OMA.S_mo_427978

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hex : ∀ i, ∃ x, x ∈ Set.Icc (0 : ℝ) 1 ∧ f x = c i := by
    intro i
    obtain ⟨x, hx, hfx⟩ :=
      intermediate_value_Icc h01 hf (Set.mem_Icc.mpr ⟨(hlo i).le, (hhi i).le⟩)
    exact ⟨x, hx, hfx⟩
  let a : Fin k → ℝ := fun i => Classical.choose (hex i)
  have ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1 ∧ f (a i) = c i :=
    fun i => Classical.choose_spec (hex i)
  refine ⟨a, ha, ?_⟩
  intro i j hij
  by_contra h
  have hle : a j ≤ a i := not_lt.mp h
  have hfle : f (a j) ≤ f (a i) := hm (ha j).1 (ha i).1 hle
  have hcij : c i < c j := hc hij
  have hai : f (a i) = c i := (ha i).2
  have haj : f (a j) = c j := (ha j).2
  linarith
