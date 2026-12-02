import OMAStatements.S_mo_479648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479648.main := by
  refine ⟨?_, ?_⟩
  · intro W _ V hV
    constructor
    · intro h w
      by_cases hw : V w
      · exact Or.inl hw
      · exact Or.inr fun v hv hv' => hw ((h w v hv).2 hv')
    · intro h u v huv
      refine ⟨hV u v huv, fun hv => ?_⟩
      rcases h u with h1 | h1
      · exact h1
      · exact absurd hv (h1 v huv)
  · refine ⟨Bool, inferInstance, fun b => b = true, ?_, false, ?_⟩
    · intro u v huv hu
      cases u <;> cases v <;> first | rfl | exact absurd huv (by decide) | simp at hu
    · intro h
      rcases h with h | h
      · simp at h
      · exact h true (by decide) rfl
