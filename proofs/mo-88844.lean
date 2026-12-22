import OMAStatements.S_mo_88844
import Mathlib

open unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_88844.main := by
  intro S _ f₀ f₁
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hc, hc', h0, h1⟩
    refine ⟨{ toFun := fun p => (h p.2 p.1, p.2)
              invFun := fun p => ((h p.2).symm p.1, p.2)
              left_inv := fun p => by simp
              right_inv := fun p => by simp
              continuous_toFun := hc.prodMk continuous_snd
              continuous_invFun := hc'.prodMk continuous_snd }, ?_, ?_⟩
    · intro x
      change (h 0 x, (0 : I)) = _
      rw [h0]
    · intro x
      change (h 1 x, (1 : I)) = _
      rw [h1]
  · rintro ⟨F, h0, h1⟩
    refine ⟨{ toFun := fun p => (F (p.2, p.1)).1
              continuous_toFun := by fun_prop
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_ }⟩
    · change (F (x, 0)).1 = f₀ x
      rw [h0]
    · change (F (x, 1)).1 = f₁ x
      rw [h1]
