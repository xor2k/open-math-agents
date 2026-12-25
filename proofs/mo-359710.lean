import OMAStatements.S_mo_359710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359710.main := by
  intro K U V _ _ _ _ _ B d s i hskew hs hdi hadj
  refine ⟨?_, ?_⟩
  · intro x y hx hy f g
    have h1 : B x (i g) = 0 := by rw [hskew, hadj, hx, map_zero, neg_zero]
    have h2 : B (i f) y = 0 := by rw [hadj, hy, map_zero]
    have h3 : B (i f) (i g) = 0 := by rw [hadj, hdi, map_zero]
    simp only [map_add, LinearMap.add_apply, h1, h2, h3, add_zero]
  · intro x
    constructor
    · intro h
      refine ⟨(B x).comp s, ?_⟩
      apply B.injective
      ext y
      have h4 := h (y - s (d y)) (by rw [map_sub, hs, sub_self])
      rw [map_sub, sub_eq_zero] at h4
      rw [hadj, LinearMap.comp_apply, h4]
    · rintro ⟨f, rfl⟩ y hy
      rw [hadj, hy, map_zero]
