import OMAStatements.S_mo_218130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218130.main := by
  intro p q
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨b, -a, by linear_combination -hab, ?_⟩
    intro u v h
    refine ⟨a * (u - b) + b * (v + a), ?_, ?_⟩
    · linear_combination (-(u - b) - b) * hab - b * h
    · linear_combination (-(v + a) + a) * hab + a * h
  · rintro ⟨r, s, h, _⟩
    exact ⟨-s, r, by linear_combination -h⟩
