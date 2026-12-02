import OMAStatements.S_mo_95575
import Mathlib

open OMA.S_mo_95575

theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  constructor
  · intro h X Y Z hX hY hZ
    ext w
    simp only [setMul, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, c, hc, (h a b c).symm⟩
    · rintro ⟨a, ha, c, hc, rfl⟩
      obtain ⟨b, hb⟩ := hY
      exact ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, h a b c⟩
  · rintro ⟨s⟩
    refine ⟨{s}, ∅, {s}, ?_⟩
    intro h
    have : s * s ∈ setMul {s} {s} := ⟨s, rfl, s, rfl, rfl⟩
    rw [← h] at this
    simp [setMul] at this
