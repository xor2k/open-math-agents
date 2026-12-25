import OMAStatements.S_mo_56355
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_56355.main := by
  intro R _ f J hf
  refine ⟨fun z => ?_, fun r s => ?_⟩
  · rw [Ideal.mem_inf, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      exact ⟨a, by rwa [mul_comm], mul_comm _ _⟩
    · rintro ⟨r, h, rfl⟩
      exact ⟨⟨r, mul_comm _ _⟩, h⟩
  · rw [Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨z, hz, h⟩
      have h2 : z = r - s := hf (by simpa [mul_sub] using h)
      rwa [← h2]
    · intro h
      exact ⟨r - s, h, mul_sub _ _ _⟩
