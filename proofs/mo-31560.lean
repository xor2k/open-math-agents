import OMAStatements.S_mo_31560

open OMA.S_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA hnonzero
  have hunion : {z : K | ∃ a ∈ A, a * z = 0} = {0} := by
    apply Set.ext
    intro z
    change (∃ a ∈ A, a * z = 0) ↔ z ∈ ({0} : Set K)
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, haz⟩
      exact (mul_eq_zero.mp haz).resolve_left (hnonzero a ha)
    · intro hz
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, by simp [hz]⟩
  refine ⟨hunion, ?_⟩
  rw [hunion]
  apply Set.ext
  intro z
  change z ∉ ({0} : Set K) ↔ z ≠ 0
  rw [Set.mem_singleton_iff]
