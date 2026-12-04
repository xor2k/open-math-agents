import OMAStatements.S_mo_132842
open OMA.S_mo_132842

theorem OMA.solution : type_of% @OMA.S_mo_132842.main := by
  intro n hn
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A := Matrix (Fin n) (Fin n) ℂ
  have hs (c : ℂ) : spectrum ℂ (algebraMap ℂ A c) = {c} := by
    ext z
    change (¬ IsUnit (algebraMap ℂ A z - algebraMap ℂ A c)) ↔ z = c
    rw [← map_sub]
    constructor
    · intro h
      by_contra hne
      exact h ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap ℂ A))
    · rintro rfl
      simp
  have hp : spectrum ℂ (1 : A) = {1} := by simpa using hs 1
  have hm : spectrum ℂ (-1 : A) = {-1} := by simpa using hs (-1)
  have hspec : spectrum ℂ (1 : A) ≠ spectrum ℂ (-1 : A) := by
    rw [hp, hm]
    intro h
    have hmem : (1 : ℂ) ∈ ({-1} : Set ℂ) := h ▸ Set.mem_singleton (1 : ℂ)
    have heq : (1 : ℂ) = -1 := Set.mem_singleton_iff.mp hmem
    norm_num at heq
  refine ⟨1, 1, -1, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hp, hm, hspec⟩
  · exact one_mem _
  · exact one_mem _
  · intro j
    exact ⟨1, by simp⟩
  · change (-1 : A) ∈ unitary A
    rw [Unitary.mem_iff]
    dsimp [A]
    simp
  · intro j
    exact ⟨1, by simp⟩
  · intro h
    exact hspec (congrArg (spectrum ℂ) h)
