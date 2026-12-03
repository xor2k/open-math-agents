import OMAStatements.S_arxiv_2609_23078

open OMA.S_arxiv_2609_23078

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main := by
  classical
  intro B I hFinite string head head_mem lowest reachable
  have propagate {S : Set B} (hS : Extremal string head S)
      {i : I} {b u v : B} (hu : u ∈ string i b) (hne : u ≠ head i b)
      (hv : v ∈ string i b) (huS : u ∈ S) : v ∈ S := by
    have hu' : u ∈ string i b ∩ S := ⟨hu, huS⟩
    rcases hS i b with h | h | h
    · rw [h] at hu'
      simp at hu'
    · have hv' : v ∈ string i b ∩ S := by
        rw [h]
        exact hv
      exact hv'.2
    · rw [h] at hu'
      exact (hne (Set.mem_singleton_iff.mp hu')).elim
  have avoidsLowest {S : Set B} (hS : Extremal string head S)
      (hproper : S ≠ Set.univ) : lowest ∉ S := by
    intro hl
    have hall (x : B) : x ∈ S := by
      induction reachable x with
      | refl => exact hl
      | tail _ hstep ih =>
          obtain ⟨i, b, hu, hne, hv⟩ := hstep
          exact propagate hS (i := i) (b := b) hu hne hv ih
    apply hproper
    apply Set.ext
    intro x
    exact ⟨fun _ => Set.mem_univ x, fun _ => hall x⟩
  let A : Set B := {x | ∃ S : Set B, Extremal string head S ∧ S ≠ Set.univ ∧ x ∈ S}
  have hAproper : A ≠ Set.univ := by
    intro h
    have hl : lowest ∈ A := by
      rw [h]
      exact Set.mem_univ lowest
    obtain ⟨S, hS, hproper, hlS⟩ := hl
    exact avoidsLowest hS hproper hlS
  have hA : Extremal string head A := by
    intro i b
    by_cases h : ∃ u : B, u ∈ string i b ∧ u ≠ head i b ∧ u ∈ A
    · right
      left
      obtain ⟨u, hu, hne, huA⟩ := h
      obtain ⟨S, hS, hproper, huS⟩ := huA
      apply Set.ext
      intro v
      constructor
      · intro hv
        exact hv.1
      · intro hv
        exact ⟨hv, ⟨S, hS, hproper, propagate hS (i := i) (b := b) hu hne hv huS⟩⟩
    · have onlyHead {u : B} (hu : u ∈ string i b ∩ A) : u = head i b := by
        by_contra hne
        exact h ⟨u, hu.1, hne, hu.2⟩
      by_cases hh : head i b ∈ A
      · right
        right
        apply Set.ext
        intro u
        constructor
        · intro hu
          exact Set.mem_singleton_iff.mpr (onlyHead hu)
        · intro hu
          have heq : u = head i b := Set.mem_singleton_iff.mp hu
          subst u
          exact ⟨head_mem i b, hh⟩
      · left
        apply Set.ext
        intro u
        constructor
        · intro hu
          have heq : u = head i b := onlyHead hu
          subst u
          exact (hh hu.2).elim
        · intro hu
          simp at hu
  have hgreatest : IsGreatest {S : Set B | Extremal string head S ∧ S ≠ Set.univ} A := by
    refine ⟨⟨hA, hAproper⟩, ?_⟩
    intro S hS x hx
    exact ⟨S, hS.1, hS.2, hx⟩
  refine ⟨A, hgreatest, ?_⟩
  intro S hS
  exact le_antisymm (hgreatest.2 hS.1) (hS.2 hgreatest.1)
