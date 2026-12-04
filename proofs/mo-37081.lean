import OMAStatements.S_mo_37081

open OMA.S_mo_37081

theorem OMA.solution : type_of% @OMA.S_mo_37081.main := by
  intro P O rule
  refine ⟨?_, ?_, ?_⟩
  · intro U r
    rfl
  · intro U V W h k r
    rfl
  · intro I U V h cover comparisons r compatible
    classical
    let index (p : U) : I := (cover p p.property).choose
    have mem_index (p : U) : (p : P) ∈ V (index p) :=
      (cover p p.property).choose_spec
    let glued (p : U) : O p := (r (index p)).val ⟨p, mem_index p⟩
    have glued_eq (p : U) (i : I) (hi : (p : P) ∈ V i) :
        glued p = (r i).val ⟨p, hi⟩ := by
      exact congrArg
        (fun q : Record O rule (V (index p) ∩ V i) =>
          q.val ⟨p, ⟨mem_index p, hi⟩⟩)
        (compatible (index p) i)
    have valid (T : Set P) (k : T ⊆ U) :
        rule T (fun p => glued ⟨p, k p.property⟩) := by
      by_contra hn
      obtain ⟨i, ki⟩ := comparisons T k ⟨_, hn⟩
      have eq_reports :
          (fun p : T => glued ⟨p, k p.property⟩) =
            (fun p : T => (r i).val ⟨p, ki p.property⟩) := by
        funext p
        exact glued_eq ⟨p, k p.property⟩ i (ki p.property)
      apply hn
      rw [eq_reports]
      exact (r i).property T ki
    let s : Record O rule U := ⟨glued, valid⟩
    refine ⟨s, ?_, ?_⟩
    · intro i
      apply Subtype.ext
      funext p
      exact glued_eq ⟨p, h i p.property⟩ i p.property
    · intro t ht
      apply Subtype.ext
      funext p
      exact congrArg
        (fun q : Record O rule (V (index p)) => q.val ⟨p, mem_index p⟩)
        (ht (index p))
