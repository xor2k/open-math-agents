import OMAStatements.S_mo_179005

open OMA.S_mo_179005

theorem OMA.solution : type_of% @OMA.S_mo_179005.main := by
  intro G H _ _ A B hA
  let i := MonoidHom.inl G H
  let j := MonoidHom.inr G H
  let S : Set (G × H) := i '' A.letters ∪ j '' B.letters
  have hi {a : G} (ha : a ∈ A.letters) : i a ∈ S :=
    Or.inl ⟨a, ha, rfl⟩
  have hj {b : H} (hb : b ∈ B.letters) : j b ∈ S :=
    Or.inr ⟨b, hb, rfl⟩
  let P : Alphabet (G × H) :=
    { letters := S
      finite := (A.finite.image i).union (B.finite.image j)
      unit := hi A.unit
      inverse := by
        rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · rw [← map_inv]
          exact hi (A.inverse a ha)
        · rw [← map_inv]
          exact hj (B.inverse b hb)
      generates := by
        rintro ⟨g, h⟩
        obtain ⟨u, hu, hgu⟩ := A.generates g
        obtain ⟨v, hv, hhv⟩ := B.generates h
        refine ⟨u.map i ++ v.map j, ?_, ?_⟩
        · simp only [List.forall_mem_append, List.forall_mem_map]
          exact ⟨fun a ha => hi (hu a ha), fun b hb => hj (hv b hb)⟩
        · simp [List.prod_append, ← map_list_prod, hgu, hhv, i, j] }
  refine ⟨P, rfl, ?_⟩
  rintro ⟨f, C, hC, hf⟩
  apply hA
  refine ⟨fun x => f (i x), C, hC, ?_⟩
  intro x y
  -- Lifting and projecting preserve the set of representing word lengths.
  have hd : wd A.letters x y = wd S (i x) (i y) := by
    unfold wd
    apply congrArg sInf
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hprod, hlen⟩
      refine ⟨w.map i, List.forall_mem_map.2 (fun a ha => hi (hw a ha)), ?_, ?_⟩
      · rw [← map_list_prod, hprod, map_mul, map_inv]
      · simpa only [List.length_map] using hlen
    · rintro ⟨w, hw, hprod, hlen⟩
      let p := MonoidHom.fst G H
      refine ⟨w.map p, List.forall_mem_map.2 ?_, ?_, ?_⟩
      · intro a ha
        rcases hw a ha with (⟨b, hb, rfl⟩ | ⟨b, _, rfl⟩)
        · exact hb
        · exact A.unit
      · rw [← map_list_prod, hprod, map_mul, map_inv]
        rfl
      · simpa only [List.length_map] using hlen
  rw [hd]
  exact hf (i x) (i y)
