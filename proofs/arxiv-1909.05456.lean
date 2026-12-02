import OMAStatements.S_arxiv_1909_05456

open Finset

-- adapted from `exists_mem_part` in proofs/oeis-a092920.lean
private lemma exists_mem_block {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (univ : Finset Ω)) (x : Ω) :
    ∃ B ∈ P.parts, x ∈ B := by
  have hx : x ∈ P.parts.biUnion id := by
    rw [P.biUnion_parts]
    exact mem_univ x
  simpa using mem_biUnion.mp hx

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ htrans P hinvariant g
  by_cases hΩ : Nonempty Ω
  · obtain ⟨x₀⟩ := hΩ
    obtain ⟨B₀, hB₀, hx₀⟩ := exists_mem_block P x₀
    -- Transitivity makes all blocks translates of the block containing x₀.
    have hcard : ∀ B ∈ P.parts, B.card = B₀.card := by
      intro B hB
      obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB
      obtain ⟨a, ha⟩ := htrans.exists_smul_eq x₀ y
      have himage : B₀.image (fun x => a • x) = B :=
        P.eq_of_mem_parts (hinvariant a B₀ hB₀) hB (mem_image.mpr ⟨x₀, hx₀, ha⟩) hy
      rw [← himage]
      exact card_image_of_injective _ (MulAction.toPerm a).injective
    have htotal : Fintype.card Ω = P.parts.card * B₀.card := by
      calc
        Fintype.card Ω = ∑ B ∈ P.parts, B.card := by
          simpa using P.sum_card_parts.symm
        _ = ∑ _B ∈ P.parts, B₀.card := sum_congr rfl hcard
        _ = _ := by simp

    let fixedPoints := univ.filter (fun x : Ω => g • x = x)
    let fixedBlocks := P.parts.filter (fun B => B.image (fun x => g • x) = B)
    -- A fixed point lies in a fixed block because two blocks meeting at that point coincide.
    have hsubset : fixedPoints ⊆ fixedBlocks.biUnion id := by
      intro x hx
      have hfix := (mem_filter.mp hx).2
      obtain ⟨B, hB, hxB⟩ := exists_mem_block P x
      have himage : B.image (fun y => g • y) = B :=
        P.eq_of_mem_parts (hinvariant g B hB) hB (mem_image.mpr ⟨x, hxB, hfix⟩) hxB
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, himage⟩, hxB⟩
    have hbound : fixedPoints.card ≤ fixedBlocks.card * B₀.card :=
      (card_le_card hsubset).trans
        (card_biUnion_le_card_mul fixedBlocks id B₀.card
          (fun B hB => (hcard B (mem_filter.mp hB).1).le))

    have hΩpos : (0 : ℚ) < Fintype.card Ω := by
      have : Nonempty Ω := ⟨x₀⟩
      exact_mod_cast Fintype.card_pos (α := Ω)
    have hPpos : (0 : ℚ) < P.parts.card := by
      exact_mod_cast card_pos.mpr ⟨B₀, hB₀⟩
    change (fixedPoints.card : ℚ) / Fintype.card Ω ≤
      (fixedBlocks.card : ℚ) / P.parts.card
    apply (div_le_div_iff₀ hΩpos hPpos).mpr
    rw [htotal]
    push_cast
    calc
      (fixedPoints.card : ℚ) * P.parts.card ≤
          ((fixedBlocks.card : ℚ) * B₀.card) * P.parts.card := by
        gcongr
        exact_mod_cast hbound
      _ = _ := by ring
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    have hparts : P.parts = ∅ :=
      P.parts_eq_empty_iff.mpr (Subsingleton.elim _ _)
    simp [hparts]
