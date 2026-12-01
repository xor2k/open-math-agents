import OMAStatements.S_arxiv_2302_04976

private theorem exists_ordering {α : Type} [Fintype α] {n : ℕ}
    (hcard : Fintype.card α = n) (r : α → α → Prop)
    (hirr : ∀ i, ¬ r i i) (htrans : ∀ ⦃i j k⦄, r i j → r j k → r i k) :
    ∃ e : α ≃ Fin n, ∀ ⦃i j⦄, r i j → e i < e j := by
  let leR (i j : α) := i = j ∨ r i j
  have hR : IsPartialOrder α leR := {
    refl i := Or.inl rfl
    trans := by
      rintro i j k (rfl | hij) hjk
      · exact hjk
      rcases hjk with rfl | hjk
      · exact Or.inr hij
      · exact Or.inr (htrans hij hjk)
    antisymm := by
      rintro i j (h | hij) (h' | hji)
      · exact h
      · exact h
      · exact h'.symm
      · exact (hirr i (htrans hij hji)).elim }
  obtain ⟨leL, hL, hle⟩ := @extend_partialOrder α leR hR
  let order : LinearOrder α := {
    le := leL
    le_refl := hL.refl
    le_trans := hL.trans
    le_antisymm := hL.antisymm
    le_total := hL.total
    toDecidableLE := Classical.decRel _ }
  let e := (Fintype.orderIsoFinOfCardEq α hcard).symm
  refine ⟨e.toEquiv, ?_⟩
  intro i j hij
  apply e.lt_iff_lt.mpr
  exact lt_of_le_of_ne (hle i j (Or.inr hij)) (by rintro rfl; exact hirr i hij)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P hR hP hAsymm hTotal hRP
  let Q (i j : Fin n) := i = j ∨ P i j
  have qTrans : ∀ ⦃i j k⦄, Q i j → Q j k → Q i k := by
    rintro i j k (rfl | hij) hjk
    · exact hjk
    rcases hjk with rfl | hjk
    · exact Or.inr hij
    by_cases hik : i = k
    · exact Or.inl hik
    · exact Or.inr (hP.2 hik hij hjk)

  let S (i j : Fin n) := R i j ∨ (Q i j ∧ ¬ Q j i)
  have sIrrefl : ∀ i, ¬ S i i := by
    rintro i (hii | ⟨hii, hn⟩)
    · exact hR.1 i hii
    · exact hn hii
  have sTrans : ∀ ⦃i j k⦄, S i j → S j k → S i k := by
    rintro i j k (hij | ⟨hij, hji⟩) (hjk | ⟨hjk, hkj⟩)
    · exact Or.inl (hR.2 (by rintro rfl; exact hAsymm hij hjk) hij hjk)
    · have hqij : Q i j := Or.inr (hRP hij)
      exact Or.inr ⟨qTrans hqij hjk, fun hki => hkj (qTrans hki hqij)⟩
    · have hqjk : Q j k := Or.inr (hRP hjk)
      exact Or.inr ⟨qTrans hij hqjk, fun hki => hji (qTrans hqjk hki)⟩
    · exact Or.inr ⟨qTrans hij hjk, fun hki => hji (qTrans hjk hki)⟩

  obtain ⟨w, hw⟩ := exists_ordering (Fintype.card_fin n) S sIrrefl sTrans
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    exact hw (Or.inl hij)
  · intro i j hij
    have hne : i ≠ j := by rintro rfl; exact (lt_irrefl _) hij
    by_contra hn
    have hji : P j i := (hTotal hne).resolve_left hn
    have hs : S j i := Or.inr ⟨Or.inr hji, fun hq => hq.elim hne hn⟩
    exact (not_lt_of_ge hij.le) (hw hs)
