import OMAStatements.S_mo_282264

open ZFSet

theorem OMA.solution : type_of% @OMA.S_mo_282264.main := by
  intro inner hInner A
  let R : ZFSet := powerset omega
  have admissible (M : ZFSet → Prop) :
      (inner M ∧ M A ∧ M R) ↔ (inner M ∧ M ({A, R} : ZFSet)) := by
    constructor
    · rintro ⟨hM, hA, hR⟩
      exact ⟨hM, (hInner M hM).2 hA hR⟩
    · rintro ⟨hM, hPair⟩
      have hTrans := (hInner M hM).1
      exact ⟨hM, hTrans (mem_pair.mpr (Or.inl rfl)) hPair,
        hTrans (mem_pair.mpr (Or.inr rfl)) hPair⟩
  refine ⟨admissible, ?_, ?_⟩
  · intro L
    constructor
    · rintro ⟨hL, hA, hR, hLeast⟩
      refine ⟨hL, ((admissible L).mp ⟨hL, hA, hR⟩).2, ?_⟩
      intro M hM hPair
      obtain ⟨_, hMA, hMR⟩ := (admissible M).mpr ⟨hM, hPair⟩
      exact hLeast M hM hMA hMR
    · rintro ⟨hL, hPair, hLeast⟩
      obtain ⟨_, hA, hR⟩ := (admissible L).mpr ⟨hL, hPair⟩
      exact ⟨hL, hA, hR, fun M hM hMA hMR =>
        hLeast M hM ((admissible M).mp ⟨hM, hMA, hMR⟩).2⟩
  · intro hSub M
    have hUnion : A ∪ R = R :=
      ZFSet.ext fun _ => mem_union.trans ⟨fun h => h.elim (fun hx => hSub hx) id, Or.inr⟩
    change (inner M ∧ M (A ∪ R)) ↔ (inner M ∧ M R)
    rw [hUnion]
