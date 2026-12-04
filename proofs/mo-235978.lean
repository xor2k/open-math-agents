import OMAStatements.S_mo_235978

open OMA.S_mo_235978

theorem OMA.solution : type_of% @OMA.S_mo_235978.main := by
  intro S _ _ P
  have rankBound (X : Finset S) : P.f X ≤ 2 * (X.card : ℤ) := by
    induction X using Finset.induction_on with
    | empty => simp [P.empty]
    | @insert x X hx ih =>
      have hu : ({x} : Finset S) ∪ X = insert x X := by
        ext y
        simp
      have hi : ({x} : Finset S) ∩ X = ∅ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false]
        rintro ⟨rfl, h⟩
        exact hx h
      have hs := P.submod {x} X
      rw [hu, hi, P.empty] at hs
      rw [Finset.card_insert_of_notMem hx, Nat.cast_succ]
      linarith [P.singleton x]
  have rankDiff (A B : Finset S) (h : A ⊆ B) :
      P.f B - P.f A ≤ 2 * (B.card : ℤ) - 2 * (A.card : ℤ) := by
    have hu : (B \ A) ∪ A = B := Finset.sdiff_union_of_subset h
    have hi : (B \ A) ∩ A = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
      exact fun ⟨⟨_, hn⟩, hm⟩ => hn hm
    have hs := P.submod (B \ A) A
    rw [hu, hi, P.empty] at hs
    have hc : ((B \ A).card : ℤ) = (B.card : ℤ) - (A.card : ℤ) := by
      rw [Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)]
    linarith [rankBound (B \ A)]
  let C (X : Finset S) : Finset S := Finset.univ \ X
  have cardC (X : Finset S) : ((C X).card : ℤ) =
      ((Finset.univ : Finset S).card : ℤ) - (X.card : ℤ) := by
    change ((Finset.univ \ X).card : ℤ) = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ X))]
  have involC (X : Finset S) : C (C X) = X := by
    ext x
    simp [C]
  have antiC (X Y : Finset S) (h : X ⊆ Y) : C Y ⊆ C X := by
    intro x hx
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
    exact fun hX => hx (h hX)
  have unionC (X Y : Finset S) : C (X ∪ Y) = C X ∩ C Y := by
    ext x
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter]
    tauto
  have interC (X Y : Finset S) : C (X ∩ Y) = C X ∪ C Y := by
    classical
    ext x
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
      Finset.mem_union]
    tauto
  have matching (X : Finset S) :
      IsMatching (dualFun P) X ↔ IsSpanning P.f (C X) := by
    change 2 * (X.card : ℤ) - P.f Finset.univ + P.f (C X) =
      2 * (X.card : ℤ) ↔ P.f (C X) = P.f Finset.univ
    constructor <;> intro h <;> linarith
  have spanning (X : Finset S) :
      IsSpanning (dualFun P) X ↔ IsMatching P.f (C X) := by
    have hu : C Finset.univ = ∅ := by simp [C]
    change 2 * (X.card : ℤ) - P.f Finset.univ + P.f (C X) =
      2 * ((Finset.univ : Finset S).card : ℤ) - P.f Finset.univ + P.f (C Finset.univ) ↔
      P.f (C X) = 2 * ((C X).card : ℤ)
    rw [hu, P.empty, cardC X]
    constructor <;> intro h <;> linarith
  have weightC (w : S → ℤ) (X : Finset S) :
      weight w (C X) = weight w Finset.univ - weight w X := by
    have hs := Finset.sum_sdiff (f := w) (Finset.subset_univ X)
    change (C X).sum w = _ - _
    unfold weight
    change (C X).sum w + X.sum w = Finset.univ.sum w at hs
    linarith
  have weighted (A B : Finset S → Prop) (h : ∀ X, B X ↔ A (C X))
      (w : S → ℤ) (t : ℤ) :
      (∃ X, A X ∧ weight w X = t) ↔
        (∃ Y, B Y ∧ weight w Y = weight w Finset.univ - t) := by
    constructor
    · rintro ⟨X, hX, hw⟩
      refine ⟨C X, (h (C X)).mpr ?_, ?_⟩
      · rwa [involC]
      · rw [weightC, hw]
    · rintro ⟨Y, hY, hw⟩
      refine ⟨C Y, (h Y).mp hY, ?_⟩
      rw [weightC, hw]
      ring
  refine ⟨?_, ?_, ?_, ?_, matching, spanning, weightC,
    weighted _ _ spanning, weighted _ _ matching⟩
  · simp [dualFun]
  · intro X Y h
    have hd := rankDiff (C Y) (C X) (antiC X Y h)
    rw [cardC X, cardC Y] at hd
    change 2 * (X.card : ℤ) - P.f Finset.univ + P.f (C X) ≤
      2 * (Y.card : ℤ) - P.f Finset.univ + P.f (C Y)
    linarith
  · intro X Y
    have hs := P.submod (C X) (C Y)
    rw [← interC X Y, ← unionC X Y] at hs
    have hc : ((X ∪ Y).card : ℤ) + ((X ∩ Y).card : ℤ) =
        (X.card : ℤ) + (Y.card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter X Y
    change (2 * ((X ∪ Y).card : ℤ) - P.f Finset.univ + P.f (C (X ∪ Y))) +
      (2 * ((X ∩ Y).card : ℤ) - P.f Finset.univ + P.f (C (X ∩ Y))) ≤
      (2 * (X.card : ℤ) - P.f Finset.univ + P.f (C X)) +
      (2 * (Y.card : ℤ) - P.f Finset.univ + P.f (C Y))
    linarith
  · intro x
    have hm := P.mono (C {x}) Finset.univ (Finset.subset_univ _)
    change 2 * (({x} : Finset S).card : ℤ) - P.f Finset.univ + P.f (C {x}) ≤ 2
    rw [Finset.card_singleton, Nat.cast_one]
    linarith
