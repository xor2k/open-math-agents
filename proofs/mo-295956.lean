import OMAStatements.S_mo_295956

open OMA.S_mo_295956

theorem OMA.solution : type_of% @OMA.S_mo_295956.main := by
  intro I L inst g
  have adj : ∀ (P : I → Prop) (x : L),
      realize g P ≤ x ↔ ∀ i, P i → nerve g x i := by
    intro P x
    simp only [realize, iSup_le_iff, nerve]
  have unit (P : I → Prop) : ∀ i, P i → g i ≤ realize g P :=
    (adj P _).mp le_rfl
  have counit (x : L) : realize g (nerve g x) ≤ x :=
    (adj _ _).mpr fun _ h => h
  have down (x : L) : Down g (nerve g x) :=
    fun _ _ h e => le_trans h e
  refine ⟨adj, ?_, ?_⟩
  · rintro ⟨reflect, _, meet⟩
    have dense (x : L) : realize g (nerve g x) = x :=
      le_antisymm (counit x) (reflect _ _ (unit _))
    refine ⟨dense, ?_⟩
    intro x s
    let P : I → Prop := fun i => ∃ y ∈ s, g i ≤ y
    have hp : Down g P := by
      rintro i j hij ⟨y, hy, hj⟩
      exact ⟨y, hy, hij.trans hj⟩
    have hs : realize g P = sSup s := by
      apply le_antisymm
      · apply (adj _ _).mpr
        rintro i ⟨y, hy, hi⟩
        exact hi.trans (le_sSup hy)
      · apply sSup_le
        intro y hy
        exact reflect _ _ fun i hi => unit P i ⟨y, hy, hi⟩
    apply le_antisymm
    · have eq := meet _ _ (down x) hp
      rw [dense, hs] at eq
      rw [← eq]
      apply (adj _ _).mpr
      rintro i ⟨hx, y, hy, hi⟩
      exact (le_inf hx hi).trans (le_iSup₂_of_le y hy le_rfl)
    · exact iSup₂_le fun y hy => inf_le_inf_left x (le_sSup hy)
  · rintro ⟨dense, frame⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y h
      exact (dense x).ge.trans ((adj _ _).mpr h)
    · exact le_antisymm le_top ((dense ⊤).ge.trans
        ((adj _ _).mpr fun i _ => unit _ i trivial))
    intro P Q hp hq
    have bound (x : L) (R : I → Prop) (z : L)
        (h : ∀ i, R i → x ⊓ g i ≤ z) : x ⊓ realize g R ≤ z := by
      let s : Set L := {y | ∃ i, R i ∧ g i = y}
      have hs : realize g R ≤ sSup s :=
        (adj _ _).mpr fun i hi => le_sSup (s := s) ⟨i, hi, rfl⟩
      refine (inf_le_inf_left x hs).trans ?_
      rw [frame x s]
      apply iSup₂_le
      rintro y ⟨i, hi, rfl⟩
      exact h i hi
    apply le_antisymm
    · exact le_inf ((adj _ _).mpr fun i hi => unit P i hi.1)
        ((adj _ _).mpr fun i hi => unit Q i hi.2)
    · apply bound
      intro j hj
      rw [inf_comm]
      apply bound
      intro i hi
      refine (dense (g j ⊓ g i)).ge.trans ((adj _ _).mpr ?_)
      intro k hk
      exact unit _ k ⟨hp k i (le_trans hk inf_le_right) hi,
        hq k j (le_trans hk inf_le_left) hj⟩
