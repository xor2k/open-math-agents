import OMAStatements.S_mo_115799

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_115799

private theorem terminalTest_iff {C : Type*} [Category C] (A : C) :
    terminalTest A ↔ Nonempty (IsTerminal A) := by
  constructor
  · intro h
    refine ⟨IsTerminal.ofUniqueHom (fun Z => Classical.choose (h Z)) ?_⟩
    intro Z f
    exact (Classical.choose_spec (h Z)).2 f trivial
  · rintro ⟨h⟩ Z
    exact ⟨h.from Z, trivial, fun f _ => h.hom_ext f (h.from Z)⟩

private theorem binaryFan_iff {C : Type*} [Category C] {X A B : C}
    (p : X ⟶ A) (q : X ⟶ B) :
    (∀ (Z : C) (a : Z ⟶ A) (b : Z ⟶ B), ∃! m : Z ⟶ X, m ≫ p = a ∧ m ≫ q = b) ↔
      Nonempty (IsLimit (BinaryFan.mk p q)) := by
  constructor
  · intro h
    refine ⟨BinaryFan.IsLimit.mk (BinaryFan.mk p q)
      (fun {Z} a b => Classical.choose (h Z a b)) ?_ ?_ ?_⟩
    · intro Z a b
      exact (Classical.choose_spec (h Z a b)).1.1
    · intro Z a b
      exact (Classical.choose_spec (h Z a b)).1.2
    · intro Z a b m ha hb
      exact (Classical.choose_spec (h Z a b)).2 m ⟨ha, hb⟩
  · rintro ⟨h⟩ Z a b
    let s := BinaryFan.mk a b
    have hp : h.lift s ≫ p = a := h.fac s ⟨WalkingPair.left⟩
    have hq : h.lift s ≫ q = b := h.fac s ⟨WalkingPair.right⟩
    refine ⟨h.lift s, ⟨hp, hq⟩, ?_⟩
    rintro m ⟨ha, hb⟩
    exact BinaryFan.IsLimit.hom_ext h (ha.trans hp.symm) (hb.trans hq.symm)

private theorem validCandidate_iff {C : Type*} [Category C] {X : C}
    (c : ProductCandidate X) :
    validCandidate c ↔
      ¬ Nonempty (IsTerminal c.1) ∧ ¬ Nonempty (IsTerminal c.2.1) ∧
        Nonempty (IsLimit (BinaryFan.mk c.2.2.1 c.2.2.2)) := by
  rw [validCandidate, terminalTest_iff, terminalTest_iff, binaryFan_iff]

theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C _ _ _ _ X candidates complete
  constructor
  · intro c hc
    unfold factorSearch at hc
    -- adapted from `find?_finRange_mem` in proofs/mo-420356.lean
    exact (validCandidate_iff c).mp (of_decide_eq_true (List.find?_eq_some_iff_append.mp hc).1)
  · rw [factorSearch, List.find?_eq_none]
    simp only [decide_eq_true_eq, not_exists]
    constructor
    · intro h c hc
      exact h c (complete c) ((validCandidate_iff c).mpr hc)
    · intro h c _ hc
      exact h c ((validCandidate_iff c).mp hc)
