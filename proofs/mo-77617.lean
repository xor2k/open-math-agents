import OMAStatements.S_mo_77617

open FirstOrder FirstOrder.Language OMA.S_mo_77617
open scoped Cardinal Ordinal

/-- The order is nonempty and every element has a strictly larger element. -/
private def noMaxSentence : L.Sentence :=
  (⊤ : L.BoundedFormula Empty 1).ex ⊓
    (Relations.boundedFormula₂ (Rel.mem : L.Relations 2)
      (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).ex.all

private lemma holds_noMaxSentence (a : Ordinal) (R : Set Ordinal) :
    Holds noMaxSentence a R ↔
      Nonempty (Set.Iio a) ∧ ∀ x : Set.Iio a, ∃ y : Set.Iio a, x < y := by
  simp only [Holds, noMaxSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_top, BoundedFormula.realize_all,
    exists_true_iff_nonempty]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77617.main) := by
  intro h
  have hw := (h ℵ₀).mpr Cardinal.isRegular_aleph0
  have hω : Holds noMaxSentence (Cardinal.ord ℵ₀) ∅ := by
    rw [Cardinal.ord_aleph0, holds_noMaxSentence]
    refine ⟨⟨⟨0, Ordinal.omega0_pos⟩⟩, ?_⟩
    intro x
    exact ⟨⟨Order.succ x.val, Ordinal.isSuccLimit_omega0.succ_lt x.property⟩,
      Order.lt_succ x.val⟩
  obtain ⟨a, ha, hreflect⟩ := hw noMaxSentence ∅ (Set.empty_subset _) hω
  rw [Cardinal.ord_aleph0] at ha
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  obtain ⟨⟨x⟩, hnext⟩ := (holds_noMaxSentence _ _).mp hreflect
  cases n with
  | zero =>
    have hx : x.val < 0 := x.property
    exact (not_lt_of_ge bot_le) hx
  | succ n =>
    rw [Nat.cast_succ, ← Order.succ_eq_add_one] at hnext
    obtain ⟨y, hy⟩ := hnext ⟨n, Order.lt_succ (n : Ordinal)⟩
    have hy_le : y.val ≤ (n : Ordinal) := Order.le_of_lt_succ y.property
    exact (not_lt_of_ge hy_le) hy
