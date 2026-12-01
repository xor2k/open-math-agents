import OMAStatements.S_mo_93567

open CategoryTheory CategoryTheory.Limits

/-- Pasting successor squares gives the pullback square for each map of the sequence. -/
private theorem equifibered_of_successor {C : Type*} [Category C] {A B : ℕ ⥤ C}
    {α : B ⟶ A}
    (h : ∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
      (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n)))) :
    NatTrans.Equifibered α := by
  intro i j g
  rw [← homOfLE_leOfHom g]
  have hij := leOfHom g
  change IsPullback (B.map (homOfLE hij)) (α.app i) (α.app j) (A.map (homOfLE hij))
  clear g
  induction j, hij using Nat.le_induction with
  | base =>
      have hid : homOfLE (Nat.le_refl i) = 𝟙 i := Subsingleton.elim _ _
      rw [hid, B.map_id, A.map_id]
      exact IsPullback.id_horiz (α.app i)
  | succ j hij ih =>
      simpa only [← Functor.map_comp, homOfLE_comp] using ih.paste_horiz (h j)

theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  constructor
  · intro hv B b α f comm h
    exact hv b α f comm (equifibered_of_successor h)
  · intro h B b α f comm he
    exact h B b α f comm (fun n => he (homOfLE (Nat.le_succ n)))
