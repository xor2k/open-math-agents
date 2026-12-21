import OMAStatements.S_mo_441676

namespace OMA.Mo441676

open OMA.S_mo_441676

private theorem closed_of_open_subset {α : Type} {T : TopSpace α}
    (hirr : IsIrreducible T) {U C : α → Prop}
    (hopen : T.IsOpen U) (hne : ∃ x, U x) (hclosed : IsClosed T C)
    (hsub : ∀ x, U x → C x) : ∀ x, C x := by
  intro x
  apply Classical.byContradiction
  intro hx
  obtain ⟨z, hz, hnz⟩ := hirr U (fun y => ¬ C y) hopen hclosed hne ⟨x, hx⟩
  exact hnz (hsub z hz)

end OMA.Mo441676

open OMA.S_mo_441676 OMA.Mo441676 in
theorem OMA.solution : type_of% @OMA.S_mo_441676.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D T hirr hopen hne hclosed
    have hall : ∀ w, ProjectedS D w :=
      closed_of_open_subset hirr hopen hne hclosed fun w hw =>
        ⟨D.phi w.val.2, D.phi_in_gamma _ hw, D.phi_contains _ _ hw w.property⟩
    refine ⟨hall, ?_⟩
    intro H L _ hsingle p hp
    obtain ⟨L', hg, hi⟩ := hall ⟨(p, H), hp⟩
    change D.GammaPhi H L' at hg
    change D.InL p L' at hi
    rw [hsingle L' hg] at hi
    exact hi
  · intro D T hirr hopen hne hclosed H L hg p hp
    have hall : ∀ y, IncidenceZ D y :=
      closed_of_open_subset hirr hopen hne hclosed (by
        intro y hy
        change D.U y.val.2.1 ∧ y.val.2.2 = D.phi y.val.2.1 at hy
        change D.InL y.val.1 y.val.2.2
        rw [hy.2]
        exact D.phi_contains _ _ hy.1 y.property.1)
    exact hall ⟨(p, H, L), hp, hg⟩
  · constructor
    · rintro ⟨⟨p, H⟩, hp⟩
      change ∃ L, lineP2Data.GammaPhi H L ∧ lineP2Data.InL p L
      cases H with
      | none => exact ⟨p, trivial, rfl⟩
      | some x => exact ⟨x, rfl, hp⟩
    · refine ⟨0, trivial, 1, trivial, ?_⟩
      change (1 : Fin 3) ≠ 0
      decide
  · intro H_sp T h hirr hsemi
    have hglobal : ∀ U, T.IsOpen U → (∃ H, U H) →
        (∀ H, U H → 1 ≤ h H) → ∀ H, 1 ≤ h H :=
      fun U hopen hne hsub => closed_of_open_subset hirr hopen hne (hsemi 1) hsub
    refine ⟨hglobal, ?_⟩
    intro H₀ hzero
    have heq : (fun H => ¬ 1 ≤ h H) = (fun H => h H = 0) := by
      funext H
      apply propext
      cases h H <;> simp
    have hopen : T.IsOpen (fun H => ¬ 1 ≤ h H) := hsemi 1
    rw [heq] at hopen
    refine ⟨hopen, ⟨H₀, hzero⟩, ?_⟩
    intro U hU hne hsub
    have hle := hglobal U hU hne hsub H₀
    simpa [hzero] using hle
  · intro K V R VS X₀ beta hspan hvanish v
    induction hspan v with
    | zero => exact beta.map_zero
    | cons a x y hx hy ih =>
        rw [beta.map_add, beta.map_smul, hvanish x hx, R.mul_zero, R.zero_add, ih]
