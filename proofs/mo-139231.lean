import OMAStatements.S_mo_139231
import Mathlib

open CategoryTheory OMA.S_mo_139231

theorem OMA.solution : type_of% @OMA.S_mo_139231.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y f
    induction f using Quotient.inductionOn with | h A => rfl
  · intro X Y Z f g
    induction f using Quotient.inductionOn with | h A =>
    induction g using Quotient.inductionOn with | h B =>
    apply Quotient.sound
    refine ⟨
      { toFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩
        invFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl },
      fun _ => rfl,
      fun _ => rfl⟩
  · intro E
    refine ⟨?_, ?_, ?_⟩
    · rintro X Y A B ⟨e, hl, hr⟩
      have hpull_eq : E.pull A.left = (E.pull e).comp (E.pull B.left) := by
        rw [← E.pull_comp]
        congr 1; funext s; exact (hl s).symm
      have hpush_eq : E.push A.right = (E.push B.right).comp (E.push e) := by
        rw [← E.push_comp]
        congr 1; funext s; exact (hr s).symm
      have he_id : (E.push e).comp (E.pull e) = AddMonoidHom.id (E.M B.S) :=
        E.push_pull_equiv e
      dsimp only [rawPullPush]
      rw [hpull_eq, hpush_eq, AddMonoidHom.comp_assoc]
      have hmid : (E.push e).comp ((E.pull e).comp (E.pull B.left)) = E.pull B.left := by
        rw [← AddMonoidHom.comp_assoc, he_id, AddMonoidHom.id_comp]
      rw [hmid]
    · intro X
      dsimp only [rawPullPush, RawSpan.idSpan]
      rw [E.pull_id, E.push_id]; rfl
    · intro X Y Z A B
      dsimp only [rawPullPush, RawSpan.comp]
      let p₁ : { q : A.S × B.S // A.right q.1 = B.left q.2 } → A.S := fun p => p.1.1
      let p₂ : { q : A.S × B.S // A.right q.1 = B.left q.2 } → B.S := fun p => p.1.2
      change (E.push (B.right ∘ p₂)).comp (E.pull (A.left ∘ p₁)) =
        ((E.push B.right).comp (E.pull B.left)).comp ((E.push A.right).comp (E.pull A.left))
      rw [E.push_comp, E.pull_comp]
      calc ((E.push B.right).comp (E.push p₂)).comp ((E.pull p₁).comp (E.pull A.left))
          = (E.push B.right).comp (((E.push p₂).comp (E.pull p₁)).comp (E.pull A.left)) := by
            ext x; rfl
        _ = (E.push B.right).comp (((E.pull B.left).comp (E.push A.right)).comp (E.pull A.left)) := by
            rw [E.beck_chevalley A.right B.left]
        _ = ((E.push B.right).comp (E.pull B.left)).comp ((E.push A.right).comp (E.pull A.left)) := by
            ext x; rfl
  · intro S T Y _ _ _ _ r l α t
    dsimp only [finPush, finPull]
    let e : { p : { q : S × T // r q.1 = l q.2 } // p.1.2 = t } ≃
        { s : S // r s = l t } :=
      { toFun := fun p => ⟨p.1.1.1, p.1.2.trans (congrArg l p.2)⟩
        invFun := fun s => ⟨⟨(s.1, t), s.2⟩, rfl⟩
        left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl p.2.symm))
        right_inv := fun _ => rfl }
    change (∑ p ∈ Finset.univ.filter (fun p : { q : S × T // r q.1 = l q.2 } => p.1.2 = t),
            α p.1.1) =
          ∑ s ∈ Finset.univ.filter (fun s : S => r s = l t), α s
    rw [show (∑ p ∈ Finset.univ.filter (fun p : { q : S × T // r q.1 = l q.2 } => p.1.2 = t),
            α p.1.1) =
          ∑ p : { p : { q : S × T // r q.1 = l q.2 } // p.1.2 = t }, α p.1.1.1 from
        Finset.sum_subtype (Finset.univ.filter _)
          (fun _ => Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩)
          (fun p : { q : S × T // r q.1 = l q.2 } => α p.1.1)]
    rw [show (∑ s ∈ Finset.univ.filter (fun s : S => r s = l t), α s) =
          ∑ s : { s : S // r s = l t }, α s.1 from
        Finset.sum_subtype (Finset.univ.filter _)
          (fun _ => Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩)
          α]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
