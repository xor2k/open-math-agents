import OMAStatements.S_mo_284006
import Mathlib

open OMA.S_mo_284006

namespace OMA_Helpers

theorem key {A : Type*} (E : ElemAlg A) (j k : A) (h : E.crit j ≤ E.crit k) :
    (∀ n, E.crit k ≤ E.crit (fibTerm E.op (2*n+1) j k) ∧ E.crit (fibTerm E.op (2*n+2) j k) = E.crit j) ∧
    (∀ n, E.crit (fibTerm E.op (2*n+1) j k) < E.crit (fibTerm E.op (2*(n+1)+1) j k)) := by
  have step : ∀ n, (E.crit k ≤ E.crit (fibTerm E.op (2*n+1) j k) ∧ E.crit (fibTerm E.op (2*n+2) j k) = E.crit j) →
      E.crit (fibTerm E.op (2*n+1) j k) < E.crit (fibTerm E.op (2*(n+1)+1) j k) := by
    intro n ⟨h1, h2⟩
    have e : fibTerm E.op (2*(n+1)+1) j k = E.op (fibTerm E.op (2*n+2) j k) (fibTerm E.op (2*n+1) j k) := rfl
    rw [e]
    exact E.crit_ge _ _ (by omega)
  have R : ∀ n, E.crit k ≤ E.crit (fibTerm E.op (2*n+1) j k) ∧ E.crit (fibTerm E.op (2*n+2) j k) = E.crit j := by
    intro n
    induction n with
    | zero => exact ⟨le_refl _, rfl⟩
    | succ n ih =>
      have hc := step n ih
      obtain ⟨ih1, ih2⟩ := ih
      have e : fibTerm E.op (2*(n+1)+2) j k = E.op (fibTerm E.op (2*(n+1)+1) j k) (fibTerm E.op (2*n+2) j k) := rfl
      refine ⟨by omega, ?_⟩
      rw [e]
      refine (E.crit_lt _ _ ?_).trans ih2
      omega
  exact ⟨R, fun n => step n (R n)⟩

theorem gen {A : Type*} (E : ElemAlg A) (j k : A) (m : Nat) :
    InGen E.op j k (fibTerm E.op m j k) ∧ InGen E.op j k (fibTerm E.op (m+1) j k) := by
  induction m with
  | zero => exact ⟨InGen.genR, InGen.genR⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    cases m with
    | zero => exact InGen.genL
    | succ m' => exact InGen.app ih.2 ih.1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_284006.main := by
  intro A E j k h
  obtain ⟨R, C⟩ := OMA_Helpers.key E j k h
  have SM : StrictMono (fun i => E.crit (fibTerm E.op (2*i+1) j k)) := strictMono_nat_of_lt_succ C
  have nc : ∀ n a b, a < b → b ≤ n →
      ¬ E.cong (E.crit (fibTerm E.op (2*n+1) j k)) (fibTerm E.op (2*a+1) j k) (fibTerm E.op (2*b+1) j k) := by
    intro n a b hab hb hc
    have := E.cong_crit _ _ _ (SM (show a < n by omega)) hc
    exact absurd this (SM hab).ne
  refine ⟨fun n => (R n).2, C, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨fun i => fibTerm E.op (2*i.val+1) j k, fun i => (OMA_Helpers.gen E j k _).1, ?_⟩
    intro i₁ i₂ hne hc
    have h1 := i₁.isLt
    have h2 := i₂.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact nc n _ _ hlt (by omega) hc
    · exact nc n _ _ hlt (by omega) (E.cong_symm _ _ _ hc)
  · intro n
    refine ⟨fun i => E.crit (fibTerm E.op (2*i.val+1) j k), ?_, ?_⟩
    · intro a b hab
      exact Fin.ext (SM.injective hab)
    · intro i
      have h1 := i.isLt
      exact ⟨_, (OMA_Helpers.gen E j k _).1, rfl, SM.monotone (by omega : i.val ≤ n)⟩
  · intro hjk n
    refine ⟨Fin.cases j (fun i => fibTerm E.op (2*i.val+1) j k), ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact InGen.genL
      | succ a => exact (OMA_Helpers.gen E j k _).1
    · intro i₁ i₂ hne hc
      have hg : E.crit k ≤ E.crit (fibTerm E.op (2*n+1) j k) := (R n).1
      induction i₁ using Fin.cases with
      | zero =>
        induction i₂ using Fin.cases with
        | zero => exact hne rfl
        | succ b =>
          have hc' : E.cong (E.crit (fibTerm E.op (2*n+1) j k)) j (fibTerm E.op (2*b.val+1) j k) := hc
          have := E.cong_crit _ _ _ (by omega) hc'
          have := (R b.val).1
          omega
      | succ a =>
        induction i₂ using Fin.cases with
        | zero =>
          have hc' : E.cong (E.crit (fibTerm E.op (2*n+1) j k)) (fibTerm E.op (2*a.val+1) j k) j := hc
          have := E.cong_crit _ _ _ (by omega) (E.cong_symm _ _ _ hc')
          have := (R a.val).1
          omega
        | succ b =>
          have hc' : E.cong (E.crit (fibTerm E.op (2*n+1) j k)) (fibTerm E.op (2*a.val+1) j k) (fibTerm E.op (2*b.val+1) j k) := hc
          have hab : a ≠ b := fun e => hne (e ▸ rfl)
          have h1 := a.isLt
          have h2 := b.isLt
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
          · exact nc n _ _ hlt (by omega) hc'
          · exact nc n _ _ hlt (by omega) (E.cong_symm _ _ _ hc')
  · exact ⟨(OMA_Helpers.gen E j k 5).1, (R 1).2, h, C 0, C 1⟩
