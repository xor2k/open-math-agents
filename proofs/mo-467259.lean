import OMAStatements.S_mo_467259
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_467259.main := by
  intro G _ _
  classical
  have h1 : Nat.card (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) ≤ Nat.card (Subgroup G) :=
    Nat.card_le_card_of_surjective _ Quotient.mk''_surjective
  let F : Subgroup G → Finset {x : G // x ≠ 1} := fun H => Finset.univ.filter (fun x => x.1 ∈ H)
  have hF : Function.Injective F := by
    intro H K hHK
    ext x
    by_cases hx : x = 1
    · subst hx; simp [H.one_mem, K.one_mem]
    · have := congrArg (fun s => (⟨x, hx⟩ : {x : G // x ≠ 1}) ∈ s) hHK
      simpa [F] using this
  have h2 : Nat.card (Subgroup G) ≤ Nat.card (Finset {x : G // x ≠ 1}) :=
    Nat.card_le_card_of_injective F hF
  have h3 : Nat.card (Finset {x : G // x ≠ 1}) = 2 ^ (Fintype.card G - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega
