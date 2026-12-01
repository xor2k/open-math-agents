import OMAStatements.S_mo_299134
import Mathlib

open Set OMA.S_mo_299134

private theorem stoneCechUnit_mem_closure_image {S : Type} [TopologicalSpace S]
    [DiscreteTopology S] (s : Set S) (y : S) :
    stoneCechUnit y ∈ closure (stoneCechUnit '' s) ↔ y ∈ s := by
  change y ∈ stoneCechUnit ⁻¹' closure (stoneCechUnit '' s) ↔ y ∈ s
  rw [← isInducing_stoneCechUnit.closure_eq_preimage_closure_image, closure_discrete]

private def boolMul (a : Bool) : Bool → Option Bool
  | false => none
  | true => some a

theorem OMA.solution : type_of% @OMA.S_mo_299134.main := by
  constructor
  · intro h
    have hassoc : associative boolMul := by
      intro a b c
      cases b <;> cases c <;> rfl
    have hadeq : adequate (productRelation boolMul 1) univ := by
      intro F hF
      refine ⟨fun _ => true, mem_univ _, ?_⟩
      intro x hx
      exact ⟨x, fun i => rfl⟩
    have hcofinal : cofinalDomains (productRelation boolMul 1) univ univ := by
      intro F hF
      exact ⟨F, hF, fun _ _ hDomains => hDomains⟩
    have hsubset := h Bool 1 boolMul hassoc univ univ
      (fun _ _ _ _ _ _ => mem_univ _) hadeq hcofinal (fun _ => mem_univ _)
      ⟨Subset.rfl, fun _ _ _ _ _ _ => mem_univ _⟩ hadeq hcofinal
    let y : Fin 1 → Bool := fun _ => false
    have hy : stoneCechUnit y ∈ betaDomains (productRelation boolMul 1) univ :=
      hsubset ⟨y, mem_univ _, rfl⟩
    have hDomain : y ∈ rightDomain (productRelation boolMul 1) y :=
      (stoneCechUnit_mem_closure_image _ _).mp (hy y (mem_univ y))
    obtain ⟨z, hz⟩ := hDomain
    have hnone : none = some (z 0) := hz 0
    cases hnone
  · intro S _ _ mul _ y
    simp only [betaDomains, mem_ofPred_eq, mem_univ, true_implies,
      stoneCechUnit_mem_closure_image, rightDomain, Option.isSome_iff_exists]
