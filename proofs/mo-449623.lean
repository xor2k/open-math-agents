import OMAStatements.S_mo_449623
import Mathlib

namespace OMA.P_mo_449623

open OMA.S_mo_449623

universe u

/-- a pair of words that fails to be an inclusion in some space -/
def Bad (p : List Bool × List Bool) : Prop :=
  ∃ (Y : Type u) (s : TopologicalSpace Y) (A : Set Y),
    ¬ (@wordAction Y s p.1 A ⊆ @wordAction Y s p.2 A)

/-- the index set of the disjoint sum: all failing pairs -/
abbrev Idx : Type := {p : List Bool × List Bool // Bad.{u} p}

/-- a chosen witness space for a failing pair -/
def Fib (i : Idx.{u}) : Type u := i.2.choose

noncomputable instance (i : Idx.{u}) : TopologicalSpace (Fib i) := i.2.choose_spec.choose

/-- the chosen witness subset -/
def wit (i : Idx.{u}) : Set (Fib i) := i.2.choose_spec.choose_spec.choose

lemma wit_spec (i : Idx.{u}) : ¬ (wordAction i.1.1 (wit i) ⊆ wordAction i.1.2 (wit i)) :=
  i.2.choose_spec.choose_spec.choose_spec

/-- the disjoint sum of all witness spaces -/
abbrev SumSp : Type u := Σ i : Idx.{u}, Fib i

lemma preimage_word (i : Idx.{u}) (A : Set SumSp.{u}) :
    ∀ w : List Bool, Sigma.mk i ⁻¹' wordAction w A = wordAction w (Sigma.mk i ⁻¹' A)
  | [] => rfl
  | false :: w => by
    simp only [wordAction]
    rw [(isOpenMap_sigmaMk).preimage_closure_eq_closure_preimage continuous_sigmaMk,
      preimage_word i A w]
  | true :: w => by
    simp only [wordAction]
    rw [Set.preimage_compl, preimage_word i A w]

end OMA.P_mo_449623

open OMA.P_mo_449623 in
theorem OMA.solution : type_of% @OMA.S_mo_449623.main := by
  refine ⟨SumSp, inferInstance, fun v w => ⟨fun h => h _ _, fun h Y s A => ?_⟩⟩
  by_contra hc
  let i : Idx := ⟨(v, w), ⟨Y, s, A, hc⟩⟩
  apply wit_spec i
  intro x hx
  have key : ∀ u : List Bool, x ∈ OMA.S_mo_449623.wordAction u (wit i) ↔
      (⟨i, x⟩ : SumSp) ∈ OMA.S_mo_449623.wordAction u (Sigma.mk i '' wit i) := by
    intro u
    rw [← Set.mem_preimage, preimage_word, Set.preimage_image_eq _ sigma_mk_injective]
  exact (key w).2 (h _ ((key v).1 hx))
