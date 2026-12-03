import OMAStatements.S_mo_363264
import Mathlib

namespace OMA.H363

open OMA.S_mo_363264

def PP : ℕ → PartOrd.{0}
  | 0 => PartOrd.of ℝ
  | 2 => PartOrd.of ℕᵒᵈ
  | _ => PartOrd.of PUnit

def toP2 (a : ℕ) : PP 2 := OrderDual.toDual a
def ofP2 (x : PP 2) : ℕ := OrderDual.ofDual x
lemma of_toP2 (a : ℕ) : ofP2 (toP2 a) = a := rfl
lemma le_P2 {x y : PP 2} : x ≤ y ↔ ofP2 y ≤ ofP2 x := Iff.rfl

lemma dist_subsingleton (P : Type) [PartialOrder P] [Subsingleton P] (κ : Cardinal.{0}) :
    distributive P κ := by
  intro I _ D hD p
  refine ⟨p, le_rfl, ?_⟩
  rw [Set.mem_iInter]
  intro i
  obtain ⟨q, -, hq⟩ := (hD i).1 p
  rwa [Subsingleton.elim q p] at hq

lemma dist_two (P : Type) [PartialOrder P] :
    distributive P (Order.succ 1) := by
  intro I hI D hD p
  have hsub : Subsingleton I := by
    rw [← Cardinal.le_one_iff_subsingleton]
    exact Order.lt_succ_iff.mp hI
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i0⟩⟩
  · exact ⟨p, le_rfl, by simp⟩
  · obtain ⟨q, hq, hqD⟩ := (hD i0).1 p
    refine ⟨q, hq, ?_⟩
    rw [Set.mem_iInter]
    intro i
    rwa [Subsingleton.elim i i0]

end OMA.H363

open OMA.S_mo_363264 OMA.H363

theorem OMA.solution : type_of% @OMA.S_mo_363264.main := by
  intro h
  have hyp : ∀ n, distributive (PP (n + 1)) (Order.succ (Cardinal.mk (PP n))) := by
    intro n
    match n with
    | 0 => exact dist_subsingleton (PUnit) _
    | 1 =>
      have : Cardinal.mk (PP 1) = 1 := by
        show Cardinal.mk PUnit = 1
        simp
      rw [this]
      exact dist_two _
    | n + 2 => exact dist_subsingleton (PUnit) _
  have H := h PP hyp
  have hc : Cardinal.mk ℕ < Cardinal.mk (PP 0) := by
    show Cardinal.mk ℕ < Cardinal.mk ℝ
    rw [Cardinal.mk_real, Cardinal.mk_nat]
    exact Cardinal.aleph0_lt_continuum
  let D : ℕ → Set ((n : ℕ) → PP (n + 1)) := fun k => {f | k ≤ ofP2 (f 1)}
  have hD : ∀ k, forcingDense (D k) ∧ IsLowerSet (D k) := by
    intro k
    constructor
    · intro f
      refine ⟨Function.update f 1 (toP2 (max k (ofP2 (f 1)))), ?_, ?_⟩
      · intro j
        by_cases hj : j = 1
        · subst hj
          rw [Function.update_self, le_P2, of_toP2]
          exact le_max_right _ _
        · rw [Function.update_of_ne hj]
      · show k ≤ ofP2 (Function.update f 1 _ 1)
        rw [Function.update_self, of_toP2]
        exact le_max_left _ _
    · intro a b hab ha
      have h1 : b 1 ≤ a 1 := hab 1
      rw [le_P2] at h1
      exact le_trans (show k ≤ ofP2 (a 1) from ha) h1
  let f0 : (n : ℕ) → PP (n + 1) := fun n =>
    match n with
    | 0 => PUnit.unit
    | 1 => toP2 0
    | _ + 2 => PUnit.unit
  obtain ⟨q, -, hq⟩ := H ℕ hc D hD f0
  rw [Set.mem_iInter] at hq
  have := hq (ofP2 (q 1) + 1)
  exact absurd (show ofP2 (q 1) + 1 ≤ ofP2 (q 1) from this) (by omega)

