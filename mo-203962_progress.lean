import Mathlib

namespace OMA.S_mo_203962

def Proper {D : YoungDiagram} (color : D.cells → ℕ) : Prop :=
  ∀ a b : D.cells, a ≠ b →
    (a.val.1 = b.val.1 ∨ a.val.2 = b.val.2) → color a ≠ color b

noncomputable def frequency {D : YoungDiagram} (color : D.cells → ℕ) (i : ℕ) : ℕ :=
  ({a : D.cells | color a = i} : Set D.cells).ncard

noncomputable def prefixCount {D : YoungDiagram} (color : D.cells → ℕ) (k : ℕ) : ℕ :=
  ({a : D.cells | color a < k} : Set D.cells).ncard

end OMA.S_mo_203962

namespace MO203962Aux
open OMA.S_mo_203962

/-- Cells of the subdiagram strictly beyond the first a rows and b columns. -/
def corner (D : YoungDiagram) (a b : ℕ) : Set D.cells :=
  {x | a ≤ x.val.1 ∧ b ≤ x.val.2}

/-- Cut bound: k colour classes cover at most k a + k b + (cells outside the first a rows
and b columns). -/
theorem prefix_le_cut {D : YoungDiagram} (c : D.cells → ℕ) (hc : Proper c) (k a b : ℕ) :
    prefixCount c k ≤ k * a + k * b + (corner D a b).ncard := by
  set S : Set D.cells := {x | c x < k}
  set S1 : Set D.cells := {x | c x < k ∧ x.val.1 < a}
  set S2 : Set D.cells := {x | c x < k ∧ a ≤ x.val.1 ∧ x.val.2 < b}
  have hsub : S ⊆ (S1 ∪ S2) ∪ corner D a b := by
    intro x hx
    simp only [S, S1, S2, corner, Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    omega
  have h1 : S1.ncard ≤ k * a := by
    have := Set.ncard_le_ncard_of_injOn (s := S1)
      (t := (Set.Iio k) ×ˢ (Set.Iio a)) (fun x => (c x, x.val.1))
      (by
        intro x hx
        simp only [S1, Set.mem_ofPred_eq] at hx
        simp [hx.1, hx.2])
      (by
        intro x hx y hy hxy
        simp only [Prod.mk.injEq] at hxy
        by_contra hne
        exact hc x y hne (Or.inl hxy.2) hxy.1)
      (by exact (Set.finite_Iio k).prod (Set.finite_Iio a))
    rw [Set.ncard_prod] at this
    simpa using this
  have h2 : S2.ncard ≤ k * b := by
    have := Set.ncard_le_ncard_of_injOn (s := S2)
      (t := (Set.Iio k) ×ˢ (Set.Iio b)) (fun x => (c x, x.val.2))
      (by
        intro x hx
        simp only [S2, Set.mem_ofPred_eq] at hx
        simp [hx.1, hx.2.2])
      (by
        intro x hx y hy hxy
        simp only [Prod.mk.injEq] at hxy
        by_contra hne
        exact hc x y hne (Or.inr hxy.2) hxy.1)
      (by exact (Set.finite_Iio k).prod (Set.finite_Iio b))
    rw [Set.ncard_prod] at this
    simpa using this
  calc prefixCount c k = S.ncard := rfl
    _ ≤ ((S1 ∪ S2) ∪ corner D a b).ncard := Set.ncard_le_ncard hsub
    _ ≤ (S1 ∪ S2).ncard + (corner D a b).ncard := Set.ncard_union_le _ _
    _ ≤ S1.ncard + S2.ncard + (corner D a b).ncard := by
        gcongr; exact Set.ncard_union_le _ _
    _ ≤ k * a + k * b + (corner D a b).ncard := by omega

/-- Reduction: a proper antitone colouring meeting some cut bound with equality for every k
dominates every other proper colouring. -/
theorem main_of_tight (D : YoungDiagram) (c : D.cells → ℕ) (hc : Proper c)
    (hanti : Antitone (frequency c))
    (htight : ∀ k, ∃ a b, k * a + k * b + (corner D a b).ncard ≤ prefixCount c k) :
    ∃ color : D.cells → ℕ, Proper color ∧ Antitone (frequency color) ∧
      ∀ other : D.cells → ℕ, Proper other → Antitone (frequency other) →
        ∀ k : ℕ, prefixCount other k ≤ prefixCount color k := by
  refine ⟨c, hc, hanti, fun other ho _ k => ?_⟩
  obtain ⟨a, b, hab⟩ := htight k
  exact (prefix_le_cut other ho k a b).trans hab

end MO203962Aux

theorem solution_standalone : ∀ D : YoungDiagram, ∃ color : D.cells → ℕ,
      OMA.S_mo_203962.Proper color ∧ Antitone (OMA.S_mo_203962.frequency color) ∧
        ∀ other : D.cells → ℕ, OMA.S_mo_203962.Proper other →
          Antitone (OMA.S_mo_203962.frequency other) →
          ∀ k : ℕ, OMA.S_mo_203962.prefixCount other k ≤ OMA.S_mo_203962.prefixCount color k := by
  intro D
  sorry
