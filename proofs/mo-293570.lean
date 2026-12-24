import OMAStatements.S_mo_293570
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_293570
open scoped TensorProduct

def tri {A I : Type} [Ring A] (g h x : I → A) (i : I) : Bool → Bool → A
  | false, false => g i
  | false, true => x i
  | true, false => 0
  | true, true => h i

def T {A I : Type} [Ring A] [DecidableEq I] (g h x : I → A) (i j : Idx I) : A :=
  if i.1 = j.1 then tri g h x i.1.2 i.2 j.2 else 0

theorem T_rtt {A I : Type} [Ring A] [DecidableEq I] (g h x : I → A) (i j l n : Idx I) :
    T g h x (braid i j).1 l * T g h x (braid i j).2 n =
      T g h x i (braid l n).1 * T g h x j (braid l n).2 := by
  obtain ⟨⟨a, i⟩, b⟩ := i
  obtain ⟨⟨a', j⟩, b'⟩ := j
  obtain ⟨⟨c, l⟩, d⟩ := l
  obtain ⟨⟨c', n⟩, d'⟩ := n
  simp only [T, braid, Prod.mk.injEq]
  by_cases h1 : a' = c <;> by_cases h2 : i = l <;> by_cases h3 : a = c' <;>
    by_cases h4 : j = n <;> simp [h1, h2, h3, h4]

noncomputable def phi (k : Type) {A I : Type} [Field k] [Ring A] [Algebra k A] [DecidableEq I]
    (g h x : I → A) : RingQuot (rtt k I) →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun p : Idx I × Idx I => T g h x p.1 p.2), by
    rintro p q ⟨i, j, l, n, rfl, rfl⟩
    simpa using T_rtt g h x i j l n⟩

theorem phi_entry (k : Type) {A I : Type} [Field k] [Ring A] [Algebra k A] [DecidableEq I]
    (g h x : I → A) (i j : Idx I) : phi k g h x (entry k i j) = T g h x i j := by
  simp [phi, entry]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_293570 in
theorem OMA.solution : type_of% @OMA.S_mo_293570.main := by
  intro k A I _ _ _ _ _ g h x hg hh hx hgen
  refine ⟨fun i j => rfl, fun t => rfl, phi k g h x, ?_, ?_⟩
  · rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨entry k ((false, i), false) ((false, i), false), by simp [phi_entry, T, tri]⟩
    · exact ⟨entry k ((false, i), true) ((false, i), true), by simp [phi_entry, T, tri]⟩
    · exact ⟨entry k ((false, i), false) ((false, i), true), by simp [phi_entry, T, tri]⟩
  · intro i j
    simp only [phi_entry]
    obtain ⟨u, b⟩ := i
    obtain ⟨v, d⟩ := j
    constructor
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · by_cases e : u = v
        · subst e
          cases b <;> cases d <;> simp [T, tri, hg, hh, hx, add_comm]
        · simp [T, e]
      · intro w _ hw
        simp [T, Ne.symm hw]
      · simp
    · by_cases e : u = v
      · subst e
        cases b <;> cases d <;> simp [T, tri, hg, hh, hx]
      · simp [T, e]
