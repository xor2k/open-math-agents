import OMAStatements.S_mo_121984
import Mathlib

open OMA.S_mo_121984

theorem OMA.solution : type_of% @OMA.S_mo_121984.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ R _ cls hsc
    have hemp : cls ∅ = 0 := by
      have h := hsc ∅ ∅ (Finset.disjoint_empty_left ∅)
      simp only [Finset.empty_union] at h
      exact add_right_cancel (by rw [← h, zero_add])
    have hie : ∀ A B : Finset α, cls (A ∪ B) + cls (A ∩ B) = cls A + cls B := by
      intro A B
      have h1 : cls (A ∪ B) = cls A + cls (B \ A) := by
        have hd : Disjoint A (B \ A) := Finset.disjoint_sdiff
        have hun : A ∪ (B \ A) = A ∪ B := Finset.union_sdiff_self_eq_union
        rw [← hun]; exact hsc A (B \ A) hd
      have h2 : cls B = cls (A ∩ B) + cls (B \ A) := by
        have hd : Disjoint (A ∩ B) (B \ A) :=
          Finset.disjoint_left.mpr (fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1)
        have hun : (A ∩ B) ∪ (B \ A) = B := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        exact (congrArg cls hun.symm).trans (hsc (A ∩ B) (B \ A) hd)
      rw [h1, h2]; ring
    have hstrat : ∀ (m : ℕ) (S : Fin m → Finset α),
        (∀ i j : Fin m, i ≠ j → Disjoint (S i) (S j)) →
        cls (Finset.univ.biUnion S) = ∑ i : Fin m, cls (S i) := by
      intro m S hdisj
      have hind : ∀ t : Finset (Fin m), cls (t.biUnion S) = ∑ i ∈ t, cls (S i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using hemp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha, ← ih]
          refine hsc (S a) (s.biUnion S) ?_
          rw [Finset.disjoint_biUnion_right]
          intro b hb
          exact hdisj a b (fun heq => ha (heq ▸ hb))
      exact hind Finset.univ
    exact ⟨hemp, hie, hstrat⟩
  · intro α β _ _ R _
    refine ⟨fun A B h => by rw [Finset.card_union_of_disjoint h]; push_cast; rfl,
            fun A B => by rw [Finset.card_product]; push_cast; rfl⟩
  · intro R _ g x q hx
    rw [hx, ← mul_assoc, g.inv_val, one_mul]
