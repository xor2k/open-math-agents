import OMAStatements.S_mo_475391
import Mathlib


namespace OMA.P_mo_475391
open OMA.S_mo_475391

theorem key {α : Type} [LinearOrder α] : ∀ (l1 l2 : List α), l1.Perm l2 →
    l2.Pairwise (· ≥ ·) → l1 ≤ l2
  | [], [], _, _ => le_rfl
  | [], b :: t2, _, _ => le_of_lt List.Lex.nil
  | a :: t1, [], h, _ => absurd h.length_eq (by simp)
  | a :: t1, b :: t2, h, hs => by
    have hab : a ≤ b := by
      have ha : a ∈ b :: t2 := h.subset List.mem_cons_self
      rcases List.mem_cons.mp ha with h1 | h1
      · exact h1.le
      · exact (List.pairwise_cons.mp hs).1 a h1
    rcases lt_or_eq_of_le hab with hlt | heq
    · exact le_of_lt (List.Lex.rel hlt)
    · subst heq
      exact List.cons_le_cons a (key t1 t2 h.cons_inv (List.pairwise_cons.mp hs).2)

theorem best_ge {m n : ℕ} (A : Incidence m n) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)) :
    matrixWord A ρ σ ≤ bestForColumns A σ := by
  unfold bestForColumns matrixWord descendingRows
  apply key
  · exact (Equiv.Perm.ofFn_comp_perm ρ _).trans (Equiv.Perm.ofFn_comp_perm _ _).symm
  · apply List.SortedGE.pairwise
    rw [List.sortedGE_ofFn_iff]
    have := Tuple.monotone_sort (fun i => OrderDual.toDual (rowWord A σ i))
    exact monotone_toDual_comp_iff.mp this

end OMA.P_mo_475391

open OMA.S_mo_475391 OMA.P_mo_475391 in
theorem OMA.solution : type_of% @OMA.S_mo_475391.main := by
  intro m n A
  refine ⟨fun ρ σ => (best_ge A ρ σ).trans ?_, ?_⟩
  · unfold largest
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  · have := Finset.max'_mem (Finset.univ.image (bestForColumns A))
      (Finset.univ_nonempty.image (bestForColumns A))
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp this
    exact ⟨descendingRows A σ, σ, by unfold largest; rw [← hσ]; rfl⟩
