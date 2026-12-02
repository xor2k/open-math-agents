import OMAStatements.S_mo_446985
import Mathlib

namespace MO446985H
open OMA.S_mo_446985

theorem pmm (ord c : List ℕ) (L : List (List ℕ)) (h0 : c ∈ L)
    (h : L.all (fun s => (next ord s).any (fun x => decide (x ∈ L))) = true) : IsPMM ord c := by
  have key : ∀ t, ∃ s ∈ L, run ord c t = some s := by
    intro t
    induction t with
    | zero => exact ⟨c, h0, rfl⟩
    | succ t ih =>
      obtain ⟨s, hs, hr⟩ := ih
      have := List.all_eq_true.mp h s hs
      cases hn : next ord s with
      | none => simp [hn] at this
      | some x =>
        simp [hn] at this
        exact ⟨x, this, by simp [run, hr, hn]⟩
  intro t
  obtain ⟨s, -, hr⟩ := key t
  simp [hr]

end MO446985H

theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with hM | hM | hM | hM
  · subst hM
    refine ⟨[1, 2], [1, 1], by decide, rfl, MO446985H.pmm _ _ [[1, 1], [0, 2]] (by decide) (by decide)⟩
  · subst hM
    refine ⟨[1, 2, 3, 4], [0, 2, 2, 1], by decide, rfl, MO446985H.pmm _ _ [[0, 2, 2, 1], [0, 0, 3, 2], [1, 1, 0, 3], [0, 2, 0, 3], [0, 0, 1, 4], [1, 1, 2, 1]] (by decide) (by decide)⟩
  · subst hM
    refine ⟨[3, 5, 1, 4, 2, 6], [1, 3, 1, 3, 1, 1], by decide, rfl, MO446985H.pmm _ _ [[1, 3, 1, 3, 1, 1], [1, 3, 0, 4, 1, 1], [2, 4, 0, 0, 2, 2], [3, 4, 0, 0, 0, 3], [0, 5, 1, 1, 0, 3], [0, 5, 0, 2, 0, 3], [1, 0, 1, 3, 1, 4], [1, 0, 0, 4, 1, 4], [2, 1, 0, 0, 2, 5], [3, 1, 0, 0, 0, 6], [0, 2, 1, 1, 0, 6], [0, 2, 0, 2, 0, 6]] (by decide) (by decide)⟩
  · subst hM
    refine ⟨[2, 8, 7, 1, 6, 3, 4, 5], [0, 3, 7, 0, 2, 1, 0, 4], by decide, rfl, MO446985H.pmm _ _ [[0, 3, 7, 0, 2, 1, 0, 4], [1, 4, 0, 1, 3, 2, 1, 5], [1, 4, 0, 0, 4, 2, 1, 5], [2, 5, 1, 1, 5, 2, 1, 0], [2, 5, 1, 0, 6, 2, 1, 0], [0, 6, 2, 0, 6, 2, 1, 0], [1, 7, 3, 0, 0, 3, 2, 1], [2, 7, 3, 0, 0, 0, 3, 2], [0, 8, 4, 0, 0, 0, 3, 2], [1, 1, 5, 1, 1, 1, 4, 3], [1, 1, 5, 0, 2, 1, 4, 3], [2, 2, 6, 0, 2, 1, 0, 4]] (by decide) (by decide)⟩
