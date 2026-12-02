import OMAStatements.S_arxiv_1903_03998
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  unfold OMA.S_arxiv_1903_03998.llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hs : ∀ e' ∈ strict, c e'.1 < c e'.2
  · by_cases hc : c e.1 < c e.2
    · have h_all : ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact hc
        · exact hs e' he'
      have h_filt : (insert e ordinary).filter (fun e' ↦ c e'.1 < c e'.2) =
          insert e (ordinary.filter (fun e' ↦ c e'.1 < c e'.2)) := by
        rw [Finset.filter_insert, if_pos hc]
      have h_not_mem : e ∉ ordinary.filter (fun e' ↦ c e'.1 < c e'.2) := by
        simp [he]
      rw [if_pos hs, if_pos hs, if_pos h_all, h_filt, Finset.card_insert_of_notMem h_not_mem]
      ring
    · have h_not_all : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := fun h ↦
        hc (h e (Finset.mem_insert_self e strict))
      have h_filt : (insert e ordinary).filter (fun e' ↦ c e'.1 < c e'.2) =
          ordinary.filter (fun e' ↦ c e'.1 < c e'.2) := by
        rw [Finset.filter_insert, if_neg hc]
      rw [if_pos hs, if_pos hs, if_neg h_not_all, h_filt]
      ring
  · have h_not_all : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := fun h ↦
      hs fun e' he' ↦ h e' (Finset.mem_insert_of_mem he')
    rw [if_neg hs, if_neg hs, if_neg h_not_all]
    ring
