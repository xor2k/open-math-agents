import OMAStatements.S_mo_137626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_137626.main := by
  intro I _ _ g w hg hw
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (∑ i, if i ≤ g b i then w b i else 0) = ∑ i, if g b i ≤ i then w b i else 0 := by
    rw [← Equiv.sum_comp (g b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg, hw]
  have h2 : ((∑ i, w b i) + ∑ i, if g b i = i then w b i else 0) =
      (∑ i, if i ≤ g b i then w b i else 0) + ∑ i, if g b i ≤ i then w b i else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (g b i) i with h | h | h
    · simp [h.ne, h.le, not_le.mpr h]
    · simp [h]
    · simp [h.ne', h.le, not_le.mpr h]
  rw [h2, ← h1]
  ring
