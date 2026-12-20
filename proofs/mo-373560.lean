import OMAStatements.S_mo_373560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373560.main := by
  intro k _ r a d ha h0 hs
  have hdim : ∀ m, Module.finrank k (OMA.S_mo_373560.FreeTerm k m) = m + m := by
    intro m; simp [OMA.S_mo_373560.FreeTerm, Module.finrank_prod]
  have hA : Odd (Module.finrank k (LinearMap.ker a)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker a
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, hdim, Module.finrank_self] at h1
    exact ⟨r 0 - 1, by omega⟩
  have key : ∀ n, Odd (Module.finrank k (LinearMap.ker (d n))) := by
    intro n
    induction n with
    | zero =>
      have h1 := LinearMap.finrank_range_add_finrank_ker (d 0)
      rw [h0, hdim] at h1
      obtain ⟨t, ht⟩ := hA
      rw [ht] at h1
      exact ⟨r (0+1) - t - 1, by omega⟩
    | succ n ih =>
      have h1 := LinearMap.finrank_range_add_finrank_ker (d (n+1))
      rw [hs n, hdim] at h1
      obtain ⟨t, ht⟩ := ih
      rw [ht] at h1
      exact ⟨r (n+1+1) - t - 1, by omega⟩
  refine ⟨fun hi => ?_, fun n hi => ?_⟩
  · rw [← LinearMap.ker_eq_bot] at hi
    rw [hi, finrank_bot] at hA
    simp at hA
  · have hk := key n
    rw [← LinearMap.ker_eq_bot] at hi
    rw [hi, finrank_bot] at hk
    simp at hk
