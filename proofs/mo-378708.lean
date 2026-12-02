import OMAStatements.S_mo_378708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  have h : ∑ v ∈ s, (α * v.1 + β * v.2) = ∑ v ∈ s, (-(α * v.1 + β * v.2)) := by
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [hs] at hv ⊢
      simp only [Prod.fst_neg, Prod.snd_neg]
      linarith [hv]
    · intro v hv
      rw [hs] at hv ⊢
      simp only [Prod.fst_neg, Prod.snd_neg]
      linarith [hv]
    · intro v _; simp
    · intro v _; simp
    · intro v _; simp; ring
  rw [Finset.sum_neg_distrib] at h
  linarith
