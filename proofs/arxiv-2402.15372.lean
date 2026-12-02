import OMAStatements.S_arxiv_2402_15372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u _ hd
  have hm : (0:ℤ) < (n:ℤ) + d + 1 := by positivity
  unfold OMA.S_arxiv_2402_15372.cliqueWeight
  constructor
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    exact Int.ediv_eq_zero_of_lt (h i).1 (by linarith [(h i).2])
  · intro h
    by_contra hc
    obtain ⟨i, hi⟩ : ∃ i, ¬ (0 ≤ u i ∧ u i ≤ (n:ℤ) + d) := by
      by_contra h'; push Not at h'
      exact hc fun i => ⟨(h' i).1, (h' i).2⟩
    rw [not_and_or, not_le, not_le] at hi
    rcases hi with hi | hi
    · have h1 : ∑ j, u j / ((n:ℤ)+d+1) < ∑ j : Fin n, (0:ℤ) := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, Int.ediv_neg_of_neg_of_pos hi hm⟩
        have := Int.ediv_lt_of_lt_mul (a := u j) (c := (n:ℤ)+d+1) (b := 1) hm (by linarith [hd j i])
        omega
      simp at h1; omega
    · have h1 : ∑ j : Fin n, (0:ℤ) < ∑ j, u j / ((n:ℤ)+d+1) := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
        · exact Int.ediv_nonneg (by linarith [hd i j]) hm.le
        · have : (1:ℤ) ≤ u i / ((n:ℤ)+d+1) := Int.le_ediv_of_mul_le hm (by linarith)
          omega
      simp at h1; omega
