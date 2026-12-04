import OMAStatements.S_oeis_a259934

open OMA.S_oeis_a259934

theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a _ hrec k hap
  have h₁ := hrec (k + 1) (by omega)
  have h₂ := hrec (k + 2) (by omega)
  rw [show k + 1 - 1 = k by omega] at h₁
  rw [show k + 2 - 1 = k + 1 by omega] at h₂
  have hnext : a (k + 1) + d (a (k + 1)) = a (k + 2) := by omega
  rw [hnext]
  omega
