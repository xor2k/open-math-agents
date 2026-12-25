import OMAStatements.S_mo_72684

open OMA.S_mo_72684

theorem OMA.solution : type_of% @OMA.S_mo_72684.main := by
  intro f g s hs he
  constructor
  · rintro ⟨x, hx⟩
    have h := he x
    simp [hx] at h
    linarith [hs x]
  · intro x
    have h : (∑ i, g x i * f x i) ≤ -1 := by linarith [he x, hs x]
    exact le_trans (by nlinarith : 1 ≤ (∑ i, g x i * f x i) ^ 2)
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (g x) (f x))
