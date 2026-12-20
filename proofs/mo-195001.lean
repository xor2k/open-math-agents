import OMAStatements.S_mo_195001
import Mathlib

open OMA.S_mo_195001 in
theorem OMA.solution : type_of% @OMA.S_mo_195001.main := by
  intro k hk
  have hc : ∀ n, continuant n = (n : ℤ) + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | n+2 =>
        simp only [continuant]
        rw [ih (n+1) (by omega), ih n (by omega)]
        push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro T _
    have hneg : ∀ t : T, wind k (-t) = (-(wind k t).1, -(wind k t).2) := by
      intro t
      simp only [wind, Prod.mk.injEq]
      constructor
      · abel
      · rw [smul_add, smul_add, smul_neg]; abel
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      constructor
      · rintro (h | h)
        · simp only [wind, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          rw [h1] at h2
          left; exact add_left_cancel h2
        · simp only [wind, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          rw [h1, smul_neg] at h2
          right
          calc s = (-(k • (t+t)) + s) + k • (t+t) := by abel
            _ = -t := by rw [h2]; abel
      · rintro (h | h)
        · left; rw [h]
        · right; rw [h, hneg]
    · intro t
      constructor
      · intro h
        simp only [wind, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have h1' := eq_neg_iff_add_eq_zero.mp h1
        have h2' := eq_neg_iff_add_eq_zero.mp h2
        calc t + t = ((k • (t+t) + t) + (k • (t+t) + t)) - k • ((t+t)+(t+t)) := by
              rw [smul_add k (t+t) (t+t)]; abel
          _ = 0 := by rw [h2', h1', smul_zero]; abel
      · intro h
        have : t = -t := eq_neg_of_add_eq_zero_left h
        conv_lhs => rw [this]
        exact hneg t
    · intro H hH p
      constructor
      · rintro ⟨t, _, h | h⟩
        · exact ⟨t, h⟩
        · exact ⟨-t, by rw [hneg]; exact h⟩
      · rintro ⟨t, rfl⟩
        rcases hH t with h | h
        · exact ⟨t, h, Or.inl rfl⟩
        · refine ⟨-t, h, Or.inr ?_⟩
          rw [hneg]; simp
  · rw [hc]; push_cast; ring
  · rw [hc]; push_cast; omega
