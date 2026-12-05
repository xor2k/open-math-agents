import OMAStatements.S_wp_what_is_the_smallest_skewes_s_number
open OMA.S_wp_what_is_the_smallest_skewes_s_number

theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_smallest_skewes_s_number.main := by
  let s : Set ℕ := {x | (Nat.primeCounting x : ℝ) > li (x : ℝ)}
  have h₂ : (2 : ℕ) ∈ s := by
    change li (2 : ℝ) < (Nat.primeCounting 2 : ℝ)
    have h : Nat.primeCounting 2 = 1 := by decide
    simp [li, h]
  change (∀ y < sInf s, (Nat.primeCounting y : ℝ) ≤ li (y : ℝ)) ∧
    (Nat.primeCounting (sInf s) : ℝ) > li ((sInf s : ℕ) : ℝ)
  constructor
  · intro y hy
    apply le_of_not_gt
    intro h
    exact (not_le_of_gt hy) (Nat.sInf_le (show y ∈ s from h))
  · exact Nat.sInf_mem ⟨2, h₂⟩
