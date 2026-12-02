import OMAStatements.S_mo_368023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hc : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  refine ⟨fun a b c => if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1, ?_, ?_, ?_⟩
  · intro a b c x
    rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;> rcases hc c with rfl | rfl <;>
      rcases hc x with rfl | rfl <;> simp [h01, h11]
  · intro a b c
    rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;> rcases hc c with rfl | rfl <;>
      simp [h01, h11]
  · rintro ⟨e, he⟩
    have h1 := he 1 1 1
    have h2 := he 1 0 1
    simp [h01, h11] at h1 h2
    have h3 : e 0 1 = e 1 0 := by
      rw [eq_comm, mul_inv_eq_one] at h2; exact h2
    have h4 : (-1 : ℂˣ) = 1 := by rw [h1, h3]; group
    have := congrArg (fun u : ℂˣ => (u : ℂ)) h4
    norm_num at this
