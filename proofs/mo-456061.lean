import OMAStatements.S_mo_456061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456061.main := by
  intro A B _ _ f t h
  have key : ∀ n b, f (OMA.S_mo_456061.liftSum f t n b)
      = b - (OMA.S_mo_456061.err f t)^[n] b := by
    intro n
    induction n with
    | zero => intro b; simp [OMA.S_mo_456061.liftSum]
    | succ n ih =>
      intro b
      rw [OMA.S_mo_456061.liftSum, map_add, ih, Function.iterate_succ_apply]
      have e : OMA.S_mo_456061.err f t b = b - f (t b) := rfl
      generalize (OMA.S_mo_456061.err f t)^[n] (OMA.S_mo_456061.err f t b) = x
      rw [e]
      abel
  refine ⟨fun b => ?_, fun b => ?_, key⟩
  · obtain ⟨n, hn⟩ := h b
    exact ⟨OMA.S_mo_456061.liftSum f t n b, by rw [key, hn, sub_zero]⟩
  · unfold OMA.S_mo_456061.err
    rw [sub_eq_zero]
    exact eq_comm
