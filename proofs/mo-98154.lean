import OMAStatements.S_mo_98154
import Mathlib

open OMA.S_mo_98154

theorem OMA.solution : type_of% @OMA.S_mo_98154.main := by
  have hneg : ∀ g m : ℕ, 2 ≤ g → 2 ≤ m → omegaDeg g (1 - (m : ℤ)) < 0 := by
    intro g m hg hm
    unfold omegaDeg
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g m hg hm
    refine ⟨hneg g m hg hm, ?_, ?_⟩
    · cases m with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ m => rfl
    · cases m with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ m => rfl
  · intro g m _
    unfold h0Omega h1Omega omegaDeg
    cases m with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp; ring
      | succ m => push_cast; ring
  · intro g hg
    unfold omegaDeg
    omega
  · unfold omegaDeg
    norm_num
  · intro g h1 hg hvan m hm
    exact hvan (m : ℤ) (hneg g m hg hm)
