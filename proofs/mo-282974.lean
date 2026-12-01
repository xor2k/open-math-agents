import OMAStatements.S_mo_282974

open OMA.S_mo_282974

theorem OMA.solution : type_of% @OMA.S_mo_282974.main := by
  intro c hc
  -- The empty projective subscheme has Hilbert polynomial zero.
  have hilbertZero : Hilbert 0 := by
    refine ⟨0, ⊤, fun _ _ _ => Submodule.mem_top, 0, ?_⟩
    intro n _
    rw [Polynomial.eval_zero, Module.finrank_eq_zero_of_subsingleton, Nat.cast_zero]
  let zeroPoly : G := ⟨0, Subsemigroup.subset_closure hilbertZero⟩
  have zeroPoly_mul (x : G) : zeroPoly * x = zeroPoly := by
    apply Subtype.ext
    change (0 : Polynomial ℚ) * x.val = 0
    exact zero_mul _
  refine ⟨c zeroPoly, fun x y => ?_⟩
  have h := hc zeroPoly x y
  rw [zeroPoly_mul] at h
  exact eq_sub_of_add_eq h.symm
