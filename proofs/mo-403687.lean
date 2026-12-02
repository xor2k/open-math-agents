import OMAStatements.S_mo_403687

/-- The isomorphism of the two lines sending one generator to the other extends
to an automorphism of the ambient space. -/
-- adapted from `exists_linearEquiv_apply_eq` in proofs/Kaplansky.direct_finiteness_conjecture.lean
theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  let ex := LinearEquiv.toSpanNonzeroSingleton K V x hx
  let ey := LinearEquiv.toSpanNonzeroSingleton K V y hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (ex.symm.trans ey)
  refine ⟨g, ?_⟩
  have h := (hg (ex 1)).symm
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  simpa [ex, ey] using h
