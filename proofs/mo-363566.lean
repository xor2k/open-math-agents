import OMAStatements.S_mo_363566

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_363566.main := by
  intro E _ _ _ A B
  rw [A.convex.convexHull_eq, B.convex.convexHull_eq]
  -- Nonnegativity of a continuous linear functional extends to the closure.
  -- adapted from `hs` in proofs/mo-212334.lean
  have dual_closure (p : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) [p.IsContPerfPair] (C : PointedCone ℝ E) :
      ProperCone.dual p (closure (C : Set E)) = ProperCone.dual p (C : Set E) := by
    apply le_antisymm (ProperCone.dual_le_dual subset_closure)
    intro y hy
    rw [ProperCone.mem_dual] at hy ⊢
    exact closure_minimal (fun _ hx => hy hx)
      (isClosed_le continuous_const (p.flip.continuous_of_isContPerfPair (x := y)))
  have bipolar (p : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) [p.IsContPerfPair] (C : PointedCone ℝ E) :
      (ProperCone.dual p.flip (ProperCone.dual p (C : Set E) : Set E) : Set E) =
        closure (C : Set E) := by
    let K : ProperCone ℝ E := Submodule.closure C
    change _ = (K : Set E)
    have hK : ProperCone.dual p (K : Set E) = ProperCone.dual p (C : Set E) := dual_closure p C
    rw [← hK]
    exact congrArg (fun D : ProperCone ℝ E => (D : Set E)) (ProperCone.dual_flip_dual p K)
  constructor
  · intro h
    constructor
    · rw [h]
      exact (ProperCone.dual (innerₗ E).flip (B : Set E)).isClosed
    · rw [h]
      exact (bipolar (innerₗ E).flip B).symm
  · rintro ⟨hclosed, hdual⟩
    have h := congrArg (fun s : Set E => (ProperCone.dual (innerₗ E).flip s : Set E)) hdual
    simpa only [dual_closure, bipolar, hclosed.closure_eq] using h.symm
