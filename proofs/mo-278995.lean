import OMAStatements.S_mo_278995

/-- The curvature identity gives the complex on the curvature kernel, as observed
by Peter Michor on MathOverflow 278995, and characterizes its maximality. -/
theorem OMA.solution : type_of% @OMA.S_mo_278995.main := by
  intro K _ V _ _ d curv hcurv
  have mem_ker_iff (k : ℕ) (x : V k) :
      x ∈ LinearMap.ker (curv k) ↔ d (k + 1) (d k x) = 0 := by
    rw [LinearMap.mem_ker, hcurv k, LinearMap.comp_apply]
  refine ⟨?_, fun k x hx => (mem_ker_iff k x).mp hx, ?_⟩
  · intro k x hx
    apply (mem_ker_iff (k + 1) (d k x)).mpr
    rw [(mem_ker_iff k x).mp hx, map_zero]
  · intro S _ hSquare k x hx
    exact (mem_ker_iff k x).mpr (hSquare k x hx)
