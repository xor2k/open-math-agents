import OMAStatements.S_mo_197787

open OMA.S_mo_197787

/-- In Jason Starr's projective-line counterexample from MathOverflow 197787,
the class of z⁻¹ survives in the Čech quotient at k = 3 and t = 4. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) := by
  intro h
  have hquot := h 3 4 (by decide) (by decide)
  have hexponent : ((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) = -2 := by norm_num
  rw [hexponent] at hquot
  let coeff : Overlap →ₗ[ℂ] ℂ := Finsupp.lapply (-1 : ℤ)
  have hker : boundaries (-2) ≤ LinearMap.ker coeff := by
    unfold boundaries
    apply Submodule.span_le.mpr
    intro f hf
    change f ∈ LinearMap.ker coeff
    apply LinearMap.mem_ker.mpr
    change f (-1) = 0
    rw [Set.mem_union] at hf
    rcases hf with ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      exact Finsupp.single_eq_of_ne (by omega)
  let monomial : Overlap := Finsupp.single (-1) 1
  have hzero : (Submodule.Quotient.mk monomial : Overlap ⧸ boundaries (-2)) = 0 :=
    hquot.elim _ _
  have hmem : monomial ∈ boundaries (-2) :=
    (Submodule.Quotient.mk_eq_zero (boundaries (-2))).mp hzero
  have hcoeff : coeff monomial = 0 := LinearMap.mem_ker.mp (hker hmem)
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa only [coeff, monomial, Finsupp.lapply_apply,
    Finsupp.single_eq_same] using hcoeff)
