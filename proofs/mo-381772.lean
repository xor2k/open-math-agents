import OMAStatements.S_mo_381772

open OMA.S_mo_381772

theorem OMA.solution : type_of% @OMA.S_mo_381772.main := by
  let x : R := MvPolynomial.X 0
  let y : R := MvPolynomial.X 1
  let p := x^3 - 2*x*y
  let q := x^4 - 3*x^2*y + y^2
  change x^4 - 2*y^2 ∈ Ideal.span ({p,q} : Set R)
  have hp : p ∈ Ideal.span ({p,q} : Set R) := Ideal.subset_span (by simp)
  have hq : q ∈ Ideal.span ({p,q} : Set R) := Ideal.subset_span (by simp)
  have h : x^4 - 2*y^2 = (3*x)*p - 2*q := by
    dsimp only [p, q]
    ring
  rw [h]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ (3*x) hp) (Ideal.mul_mem_left _ 2 hq)
