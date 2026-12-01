import OMAStatements.S_mo_151399

open MvPolynomial OMA.S_mo_151399

theorem OMA.solution : type_of% @OMA.S_mo_151399.main := by
  classical
  intro n r
  have degree_eq (H : Finset (Finset (Fin n))) :
      (∑ e ∈ H, incidence e) = Finsupp.equivFunOnFinite.symm (fun _ : Fin n => r) ↔
        ∀ v : Fin n, (H.filter fun e => v ∈ e).card = r := by
    simp only [DFunLike.ext_iff, Finsupp.finsetSum_apply, incidence,
      Finsupp.coe_equivFunOnFinite_symm, ← Finset.card_filter]
  rw [Finset.prod_add_one, coeff_sum]
  simp_rw [← monomial_sum_one, coeff_monomial, degree_eq, ← Finset.card_filter]
