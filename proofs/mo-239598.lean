import OMAStatements.S_mo_239598
import Mathlib

open OMA.S_mo_239598

private lemma aeval_isHomogeneous {R : Type*} [CommRing R] {k d m : ℕ}
    (F : MvPolynomial (Fin m) R) (hF : F.IsHomogeneous k)
    (u : Fin m → MvPolynomial (Fin 2) R) (hu : ∀ i, (u i).IsHomogeneous d) :
    (MvPolynomial.aeval u F).IsHomogeneous (k * d) := by
  rw [F.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ ?_
  intro e he
  have hdeg : e.sum (fun _ n => n) = k := by
    have h := hF (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  have hmon : MvPolynomial.aeval u (MvPolynomial.monomial e (MvPolynomial.coeff e F)) =
      MvPolynomial.C (MvPolynomial.coeff e F) * e.prod (fun i n => u i ^ n) := by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [hmon]
  have hprod : (e.prod (fun i n => u i ^ n)).IsHomogeneous (e.sum (fun _ n => d * n)) := by
    unfold Finsupp.prod Finsupp.sum
    induction e.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin 2) R
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact ((hu a).pow (e a)).mul ih
  have hsum_eq : e.sum (fun _ n => d * n) = k * d := by
    unfold Finsupp.sum at hdeg ⊢
    rw [← Finset.mul_sum, hdeg, mul_comm]
  rw [hsum_eq] at hprod
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (MvPolynomial.coeff e F)).mul hprod

theorem OMA.solution : type_of% @OMA.S_mo_239598.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m d; unfold virDimHyp dimM0 rkObs; exact ⟨by ring, by omega⟩
  · intro d; exact ⟨by unfold dimM0; ring, rfl, by unfold virDimHyp dimM0 rkObs; ring⟩
  · exact ⟨by norm_num, by decide, by unfold dimM0; norm_num, by unfold rkObs; norm_num⟩
  · intro R _ k d m F hF u hu; exact aeval_isHomogeneous F hF u hu
  · intro R _
    have hF : (fermatQuintic R).IsHomogeneous 5 := by
      unfold fermatQuintic
      refine MvPolynomial.IsHomogeneous.sum _ _ _ ?_
      intro i _
      simpa using (MvPolynomial.isHomogeneous_X R i).pow 5
    exact ⟨hF, fun u d hu => aeval_isHomogeneous (fermatQuintic R) hF u hu⟩
