import OMAStatements.S_mo_352727

namespace OMA.P_mo_352727

open OMA.S_mo_352727 Set Module
open scoped Matrix InnerProductSpace

-- adapted from `MatrixContraction.test` in proofs/mo-427859.lean
private theorem dotProduct_conjTranspose_mulVec {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℂ)
    (x : Fin k → ℂ) (y : Fin l → ℂ) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- In opposite graph charts, orthogonal complementation is negative conjugate transpose. -/
private theorem perp_graphChart {n k l : ℕ} (h : k + l = n)
    (e : Fin k ⊕ Fin l ≃ Fin n) (A : Matrix (Fin l) (Fin k) ℂ) :
    perp h (graphChart e A) = graphChart ((Equiv.sumComm _ _).trans e) (-Aᴴ) := by
  apply Subtype.ext
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · change (graphMap ((Equiv.sumComm _ _).trans e) (-Aᴴ)).range ≤ (graphMap e A).rangeᗮ
    rintro _ ⟨y, rfl⟩
    apply (Submodule.mem_orthogonal _ _).2
    rintro _ ⟨x, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    calc
      _ = star x ⬝ᵥ ((-Aᴴ) *ᵥ y) + star (A *ᵥ x) ⬝ᵥ y := by
        unfold dotProduct
        rw [← e.sum_comp, Fintype.sum_sum_type]
        simp [graphMap, mul_comm]
      _ = 0 := by
        rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_conjTranspose_mulVec, neg_add_cancel]
  · exact le_of_eq ((perp h (graphChart e A)).2.trans
      (graphChart ((Equiv.sumComm _ _).trans e) (-Aᴴ)).2.symm)

private noncomputable def perpEquiv {n k l : ℕ} (h : k + l = n) : Grass n k ≃ Grass n l where
  toFun := perp h
  invFun := perp ((Nat.add_comm l k).trans h)
  left_inv V := Subtype.ext V.1.orthogonal_orthogonal
  right_inv V := Subtype.ext V.1.orthogonal_orthogonal

private noncomputable def oppositePolynomial {k l : ℕ} :
    MvPolynomial (Fin k × Fin l) ℂ →+* MvPolynomial (Fin l × Fin k) ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (starRingEnd ℂ))
    (fun ij => -MvPolynomial.X ij.swap)

/-- Conjugating the coefficients and substituting the negative transposed variables
gives the conjugate of the original evaluation at the negative conjugate transpose. -/
private theorem star_eval_conjTranspose {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℂ)
    (p : MvPolynomial (Fin k × Fin l) ℂ) :
    star (MvPolynomial.eval (fun ij => (-Aᴴ) ij.1 ij.2) p) =
      MvPolynomial.eval (fun ij => A ij.1 ij.2) (oppositePolynomial p) := by
  let ev := MvPolynomial.eval (fun ij : Fin l × Fin k => A ij.1 ij.2)
  change starRingEnd ℂ (MvPolynomial.eval₂ (RingHom.id ℂ)
      (fun ij => (-Aᴴ) ij.1 ij.2) p) =
    ev (MvPolynomial.eval₂ (MvPolynomial.C.comp (starRingEnd ℂ))
      (fun ij => -MvPolynomial.X ij.swap) p)
  rw [MvPolynomial.hom_eval₂, MvPolynomial.eval₂_comp_left ev, RingHom.comp_id]
  have hC : ev.comp (MvPolynomial.C.comp (starRingEnd ℂ)) = starRingEnd ℂ := by
    ext c
    simp [ev]
  rw [hC]
  congr 1
  funext ij
  simp only [ev, Function.comp_apply, Matrix.neg_apply, Matrix.conjTranspose_apply,
    starRingEnd_apply, star_star, map_neg, MvPolynomial.eval_X, Prod.swap]

private theorem chartClosed_preimage_perp {n k l : ℕ} (h : k + l = n)
    {Z : Set (Grass n l)} (hZ : chartClosed (l := k) Z) :
    chartClosed (l := l) (perp h ⁻¹' Z) := by
  intro e
  obtain ⟨equations, heq⟩ := hZ ((Equiv.sumComm _ _).trans e)
  refine ⟨oppositePolynomial '' equations, fun A => ?_⟩
  rw [mem_preimage, perp_graphChart, heq, forall_mem_image]
  simp only [← star_eval_conjTranspose, star_eq_zero]

end OMA.P_mo_352727

open OMA.P_mo_352727 OMA.S_mo_352727 Set in
theorem OMA.solution : type_of% @OMA.S_mo_352727.main := by
  intro n k l h U hU
  obtain ⟨hopen, hdense⟩ := hU
  let e := perpEquiv h
  change chartOpenDense (l := k) (e '' U)
  constructor
  · rw [e.image_eq_preimage_symm, ← preimage_compl]
    exact chartClosed_preimage_perp ((Nat.add_comm l k).trans h) hopen
  · intro Z hZ hsub
    have hpre : U ⊆ e ⁻¹' Z := fun V hV => hsub ⟨V, hV, rfl⟩
    have hall := hdense _ (chartClosed_preimage_perp h hZ) hpre
    change e ⁻¹' Z = univ at hall
    rw [preimage_eq_univ_iff, e.surjective.range_eq] at hall
    exact eq_univ_of_univ_subset hall
