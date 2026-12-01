import OMAStatements.S_mo_429289

open scoped Matrix
open Polynomial OMA.S_mo_429289

/-- Cramer's rule for division in a finite free ring over the integers. -/
private theorem dvd_iff_det_dvd_adjugate_mulVec {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing S] (b : Module.Basis ι ℤ S) (x y : S)
    (hx : (Algebra.leftMulMatrix b x).det ≠ 0) :
    x ∣ y ↔ ∀ i, (Algebra.leftMulMatrix b x).det ∣
      ((Algebra.leftMulMatrix b x).adjugate *ᵥ b.repr y) i := by
  let A := Algebra.leftMulMatrix b x
  change x ∣ y ↔ ∀ i, A.det ∣ (A.adjugate *ᵥ b.repr y) i
  constructor
  · rintro ⟨z, rfl⟩
    rw [← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    exact fun i ↦ ⟨b.repr z i, rfl⟩
  · intro h
    choose v hv using h
    let z := b.equivFun.symm v
    have hz : (b.repr z : ι → ℤ) = v := by
      simpa only [b.equivFun_apply] using b.equivFun.apply_symm_apply v
    have hscaled : A.adjugate *ᵥ b.repr y = A.det • (b.repr z : ι → ℤ) := by
      rw [hz]
      exact funext hv
    have hmul := congrArg (fun w : ι → ℤ ↦ A *ᵥ w) hscaled
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Algebra.leftMulMatrix_mulVec_repr] at hmul
    refine ⟨z, b.equivFun.injective ?_⟩
    simp only [b.equivFun_apply]
    funext i
    exact mul_left_cancel₀ hx (congrFun hmul i)

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp b P Q
  have : IsDomain (CycloInt n) := AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hn).prime
  have hnormp : Algebra.norm ℤ p ≠ 0 := (Algebra.norm_ne_zero_iff_of_basis b).2 hp
  have hdetp : P.det ≠ 0 := by
    simpa only [Algebra.norm_eq_matrix_det b] using hnormp
  have hdvd : p ∣ q ↔ (∀ i, P.det ∣ (P.adjugate *ᵥ b.repr q) i) :=
    dvd_iff_det_dvd_adjugate_mulVec b p q hdetp
  rw [← hdvd]
  change Associated p q ↔ p ∣ q ∧ (Algebra.leftMulMatrix b q).det.natAbs =
    (Algebra.leftMulMatrix b p).det.natAbs
  simp only [← Algebra.norm_eq_matrix_det]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨↑u, rfl⟩, ?_⟩
    rw [map_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ)),
      mul_one]
  · rintro ⟨⟨u, rfl⟩, hu⟩
    rw [map_mul, Int.natAbs_mul] at hu
    have habs : (Algebra.norm ℤ p).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnormp
    have hnormu : IsUnit (Algebra.norm ℤ u) :=
      Int.isUnit_iff_natAbs_eq.mpr (mul_left_cancel₀ habs (hu.trans (mul_one _).symm))
    have hdetu : IsUnit (Algebra.leftMulMatrix b u).det := by
      rwa [← Algebra.norm_eq_matrix_det]
    -- A unit determinant makes the congruence test for division of 1 automatic.
    have hunit : IsUnit u := isUnit_iff_dvd_one.mpr <|
      (dvd_iff_det_dvd_adjugate_mulVec b u 1 hdetu.ne_zero).mpr (fun _ ↦ hdetu.dvd)
    exact associated_mul_unit_right p u hunit
