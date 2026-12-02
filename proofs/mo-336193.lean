import OMAStatements.S_mo_336193

open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace OMA.S_mo_336193

section Helpers

private lemma unitaryPart_add_hermitianPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    unitaryPart M + hermitianPart M = M := by
  ext i j
  simp [unitaryPart, hermitianPart]
  ring

private lemma unitaryPart_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (unitaryPart M)ᴴ = -unitaryPart M := by
  ext i j
  simp [unitaryPart]
  ring

private lemma hermitianPart_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (hermitianPart M)ᴴ = hermitianPart M := by
  ext i j
  simp [hermitianPart]
  ring

private lemma matrixCommutator_conjTranspose {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    (matrixCommutator M N)ᴴ = -matrixCommutator (Mᴴ) (Nᴴ) := by
  simp only [matrixCommutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  abel

private lemma matrixCommutator_add_left {n : ℕ} (M₁ M₂ N : Matrix (Fin n) (Fin n) ℂ) :
    matrixCommutator (M₁ + M₂) N = matrixCommutator M₁ N + matrixCommutator M₂ N := by
  simp only [matrixCommutator, add_mul, mul_add]
  abel

private lemma matrixCommutator_add_right {n : ℕ} (M N₁ N₂ : Matrix (Fin n) (Fin n) ℂ) :
    matrixCommutator M (N₁ + N₂) = matrixCommutator M N₁ + matrixCommutator M N₂ := by
  simp only [matrixCommutator, add_mul, mul_add]
  abel

private noncomputable def conjTransposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by
        ext i j
        simp }

private lemma fderivWithin_conjTranspose {d n : ℕ} {U : Set (Coordinates d)}
    (hU : IsOpen U) {f : Coordinates d → Matrix (Fin n) (Fin n) ℂ}
    {x : Coordinates d} (hx : x ∈ U) (hf : DifferentiableWithinAt ℝ f U x)
    (v : Coordinates d) :
    fderivWithin ℝ (fun y => (f y)ᴴ) U x v = (fderivWithin ℝ f U x v)ᴴ := by
  have h1 : HasFDerivWithinAt (fun y => conjTransposeCLM n (f y))
      ((conjTransposeCLM n).comp (fderivWithin ℝ f U x)) U x :=
    (conjTransposeCLM n).hasFDerivWithinAt.comp x hf.hasFDerivWithinAt (Set.mapsTo_univ _ _)
  have h2 := h1.fderivWithin (hU.uniqueDiffWithinAt hx)
  exact congrArg (fun L => L v) h2

end Helpers

end OMA.S_mo_336193

open OMA.S_mo_336193

theorem OMA.solution : type_of% @OMA.S_mo_336193.main := by
  intro d n U hU A hA B φ
  have hB_diff : ∀ i x, x ∈ U → DifferentiableWithinAt ℝ (B i) U x := by
    intro i x hx
    have hAi : DifferentiableWithinAt ℝ (A i) U x :=
      (hA i |>.differentiableOn (by simp)) x hx
    have hAiH : DifferentiableWithinAt ℝ (fun y => (A i y)ᴴ) U x :=
      (conjTransposeCLM n).differentiableAt.comp_differentiableWithinAt x hAi
    exact (hAi.sub hAiH).const_smul (1 / 2 : ℝ)
  have hφ_diff : ∀ i x, x ∈ U → DifferentiableWithinAt ℝ (φ i) U x := by
    intro i x hx
    have hAi : DifferentiableWithinAt ℝ (A i) U x :=
      (hA i |>.differentiableOn (by simp)) x hx
    have hAiH : DifferentiableWithinAt ℝ (fun y => (A i y)ᴴ) U x :=
      (conjTransposeCLM n).differentiableAt.comp_differentiableWithinAt x hAi
    exact (hAi.add hAiH).const_smul (1 / 2 : ℝ)
  have h_split : ∀ x ∈ U, ∀ i j,
      curvature U A x i j =
        (curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
          covariantExteriorDerivative U B φ x i j := by
    intro x hx i j
    have hA_eq : ∀ k, A k = fun y => B k y + φ k y := by
      intro k
      ext y r c
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M r c)
        (unitaryPart_add_hermitianPart (A k y)).symm
    have hd_split : exteriorDerivative U A x i j =
        exteriorDerivative U B x i j + exteriorDerivative U φ x i j := by
      simp only [exteriorDerivative]
      have h1 : fderivWithin ℝ (A j) U x =
          fderivWithin ℝ (B j) U x + fderivWithin ℝ (φ j) U x := by
        rw [hA_eq j]
        exact fderivWithin_add (hU.uniqueDiffWithinAt hx) (hB_diff j x hx) (hφ_diff j x hx)
      have h2 : fderivWithin ℝ (A i) U x =
          fderivWithin ℝ (B i) U x + fderivWithin ℝ (φ i) U x := by
        rw [hA_eq i]
        exact fderivWithin_add (hU.uniqueDiffWithinAt hx) (hB_diff i x hx) (hφ_diff i x hx)
      rw [h1, h2]
      simp only [add_apply]
      abel
    have hc_split : matrixCommutator (A i x) (A j x) =
        matrixCommutator (B i x) (B j x) + matrixCommutator (B i x) (φ j x) +
          matrixCommutator (φ i x) (B j x) + matrixCommutator (φ i x) (φ j x) := by
      have hi : A i x = B i x + φ i x := (unitaryPart_add_hermitianPart (A i x)).symm
      have hj : A j x = B j x + φ j x := (unitaryPart_add_hermitianPart (A j x)).symm
      rw [hi, hj, matrixCommutator_add_left, matrixCommutator_add_right, matrixCommutator_add_right]
      abel
    simp only [curvature, covariantExteriorDerivative, hd_split, hc_split]
    abel
  have h_skew : ∀ x ∈ U, ∀ i j,
      (curvature U B x i j + matrixCommutator (φ i x) (φ j x))ᴴ =
        -(curvature U B x i j + matrixCommutator (φ i x) (φ j x)) := by
    intro x hx i j
    have hB_skew : ∀ k y, (B k y)ᴴ = -B k y := fun k y => unitaryPart_conjTranspose (A k y)
    have hφ_herm : ∀ k y, (φ k y)ᴴ = φ k y := fun k y => hermitianPart_conjTranspose (A k y)
    have hdB : (exteriorDerivative U B x i j)ᴴ = -exteriorDerivative U B x i j := by
      simp only [exteriorDerivative, Matrix.conjTranspose_sub]
      have h1 : (fderivWithin ℝ (B j) U x (Pi.single i 1))ᴴ =
          -fderivWithin ℝ (B j) U x (Pi.single i 1) := by
        rw [← fderivWithin_conjTranspose hU hx (hB_diff j x hx)]
        have : (fun y => (B j y)ᴴ) = fun y => -B j y := funext (hB_skew j)
        have hneg := (hB_diff j x hx).hasFDerivWithinAt.neg.fderivWithin (hU.uniqueDiffWithinAt hx)
        change fderivWithin ℝ (fun y => -B j y) U x = -fderivWithin ℝ (B j) U x at hneg
        rw [this, hneg]
        simp
      have h2 : (fderivWithin ℝ (B i) U x (Pi.single j 1))ᴴ =
          -fderivWithin ℝ (B i) U x (Pi.single j 1) := by
        rw [← fderivWithin_conjTranspose hU hx (hB_diff i x hx)]
        have : (fun y => (B i y)ᴴ) = fun y => -B i y := funext (hB_skew i)
        have hneg := (hB_diff i x hx).hasFDerivWithinAt.neg.fderivWithin (hU.uniqueDiffWithinAt hx)
        change fderivWithin ℝ (fun y => -B i y) U x = -fderivWithin ℝ (B i) U x at hneg
        rw [this, hneg]
        simp
      rw [h1, h2]
      abel
    have hcB : (matrixCommutator (B i x) (B j x))ᴴ = -matrixCommutator (B i x) (B j x) := by
      rw [matrixCommutator_conjTranspose, hB_skew i x, hB_skew j x]
      simp [matrixCommutator]
    have hcφ : (matrixCommutator (φ i x) (φ j x))ᴴ = -matrixCommutator (φ i x) (φ j x) := by
      rw [matrixCommutator_conjTranspose, hφ_herm i x, hφ_herm j x]
    simp only [curvature, Matrix.conjTranspose_add, hdB, hcB, hcφ]
    abel
  have h_herm : ∀ x ∈ U, ∀ i j,
      (covariantExteriorDerivative U B φ x i j)ᴴ = covariantExteriorDerivative U B φ x i j := by
    intro x hx i j
    have hB_skew : ∀ k y, (B k y)ᴴ = -B k y := fun k y => unitaryPart_conjTranspose (A k y)
    have hφ_herm : ∀ k y, (φ k y)ᴴ = φ k y := fun k y => hermitianPart_conjTranspose (A k y)
    have hdφ : (exteriorDerivative U φ x i j)ᴴ = exteriorDerivative U φ x i j := by
      simp only [exteriorDerivative, Matrix.conjTranspose_sub]
      have h1 : (fderivWithin ℝ (φ j) U x (Pi.single i 1))ᴴ =
          fderivWithin ℝ (φ j) U x (Pi.single i 1) := by
        rw [← fderivWithin_conjTranspose hU hx (hφ_diff j x hx)]
        have : (fun y => (φ j y)ᴴ) = φ j := funext (hφ_herm j)
        rw [this]
      have h2 : (fderivWithin ℝ (φ i) U x (Pi.single j 1))ᴴ =
          fderivWithin ℝ (φ i) U x (Pi.single j 1) := by
        rw [← fderivWithin_conjTranspose hU hx (hφ_diff i x hx)]
        have : (fun y => (φ i y)ᴴ) = φ i := funext (hφ_herm i)
        rw [this]
      rw [h1, h2]
    have hc1 : (matrixCommutator (B i x) (φ j x))ᴴ = matrixCommutator (B i x) (φ j x) := by
      rw [matrixCommutator_conjTranspose, hB_skew i x, hφ_herm j x]
      simp [matrixCommutator]
      abel
    have hc2 : (matrixCommutator (φ i x) (B j x))ᴴ = matrixCommutator (φ i x) (B j x) := by
      rw [matrixCommutator_conjTranspose, hφ_herm i x, hB_skew j x]
      simp [matrixCommutator]
      abel
    simp only [covariantExteriorDerivative, Matrix.conjTranspose_add, hdφ, hc1, hc2]
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · intro x hx i j
      have hsum : (curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
          covariantExteriorDerivative U B φ x i j = 0 := by
        rw [← h_split x hx i j]
        exact hF x hx i j
      have hsumH : -(curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
          covariantExteriorDerivative U B φ x i j = 0 := by
        calc -(curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
            covariantExteriorDerivative U B φ x i j
            = (curvature U B x i j + matrixCommutator (φ i x) (φ j x))ᴴ +
                (covariantExteriorDerivative U B φ x i j)ᴴ := by
              rw [h_skew x hx i j, h_herm x hx i j]
          _ = ((curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
                covariantExteriorDerivative U B φ x i j)ᴴ := (Matrix.conjTranspose_add _ _).symm
          _ = 0 := by rw [hsum, Matrix.conjTranspose_zero]
      have h2X : (2 : ℝ) • (curvature U B x i j + matrixCommutator (φ i x) (φ j x)) = 0 := by
        calc (2 : ℝ) • (curvature U B x i j + matrixCommutator (φ i x) (φ j x))
            = ((curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
                covariantExteriorDerivative U B φ x i j) -
              (-(curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
                covariantExteriorDerivative U B φ x i j) := by
              rw [two_smul]
              abel
          _ = 0 := by rw [hsum, hsumH, sub_zero]
      exact (smul_eq_zero.mp h2X).resolve_left (by norm_num)
    · intro x hx i j
      have hsum : (curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
          covariantExteriorDerivative U B φ x i j = 0 := by
        rw [← h_split x hx i j]
        exact hF x hx i j
      have hsumH : -(curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
          covariantExteriorDerivative U B φ x i j = 0 := by
        calc -(curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
            covariantExteriorDerivative U B φ x i j
            = (curvature U B x i j + matrixCommutator (φ i x) (φ j x))ᴴ +
                (covariantExteriorDerivative U B φ x i j)ᴴ := by
              rw [h_skew x hx i j, h_herm x hx i j]
          _ = ((curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
                covariantExteriorDerivative U B φ x i j)ᴴ := (Matrix.conjTranspose_add _ _).symm
          _ = 0 := by rw [hsum, Matrix.conjTranspose_zero]
      have h2Y : (2 : ℝ) • covariantExteriorDerivative U B φ x i j = 0 := by
        calc (2 : ℝ) • covariantExteriorDerivative U B φ x i j
            = ((curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
                covariantExteriorDerivative U B φ x i j) +
              (-(curvature U B x i j + matrixCommutator (φ i x) (φ j x)) +
                covariantExteriorDerivative U B φ x i j) := by
              rw [two_smul]
              abel
          _ = 0 := by rw [hsum, hsumH, add_zero]
      exact (smul_eq_zero.mp h2Y).resolve_left (by norm_num)
  · rintro ⟨h1, h2⟩ x hx i j
    rw [h_split x hx i j, h1 x hx i j, h2 x hx i j, add_zero]
