import OMAStatements.S_mo_402809

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

open OMA.S_mo_402809

private def reversal (L : ℕ) : HarmonicIndex L ≃ HarmonicIndex L where
  toFun := reverseOrder
  invFun := reverseOrder
  left_inv := by rintro ⟨l, m⟩; simp [reverseOrder]
  right_inv := by rintro ⟨l, m⟩; simp [reverseOrder]

private lemma orderSign_mul_self {L : ℕ} (i : HarmonicIndex L) :
    orderSign i * orderSign i = 1 := by
  unfold orderSign
  rw [← mul_pow]
  simp

private lemma star_orderSign {L : ℕ} (i : HarmonicIndex L) :
    star (orderSign i) = orderSign i := by
  simp [orderSign]

private noncomputable def symmetry {L : ℕ} (A : HarmonicMatrix L) : HarmonicMatrix L :=
  fun i j => orderSign i * orderSign j * star (A (reverseOrder i) (reverseOrder j))

private lemma symmetry_eq_iff {L : ℕ} (A : HarmonicMatrix L) :
    symmetry A = A ↔ PreservesConjugation A := by
  constructor
  · intro h i j
    have hij : orderSign i * orderSign j * star (A (reverseOrder i) (reverseOrder j)) =
        A i j := congr_fun₂ h i j
    have hsign : (orderSign i * orderSign j) * (orderSign i * orderSign j) = 1 := by
      rw [mul_mul_mul_comm, orderSign_mul_self, orderSign_mul_self, mul_one]
    calc
      A (reverseOrder i) (reverseOrder j) =
          (orderSign i * orderSign j) * star
            ((orderSign i * orderSign j) * star (A (reverseOrder i) (reverseOrder j))) := by
              rw [star_mul', star_star, star_mul', star_orderSign, star_orderSign, ← mul_assoc,
                hsign, one_mul]
      _ = _ := by rw [hij]
  · intro h
    ext i j
    change orderSign i * orderSign j * star (A (reverseOrder i) (reverseOrder j)) = A i j
    rw [h i j, star_mul', star_star, star_mul', star_orderSign, star_orderSign, ← mul_assoc,
      mul_mul_mul_comm (orderSign i) (orderSign j), orderSign_mul_self, orderSign_mul_self]
    simp

private lemma symmetry_one {L : ℕ} :
    symmetry (1 : HarmonicMatrix L) = 1 := by
  classical
  ext i j
  change orderSign i * orderSign j * star ((1 : HarmonicMatrix L)
    (reversal L i) (reversal L j)) = (1 : HarmonicMatrix L) i j
  by_cases h : i = j
  · subst j
    simp [orderSign_mul_self]
  · simp [h, (reversal L).injective.ne h]

private lemma symmetry_mul {L : ℕ} (A B : HarmonicMatrix L) :
    symmetry (A * B) = symmetry A * symmetry B := by
  classical
  ext i j
  change orderSign i * orderSign j * star ((A * B) (reversal L i) (reversal L j)) =
    (symmetry A * symmetry B) i j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    show star (∑ k, A (reversal L i) k * B k (reversal L j)) =
      ∑ k, star (A (reversal L i) k * B k (reversal L j)) from
        map_sum (starRingEnd ℂ) _ _, Finset.mul_sum]
  rw [← (reversal L).sum_comp
    (fun k => orderSign i * orderSign j * star (A (reversal L i) k * B k (reversal L j)))]
  apply Finset.sum_congr rfl
  intro k _
  change orderSign i * orderSign j * star (A (reverseOrder i) (reverseOrder k) *
      B (reverseOrder k) (reverseOrder j)) = _
  simp only [symmetry, star_mul']
  calc
    _ = (orderSign i * orderSign j) *
        ((orderSign k * orderSign k) *
          (star (A (reverseOrder i) (reverseOrder k)) *
            star (B (reverseOrder k) (reverseOrder j)))) := by
          rw [orderSign_mul_self, one_mul, mul_assoc]
    _ = _ := by ring

private lemma symmetry_conjTranspose {L : ℕ} (A : HarmonicMatrix L) :
    symmetry Aᴴ = (symmetry A)ᴴ := by
  ext i j
  simp only [symmetry, conjTranspose_apply, star_mul', star_orderSign, star_star]
  rw [mul_comm (orderSign j) (orderSign i)]

/-- The inverse of the positive square root of the coupling matrix preserves
the signed conjugation symmetry. -/
theorem OMA.solution : type_of% @OMA.S_mo_402809.main := by
  classical
  intro L D hD hC
  let C := D * Dᴴ
  have hC_nonneg : 0 ≤ C := hC.posSemidef.nonneg
  have hD_fixed := (symmetry_eq_iff D).mpr hD
  have hC_fixed : symmetry C = C := by
    dsimp [C]
    rw [symmetry_mul, symmetry_conjTranspose, hD_fixed]
  let S := CFC.sqrt C
  have hS_nonneg : 0 ≤ S := CFC.sqrt_nonneg C
  have hS_sq : S * S = C := CFC.sqrt_mul_sqrt_self C hC_nonneg
  -- The square-root uniqueness argument is adapted from `geomMean_unique` in proofs/mo-184412.lean.
  have hS_fixed : symmetry S = S := by
    symm
    apply (CFC.sqrt_eq_iff C (symmetry S) hC_nonneg ?_).mpr
    · rw [← symmetry_mul, hS_sq, hC_fixed]
    · obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS_nonneg
      rw [hT, star_eq_conjTranspose, symmetry_mul, symmetry_conjTranspose]
      exact (posSemidef_conjTranspose_mul_self _).nonneg
  have hS_det : IsUnit S.det := by
    have hd := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
    rwa [← hS_sq, Matrix.det_mul, IsUnit.mul_iff, and_self] at hd
  have hS_inv_mul := Matrix.nonsing_inv_mul S hS_det
  have hS_mul_inv := Matrix.mul_nonsing_inv S hS_det
  refine ⟨S⁻¹, ?_, (symmetry_eq_iff _).mp ?_⟩
  · have hS_herm := hS_nonneg.posSemidef.isHermitian.eq
    change S⁻¹ * C * S⁻¹ᴴ = 1
    rw [conjTranspose_nonsing_inv, hS_herm, ← hS_sq, ← mul_assoc, hS_inv_mul, one_mul,
      hS_mul_inv]
  · symm
    apply Matrix.inv_eq_right_inv
    calc
      S * symmetry S⁻¹ = symmetry S * symmetry S⁻¹ :=
        congrArg (fun A => A * symmetry S⁻¹) hS_fixed.symm
      _ = 1 := by rw [← symmetry_mul, hS_mul_inv, symmetry_one]
