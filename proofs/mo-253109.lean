import OMAStatements.S_mo_253109

namespace OMA.Helper_mo_253109

open OMA.S_mo_253109

private lemma pairing_left {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y x : Fin r → ℤ) :
    matPairing P y x = dotProduct (P.transpose.mulVec y) x := by
  simp only [matPairing, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [mul_comm (y j)]

private lemma pairing_right {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y x : Fin r → ℤ) :
    matPairing P y x = dotProduct y (P.mulVec x) := by
  simp only [matPairing, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private lemma pairing_one {r : ℕ} (y x : Fin r → ℤ) :
    matPairing (1 : Matrix (Fin r) (Fin r) ℤ) y x = dotProduct y x := by
  rw [pairing_right, Matrix.one_mulVec]

private def dotMap {r : ℕ} (v : Fin r → ℤ) : (Fin r → ℤ) →ₗ[ℤ] ℤ where
  toFun := dotProduct v
  map_add' x y := by
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm (v i) c (x i)

private lemma dotMap_bijective (r : ℕ) :
    Function.Bijective (dotMap (r := r)) := by
  constructor
  · intro v w h
    funext j
    have hj := LinearMap.congr_fun h (stdBasis j)
    change dotProduct v (stdBasis j) = dotProduct w (stdBasis j) at hj
    simpa [dotProduct, stdBasis, mul_ite] using hj
  · intro f
    refine ⟨fun j => f (stdBasis j), LinearMap.ext fun x => ?_⟩
    change (∑ j : Fin r, f (stdBasis j) * x j) = f x
    have hx : (∑ j : Fin r, x j • stdBasis j) = x := by
      funext k
      simp [stdBasis, Finset.sum_apply, mul_ite]
    conv_rhs => rw [← hx, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

private lemma mulVec_bijective_iff {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    Function.Bijective M.mulVec ↔ IsUnit M := by
  constructor
  · intro h
    exact Matrix.mulVec_surjective_iff_isUnit.mp h.2
  · intro h
    have hd := (Matrix.isUnit_iff_isUnit_det M).mp h
    refine Function.bijective_iff_has_inverse.mpr ⟨M⁻¹.mulVec, ?_, ?_⟩
    · intro y
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hd, Matrix.one_mulVec]
    · intro y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hd, Matrix.one_mulVec]

private lemma perfect_iff {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) :
    IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1 := by
  have hcomp (y : Fin r → ℤ) :
      ({ toFun := matPairing P y
         map_add' := fun x z => by
           simp only [matPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]
         map_smul' := fun c x => by
           simp only [matPairing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
           rw [mul_left_comm (y i * P i j) c (x j), ← mul_assoc c] } :
        (Fin r → ℤ) →ₗ[ℤ] ℤ) = dotMap (P.transpose.mulVec y) :=
    LinearMap.ext (pairing_left P y)
  have heq : IsPerfectPairing P ↔ Function.Bijective P.transpose.mulVec := by
    unfold IsPerfectPairing
    simp only [hcomp]
    change Function.Bijective (dotMap ∘ P.transpose.mulVec) ↔ _
    exact (dotMap_bijective r).of_comp_iff' _
  rw [heq, mulVec_bijective_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
    Int.isUnit_iff]

private lemma root_data {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    ∃ (Dsc Dad : LusztigRootDatum A),
      Dsc.pairing = 1 ∧ Dsc.coroot = stdBasis ∧
      Dad.pairing = 1 ∧ Dad.root = stdBasis ∧
      (∀ y x : Fin r → ℤ,
        matPairing Dad.pairing (A.transpose.mulVec y) x = matPairing A y x ∧
        matPairing Dsc.pairing y (A.mulVec x) = matPairing A y x) := by
  have h1 : IsPerfectPairing (1 : Matrix (Fin r) (Fin r) ℤ) :=
    (perfect_iff 1).2 (Or.inl Matrix.det_one)
  let Dsc : LusztigRootDatum A :=
    { pairing := 1
      perfect := h1
      coroot := stdBasis
      root := fun j i => A i j
      cartan_eq := fun i j => by
        simp [pairing_one, dotProduct, stdBasis, ite_mul] }
  let Dad : LusztigRootDatum A :=
    { pairing := 1
      perfect := h1
      coroot := fun i j => A i j
      root := stdBasis
      cartan_eq := fun i j => by
        simp [pairing_one, dotProduct, stdBasis, mul_ite] }
  refine ⟨Dsc, Dad, rfl, rfl, rfl, rfl, fun y x => ⟨?_, ?_⟩⟩
  · change matPairing 1 (A.transpose.mulVec y) x = matPairing A y x
    rw [pairing_one, ← pairing_left]
  · change matPairing 1 y (A.mulVec x) = matPairing A y x
    rw [pairing_one, ← pairing_right]

private lemma pairing_sub_left {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y z x : Fin r → ℤ) :
    matPairing P (y - z) x = matPairing P y x - matPairing P z x := by
  simp only [matPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma pairing_smul_left {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (c : ℤ) (y x : Fin r → ℤ) :
    matPairing P (c • y) x = c * matPairing P y x := by
  simp only [matPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma pairing_sub_right {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (y x z : Fin r → ℤ) :
    matPairing P y (x - z) = matPairing P y x - matPairing P y z := by
  simp only [matPairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma pairing_smul_right {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ)
    (c : ℤ) (y x : Fin r → ℤ) :
    matPairing P y (c • x) = c * matPairing P y x := by
  simp only [matPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_left_comm (y i * P i j) c (x j)

private lemma reflections {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (hA : ∀ i : Fin r, A i i = 2)
    (D : LusztigRootDatum A) (i : Fin r) (y x : Fin r → ℤ) :
    simpleReflX D i (simpleReflX D i x) = x ∧
    simpleReflY D i (simpleReflY D i y) = y ∧
    matPairing D.pairing (simpleReflY D i y) x =
      matPairing D.pairing y (simpleReflX D i x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [simpleReflX, pairing_sub_right, pairing_smul_right, D.cartan_eq, hA]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [simpleReflY, pairing_sub_left, pairing_smul_left, D.cartan_eq, hA]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [simpleReflX, simpleReflY, pairing_sub_left, pairing_smul_left,
      pairing_sub_right, pairing_smul_right]
    ring

private lemma cartan_minor_zero (n : ℕ) :
    (cartanAn (n + 1)).submatrix Fin.succ (Fin.succAbove 0) = cartanAn n := by
  ext i j
  simp [cartanAn]

private lemma cartan_skip_one (n : ℕ) (j : Fin n) :
    ((1 : Fin (n + 2)).succAbove j.succ).val = j.val + 2 := by
  have h : (1 : Fin (n + 2)) ≤ j.succ.castSucc := by
    change 1 ≤ j.val + 1
    omega
  rw [Fin.succAbove_of_le_castSucc _ _ h]
  rfl

private lemma cartan_minor_one (n : ℕ) :
    ((cartanAn (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).det =
      -(cartanAn n).det := by
  let M := (cartanAn (n + 2)).submatrix Fin.succ (Fin.succAbove 1)
  have hc : (1 : Fin (n + 2)).succAbove 0 = 0 :=
    Fin.succAbove_ne_zero_zero (by simp)
  have h00 : M 0 0 = -1 := by
    simp [M, hc, cartanAn]
  have hzeros (i : Fin n) : M i.succ 0 = 0 := by
    simp [M, hc, cartanAn]
  have hminor : M.submatrix (Fin.succAbove 0) Fin.succ = cartanAn n := by
    ext i j
    simp [M, cartanAn, cartan_skip_one]
  change M.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, h00, hminor]
  simp [hzeros]

private lemma cartan_det_step (n : ℕ) :
    (cartanAn (n + 2)).det = 2 * (cartanAn (n + 1)).det - (cartanAn n).det := by
  have h00 : cartanAn (n + 2) 0 0 = 2 := by simp [cartanAn]
  have h01 : cartanAn (n + 2) 0 (0 : Fin (n + 1)).succ = -1 := by
    simp [cartanAn]
  have hzeros (j : Fin n) : cartanAn (n + 2) 0 j.succ.succ = 0 := by
    simp [cartanAn]
  have hindex : (0 : Fin (n + 1)).succ = 1 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, h00, h01,
    cartan_minor_zero, hindex, cartan_minor_one]
  simp [hzeros, sub_eq_add_neg]

private lemma cartan_det (n : ℕ) : (cartanAn n).det = (n + 1 : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.det_isEmpty]
  | one => simp [cartanAn]
  | more n ih0 ih1 =>
    rw [cartan_det_step, ih0, ih1]
    push_cast
    ring

private lemma det_B2 : cartanB2.det = 2 := by
  norm_num [cartanB2, Matrix.det_fin_two_of]

private lemma det_G2 : cartanG2.det = 1 := by
  norm_num [cartanG2, Matrix.det_fin_two_of]

private lemma det_four_sparse (M : Matrix (Fin 4) (Fin 4) ℤ)
    (h : M 0 0 = 2) (h' : M 0 1 = -1) (h₂ : M 0 2 = 0) (h₃ : M 0 3 = 0) :
    M.det = 2 * (M.submatrix Fin.succ (Fin.succAbove 0)).det +
      (M.submatrix Fin.succ (Fin.succAbove 1)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, h, h', h₂, h₃]
  norm_num

private lemma det_D4 : cartanD4.det = 4 := by
  rw [det_four_sparse cartanD4 rfl rfl rfl rfl]
  have h₀ : cartanD4.submatrix Fin.succ (Fin.succAbove 0) =
      !![2, -1, -1; -1, 2, 0; -1, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₁ : cartanD4.submatrix Fin.succ (Fin.succAbove 1) =
      !![-1, -1, -1; 0, 2, 0; 0, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h₀, h₁, Matrix.det_fin_three, Matrix.det_fin_three]
  decide

private lemma det_F4 : cartanF4.det = 1 := by
  rw [det_four_sparse cartanF4 rfl rfl rfl rfl]
  have h₀ : cartanF4.submatrix Fin.succ (Fin.succAbove 0) =
      !![2, -2, 0; -1, 2, -1; 0, -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₁ : cartanF4.submatrix Fin.succ (Fin.succAbove 1) =
      !![-1, -2, 0; 0, 2, -1; 0, -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h₀, h₁, Matrix.det_fin_three, Matrix.det_fin_three]
  decide

end OMA.Helper_mo_253109

open OMA.S_mo_253109 OMA.Helper_mo_253109 in
theorem OMA.solution : type_of% @OMA.S_mo_253109.main := by
  refine ⟨fun _ P => perfect_iff P, fun _ A => root_data A, fun _ => reflections, ?_, ?_⟩
  · intro n hn
    refine ⟨cartan_det n, ?_⟩
    rw [perfect_iff, cartan_det]
    omega
  · refine ⟨det_B2, ?_, det_D4, ?_, det_G2, ?_, det_F4, ?_⟩
    · norm_num [perfect_iff, det_B2]
    · norm_num [perfect_iff, det_D4]
    · exact (perfect_iff _).2 (Or.inl det_G2)
    · exact (perfect_iff _).2 (Or.inl det_F4)
