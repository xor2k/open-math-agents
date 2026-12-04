import OMAStatements.S_mo_93161
open OMA.S_mo_93161
open Matrix
open scoped MatrixOrder
variable {n m : ℕ} {A B P : Matrix (Fin n) (Fin n) ℝ}

lemma mo_symm (h : A.IsHermitian) : Aᵀ = A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.eq

lemma mo_orthogonal (h : A.IsHermitian) :
    ∃ E : Matrix (Fin n) (Fin n) ℝ, Eᵀ * E = 1 ∧ E * Eᵀ = 1 ∧
      A = E * diagonal h.eigenvalues * Eᵀ := by
  let V := h.eigenvectorUnitary
  let E : Matrix (Fin n) (Fin n) ℝ := V
  have hs : star E = Eᵀ := conjTranspose_eq_transpose_of_trivial E
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [← hs]
    exact Unitary.star_mul_self_of_mem V.property
  · rw [← hs]
    exact Unitary.mul_star_self_of_mem V.property
  · have hh := h.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hh
    change A = E * diagonal h.eigenvalues * star E at hh
    simpa only [hs] using hh

lemma mo_left_injective (E F : Matrix (Fin n) (Fin n) ℝ) (h : F * E = 1) :
    Function.Injective E.mulVec := by
  intro x y he
  have hh := congrArg (fun v => F *ᵥ v) he
  simpa only [mulVec_mulVec, h, one_mulVec] using hh

lemma mo_lyap_pos (H Q : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (hQ : Q.IsHermitian) (h : (H * Q + Q * H).PosSemidef) : Q.PosSemidef := by
  obtain ⟨E, hl, hr, hdiag⟩ := mo_orthogonal hQ
  rw [hQ.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have hH' : (Eᵀ * H * E).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hH.conjTranspose_mul_mul_same (mo_left_injective E Eᵀ hl)
  have h' : (Eᵀ * (H * Q + Q * H) * E).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      h.conjTranspose_mul_mul_same E
  let d := hQ.eigenvalues
  have he : Eᵀ * (H * Q + Q * H) * E =
      (Eᵀ * H * E) * diagonal d + diagonal d * (Eᵀ * H * E) := by
    rw [hdiag]
    have hh (M : Matrix (Fin n) (Fin n) ℝ) : Eᵀ * (E * M) = M := by
      rw [← mul_assoc, hl, one_mul]
    simp only [d, mul_add, add_mul, mul_assoc, hl, mul_one, hh]
  rw [he] at h'
  have hi := h'.diag_nonneg (i := i)
  simp only [Matrix.add_apply, mul_diagonal, diagonal_mul] at hi
  change 0 ≤ d i
  have hp := hH'.diag_pos (i := i)
  by_contra! hn
  linarith [mul_neg_of_pos_of_neg hp hn, mul_neg_of_neg_of_pos hn hp]

lemma mo_lyap (H N : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (hN : N.PosSemidef) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosSemidef ∧ H * Q + Q * H = N := by
  obtain ⟨E, hl, hr, hdiag⟩ := mo_orthogonal hH.isHermitian
  let d := hH.isHermitian.eigenvalues
  let W := Eᵀ * N * E
  let Z : Matrix (Fin n) (Fin n) ℝ := fun i j => W i j / (d i + d j)
  have hW : Wᵀ = W := by
    dsimp [W]
    rw [transpose_mul, transpose_mul, transpose_transpose, mo_symm hN.isHermitian,
      mul_assoc]
  have hZ : Zᵀ = Z := by
    ext i j
    change W j i / (d j + d i) = W i j / (d i + d j)
    rw [show W j i = W i j from congrFun (congrFun hW i) j, add_comm (d j)]
  have he : diagonal d * Z + Z * diagonal d = W := by
    ext i j
    simp only [Matrix.add_apply, diagonal_mul, mul_diagonal]
    change d i * (W i j / (d i + d j)) + (W i j / (d i + d j)) * d j = W i j
    have hh : d i + d j ≠ 0 := (add_pos (hH.eigenvalues_pos i) (hH.eigenvalues_pos j)).ne'
    field_simp
  let Q := E * Z * Eᵀ
  have hQ : Q.IsHermitian := by
    change Qᴴ = Q
    rw [conjTranspose_eq_transpose_of_trivial]
    dsimp [Q]
    rw [transpose_mul, transpose_mul, transpose_transpose, hZ, mul_assoc]
  have heq : H * Q + Q * H = N := by
    rw [hdiag]
    change (E * diagonal d * Eᵀ) * (E * Z * Eᵀ) +
      (E * Z * Eᵀ) * (E * diagonal d * Eᵀ) = N
    calc
      _ = E * (diagonal d * Z + Z * diagonal d) * Eᵀ := by
        simp only [mul_add, add_mul, mul_assoc]
        have e1 : Eᵀ * (E * (Z * Eᵀ)) = Z * Eᵀ := by rw [← mul_assoc, hl, one_mul]
        have e2 : Eᵀ * (E * (diagonal d * Eᵀ)) = diagonal d * Eᵀ := by
          rw [← mul_assoc, hl, one_mul]
        rw [e1, e2]
      _ = N := by
        rw [he]
        change E * (Eᵀ * N * E) * Eᵀ = N
        calc
          _ = (E * Eᵀ) * N * (E * Eᵀ) := by noncomm_ring
          _ = N := by rw [hr, one_mul, mul_one]
  exact ⟨Q, mo_lyap_pos H Q hH hQ (heq ▸ hN), heq⟩

lemma mo_sqrt_psd (A : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

lemma mo_sqrt_sq (h : A.PosSemidef) : CFC.sqrt A * CFC.sqrt A = A := by
  simpa only [pow_two] using CFC.sq_sqrt A (Matrix.nonneg_iff_posSemidef.mpr h)

lemma mo_sqrt_pd (h : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hh := mo_sqrt_psd A
  apply (Matrix.posDef_iff_dotProduct_mulVec).2
  refine ⟨hh.isHermitian, fun x hx => ?_⟩
  apply lt_of_le_of_ne (hh.dotProduct_mulVec_nonneg x)
  intro hzero
  have hz := (hh.dotProduct_mulVec_zero_iff x).mp hzero.symm
  have hAx : A *ᵥ x = 0 := by
    rw [← mo_sqrt_sq h.posSemidef, ← mulVec_mulVec, hz, mulVec_zero]
  have hp := h.dotProduct_mulVec_pos hx
  rw [hAx, dotProduct_zero] at hp
  exact (lt_irrefl 0) hp

lemma mo_congr_psd {N F : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosSemidef) :
    (Fᵀ * N * F).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hN.conjTranspose_mul_mul_same F

lemma mo_geometry (Ω U : Matrix (Fin n) (Fin n) ℝ) (hΩ : Ω.PosDef) (hU : U.PosDef) :
    ∃ T R B : Matrix (Fin n) (Fin n) ℝ, Tᵀ = T ∧ Rᵀ = R ∧
      T * R = 1 ∧ R * T = 1 ∧ B.PosDef ∧ Kstar U Ω = R * B * T ∧
      (Kstar U Ω)ᵀ * U = geomMean U Ω ∧ U * Kstar U Ω = geomMean U Ω ∧
      (Kstar U Ω)ᵀ * U * Kstar U Ω = Ω := by
  let T := CFC.sqrt U
  let R := T⁻¹
  let C := R * Ω * R
  let B := CFC.sqrt C
  have hT := mo_sqrt_pd hU
  have hR : R.PosDef := hT.inv
  have hTs : Tᵀ = T := mo_symm hT.isHermitian
  have hRs : Rᵀ = R := mo_symm hR.isHermitian
  have hTR : T * R = 1 := mul_nonsing_inv T (isUnit_iff_isUnit_det T |>.mp hT.isUnit)
  have hRT : R * T = 1 := nonsing_inv_mul T (isUnit_iff_isUnit_det T |>.mp hT.isUnit)
  have hC : C.PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hRs, C] using
      hΩ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hR.isUnit)
  have hB := mo_sqrt_pd hC
  have hBs : Bᵀ = B := mo_symm hB.isHermitian
  have hBB : B * B = C := mo_sqrt_sq hC.posSemidef
  have hTT : T * T = U := mo_sqrt_sq hU.posSemidef
  have hX : geomMean U Ω = T * B * T := rfl
  have hUi : U⁻¹ * U = 1 := nonsing_inv_mul U (isUnit_iff_isUnit_det U |>.mp hU.isUnit)
  have hUj : U * U⁻¹ = 1 := mul_nonsing_inv U (isUnit_iff_isUnit_det U |>.mp hU.isUnit)
  have hUR : U * R = T := by rw [← hTT, mul_assoc, hTR, mul_one]
  have hK : Kstar U Ω = R * B * T := by
    have hh : U⁻¹ * T = R := by rw [← hUR, ← mul_assoc, hUi, one_mul]
    rw [Kstar, hX, ← mul_assoc, ← mul_assoc, hh]
  have hLX : (Kstar U Ω)ᵀ * U = geomMean U Ω := by
    rw [hK, transpose_mul, transpose_mul, hTs, hBs, hRs, hX, ← hTT]
    simp only [mul_assoc, ← mul_assoc R T T, hRT, one_mul]
  have hRX : U * Kstar U Ω = geomMean U Ω := by
    rw [Kstar, ← mul_assoc, hUj, one_mul]
  refine ⟨T, R, B, hTs, hRs, hTR, hRT, hB, hK, hLX, hRX, ?_⟩
  rw [hLX, hX, hK]
  calc
    _ = T * (B * (T * R) * B) * T := by noncomm_ring
    _ = Ω := by
      rw [hTR, mul_one, hBB]
      change T * (R * Ω * R) * T = Ω
      calc
        _ = (T * R) * Ω * (R * T) := by noncomm_ring
        _ = Ω := by rw [hTR, hRT, one_mul, mul_one]

lemma mo_cost_identity {S : Matrix (Fin n) (Fin m) ℝ}
    (Ω U L X K P : Matrix (Fin n) (Fin n) ℝ) (hL : Lᵀ * U = X) (hR : U * L = X)
    (hRic : Lᵀ * U * L = Ω) (h : IsInvariantMoment K S P) :
    cost Ω U K P = (X * (S * Sᵀ)).trace + (((K - L)ᵀ * U * (K - L)) * P).trace := by
  let D := K - L
  have he : Dᵀ * U * D = Kᵀ * U * K - Kᵀ * (U * L) - (Lᵀ * U) * K + Lᵀ * U * L := by
    simp only [D, transpose_sub]
    noncomm_ring
  have hid : Ω + Kᵀ * U * K = X * K + Kᵀ * X + Dᵀ * U * D := by
    rw [he, hRic, hL, hR]
    abel
  have hcyc : ((Kᵀ * X) * P).trace = (X * (P * Kᵀ)).trace := by
    rw [mul_assoc, trace_mul_comm Kᵀ, mul_assoc]
  unfold cost
  rw [hid, ← h.2]
  simp only [add_mul, mul_add, trace_add, mul_assoc (a := X) (b := K), hcyc, D]

lemma mo_gram_cost (U D P : Matrix (Fin n) (Fin n) ℝ) (hU : U.PosSemidef)
    (hP : P.PosSemidef) :
    let M := CFC.sqrt U * D * CFC.sqrt P
    (((Dᵀ * U * D) * P).trace) = (Mᴴ * M).trace := by
  let T := CFC.sqrt U
  let R := CFC.sqrt P
  have hT : Tᵀ = T := mo_symm (mo_sqrt_psd U).isHermitian
  have hR : Rᵀ = R := mo_symm (mo_sqrt_psd P).isHermitian
  change ((Dᵀ * U * D) * P).trace = ((T * D * R)ᴴ * (T * D * R)).trace
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, hR, hT]
  calc
    _ = ((Dᵀ * U * D) * R * R).trace := by
      rw [mul_assoc (Dᵀ * U * D) R R, show R * R = P from mo_sqrt_sq hP]
    _ = (R * ((Dᵀ * U * D) * R)).trace := trace_mul_comm _ _
    _ = _ := by
      have hh : R * (Dᵀ * U * D * R) = R * (Dᵀ * T) * (T * D * R) := by
        rw [← mo_sqrt_sq hU]
        noncomm_ring
      rw [hh]

lemma mo_invariant_pd {S : Matrix (Fin n) (Fin m) ℝ} {K P : Matrix (Fin n) (Fin n) ℝ}
    (hN : (S * Sᵀ).PosDef) (h : IsInvariantMoment K S P) : P.PosDef := by
  apply (Matrix.posDef_iff_dotProduct_mulVec).2
  refine ⟨h.1.isHermitian, fun x hx => ?_⟩
  apply lt_of_le_of_ne (h.1.dotProduct_mulVec_nonneg x)
  intro hzero
  have hz := (h.1.dotProduct_mulVec_zero_iff x).mp hzero.symm
  have hn := hN.dotProduct_mulVec_pos hx
  rw [← h.2, add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add, dotProduct_mulVec] at hn
  have hs : star x = x := by simp
  rw [hs, ← mulVec_transpose, transpose_mul, mo_symm h.1.isHermitian,
    ← mulVec_mulVec, hz, mulVec_zero, zero_dotProduct] at hn
  exact (lt_irrefl 0) hn

lemma mo_invariant_exists {S : Matrix (Fin n) (Fin m) ℝ} {K T R B : Matrix (Fin n) (Fin n) ℝ}
    (hT : Tᵀ = T) (hR : Rᵀ = R) (hTR : T * R = 1) (hRT : R * T = 1)
    (hB : B.PosDef) (hK : K = R * B * T) : ∃ P, IsInvariantMoment K S P := by
  have hN : (S * Sᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose S
  have hh : (T * (S * Sᵀ) * T).PosSemidef := by
    simpa only [hT] using (mo_congr_psd (F := T) hN)
  obtain ⟨Q, hQ, h⟩ := mo_lyap B (T * (S * Sᵀ) * T) hB hh
  refine ⟨R * Q * R, ?_, ?_⟩
  · simpa only [hR] using mo_congr_psd (F := R) hQ
  rw [hK, transpose_mul, transpose_mul, hT, hR, mo_symm hB.isHermitian]
  calc
    _ = R * (B * Q + Q * B) * R := by
      have e (M : Matrix (Fin n) (Fin n) ℝ) : T * (R * M) = M := by
        rw [← mul_assoc, hTR, one_mul]
      have f (M : Matrix (Fin n) (Fin n) ℝ) : R * (T * M) = M := by
        rw [← mul_assoc, hRT, one_mul]
      simp only [mul_add, add_mul, mul_assoc, e, f]
    _ = S * Sᵀ := by
      rw [h]
      calc
        _ = (R * T) * (S * Sᵀ) * (T * R) := by noncomm_ring
        _ = _ := by rw [hRT, hTR, one_mul, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_93161.main := by
  intro n m Ω U S hΩ hU
  obtain ⟨T, R, B, hT, hR, hTR, hRT, hB, hK, hLX, hRX, hRic⟩ :=
    mo_geometry Ω U hΩ hU
  let L := Kstar U Ω
  let X := geomMean U Ω
  have hcost (K P : Matrix (Fin n) (Fin n) ℝ) (h : IsInvariantMoment K S P) :=
    mo_cost_identity Ω U L X K P hLX hRX hRic h
  have hstar (P : Matrix (Fin n) (Fin n) ℝ) (h : IsInvariantMoment L S P) :
      cost Ω U L P = (X * (S * Sᵀ)).trace := by
    simpa only [sub_self, transpose_zero, zero_mul, trace_zero, add_zero] using hcost L P h
  refine ⟨mo_invariant_exists hT hR hTR hRT hB hK, ?_, ?_⟩
  · intro P₀ h₀ K P hp
    rw [hstar P₀ h₀, hcost K P hp, mo_gram_cost U (K - L) P hU.posSemidef hp.1]
    exact le_add_of_nonneg_right ((posSemidef_conjTranspose_mul_self _).trace_nonneg)
  · intro hN P₀ h₀ K P hp he
    rw [hstar P₀ h₀, hcost K P hp, mo_gram_cost U (K - L) P hU.posSemidef hp.1] at he
    have hz := trace_conjTranspose_mul_self_eq_zero_iff.mp
      (add_left_cancel (he.trans (add_zero _).symm))
    have uu := (mo_sqrt_pd hU).isUnit
    have up := (mo_sqrt_pd (mo_invariant_pd hN hp)).isUnit
    have hinvU := nonsing_inv_mul (CFC.sqrt U) (isUnit_iff_isUnit_det _ |>.mp uu)
    have hinvP := mul_nonsing_inv (CFC.sqrt P) (isUnit_iff_isUnit_det _ |>.mp up)
    apply sub_eq_zero.mp
    calc
      K - L = ((CFC.sqrt U)⁻¹ * CFC.sqrt U) * (K - L) * (CFC.sqrt P * (CFC.sqrt P)⁻¹) := by
        rw [hinvU, hinvP, one_mul, mul_one]
      _ = (CFC.sqrt U)⁻¹ * (CFC.sqrt U * (K - L) * CFC.sqrt P) * (CFC.sqrt P)⁻¹ := by
        noncomm_ring
      _ = 0 := by rw [hz, mul_zero, zero_mul]
