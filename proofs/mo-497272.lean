import OMAStatements.S_mo_497272

/-!
The normalized Gram matrix and signed maximal minors describe the orbits of
determinant-one orthogonal matrices. Compactness makes the orbit map a quotient
map, and its path-connected fibers give the correspondence on connected components.
-/

open Matrix Set Module Submodule
open scoped BigOperators InnerProductSpace Pointwise

namespace OMA.MO497272

open OMA.S_mo_497272

private abbrev Mat (n d : ℕ) := Matrix (Fin n) (Fin d) ℝ

private def gram {n d : ℕ} (X : Mat n d) : Mat n n := X * Xᵀ

private def rowSq {n d : ℕ} (X : Mat n d) (i : Fin n) : ℝ :=
  ∑ j, (X i j) ^ 2

private lemma gram_diag {n d : ℕ} (X : Mat n d) (i : Fin n) :
    gram X i i = rowSq X i := by
  simp [gram, rowSq, Matrix.mul_apply, pow_two]

private lemma gram_psd {n d : ℕ} (X : Mat n d) : (gram X).PosSemidef := by
  simpa only [gram, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose X

private lemma gram_rank {n d : ℕ} (X : Mat n d) : (gram X).rank = X.rank :=
  Matrix.rank_self_mul_transpose X

private lemma gram_zero_iff {n d : ℕ} (X : Mat n d) : gram X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have hi : X i ⬝ᵥ X i = 0 := by
      simpa [gram, Matrix.mul_apply, dotProduct] using congr_fun (congr_fun h i) i
    exact congr_fun (dotProduct_self_eq_zero.mp hi) j
  · rintro rfl
    simp [gram]

private lemma mul_eq_zero_of_mul_gram_eq_zero {k n d : ℕ} {A : Mat k n} {X : Mat n d}
    (h : A * gram X = 0) : A * X = 0 := by
  apply (gram_zero_iff _).1
  rw [gram, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A, ← gram, h, Matrix.zero_mul]

private def minor {n d : ℕ} (X : Mat n d) (I : Fin d → Fin n) : ℝ :=
  (X.submatrix I id).det

private lemma gram_minor {n d : ℕ} (X : Mat n d) (I J : Fin d → Fin n) :
    (gram X).submatrix I J = X.submatrix I id * (X.submatrix J id)ᵀ := by
  ext i j
  simp [gram, Matrix.mul_apply]

private lemma det_gram_minor {n d : ℕ} (X : Mat n d) (I J : Fin d → Fin n) :
    ((gram X).submatrix I J).det = minor X I * minor X J := by
  rw [gram_minor, Matrix.det_mul, Matrix.det_transpose, minor, minor]

private lemma minor_mul {n d : ℕ} (X : Mat n d) (Q : Mat d d) (I : Fin d → Fin n) :
    minor (X * Q) I = minor X I * Q.det := by
  have h : (X * Q).submatrix I id = X.submatrix I id * Q := by
    ext i j
    simp [Matrix.mul_apply]
  rw [minor, h, Matrix.det_mul, minor]

private def unitSolutions {k n d : ℕ} (A : Mat k n) : Set (Mat n d) :=
  {X | A * X = 0 ∧ ∀ i, rowSq X i = 1}

private lemma continuous_rowSq {n d : ℕ} (i : Fin n) :
    Continuous (fun X : Mat n d => rowSq X i) := by
  unfold rowSq
  exact continuous_finsetSum _ fun j _ => (continuous_apply_apply i j).pow 2

private lemma compact_unitSolutions {k n d : ℕ} (A : Mat k n) :
    IsCompact (unitSolutions (d := d) A) := by
  have hc : IsClosed (unitSolutions (d := d) A) := by
    have h : unitSolutions (d := d) A =
        {X : Mat n d | A * X = 0} ∩ ⋂ i, {X | rowSq X i = 1} := by
      ext X
      simp [unitSolutions]
    rw [h]
    exact (isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_const).inter
      (isClosed_iInter fun i => isClosed_eq (continuous_rowSq i) continuous_const)
  apply (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset hc
  intro X hX i j
  have h : (X i j) ^ 2 ≤ 1 := by
    rw [← hX.2 i]
    exact Finset.single_le_sum (fun j' _ => sq_nonneg (X i j')) (Finset.mem_univ j)
  constructor <;> nlinarith

private noncomputable def toOriented {k n d : ℕ} (A : Mat k n) :
    unitSolutions (d := d) A → orientedGrams d A := fun X =>
  ⟨(gram X.1, minor X.1),
    ⟨gram_psd X.1, fun i => (gram_diag X.1 i).trans (X.2.2 i),
      by rw [gram, ← Matrix.mul_assoc, X.2.1, Matrix.zero_mul]⟩,
    (gram_rank X.1).trans_le X.1.rank_le_width,
    fun I J => (det_gram_minor X.1 I J).symm⟩

private lemma continuous_toOriented {k n d : ℕ} (A : Mat k n) :
    Continuous (toOriented (d := d) A) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.matrix_mul continuous_subtype_val.matrix_transpose).prodMk
    (continuous_pi fun I => (continuous_subtype_val.matrix_submatrix I id).matrix_det)

private lemma rowSq_smul {n d : ℕ} (X : Mat n d) (t : ℝ) (i : Fin n) :
    rowSq (t • X) i = t ^ 2 * rowSq X i := by
  simp [rowSq, Matrix.smul_apply, mul_pow, Finset.mul_sum]

private noncomputable def scaleHomeomorph {k n d : ℕ} (A : Mat k n) (i₀ : Fin n) :
    solutions d A ≃ₜ Ioi (0 : ℝ) × unitSolutions (d := d) A := by
  let r (X : solutions d A) := Real.sqrt (rowSq X.1 i₀)
  have hr (X : solutions d A) : 0 < r X := by
    obtain ⟨_, s, hs, h⟩ := X.2
    exact Real.sqrt_pos.2 (by simpa only [rowSq, h i₀] using hs)
  have hrSq (X : solutions d A) (i : Fin n) : r X ^ 2 = rowSq X.1 i := by
    obtain ⟨_, s, hs, h⟩ := X.2
    simp only [r, rowSq, h i₀, h i, Real.sq_sqrt hs.le]
  let normalize (X : solutions d A) : unitSolutions (d := d) A :=
    ⟨(r X)⁻¹ • X.1, by
      refine ⟨?_, fun i => ?_⟩
      · rw [Matrix.mul_smul, X.2.1, smul_zero]
      · rw [rowSq_smul, ← hrSq X i, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hr X).ne')]⟩
  let rescale (p : Ioi (0 : ℝ) × unitSolutions (d := d) A) : solutions d A :=
    ⟨p.1.1 • p.2.1, by
      refine ⟨?_, p.1.1 ^ 2, pow_pos p.1.2 _, fun i => ?_⟩
      · rw [Matrix.mul_smul, p.2.2.1, smul_zero]
      · change rowSq (p.1.1 • p.2.1) i = _
        rw [rowSq_smul, p.2.2.2 i, mul_one]⟩
  have hrescale (p : Ioi (0 : ℝ) × unitSolutions (d := d) A) :
      r (rescale p) = p.1.1 := by
    change Real.sqrt (rowSq (p.1.1 • p.2.1) i₀) = p.1.1
    rw [rowSq_smul, p.2.2.2 i₀, mul_one, Real.sqrt_sq (le_of_lt p.1.2)]
  have hcr : Continuous r := Real.continuous_sqrt.comp ((continuous_rowSq i₀).comp
    continuous_subtype_val)
  refine
    { toFun := fun X => (⟨r X, hr X⟩, normalize X)
      invFun := rescale
      left_inv := fun X => Subtype.ext ?_
      right_inv := fun p => Prod.ext (Subtype.ext (hrescale p)) (Subtype.ext ?_)
      continuous_toFun := (hcr.subtype_mk _).prodMk
        (((hcr.inv₀ fun X => (hr X).ne').smul continuous_subtype_val).subtype_mk _)
      continuous_invFun := ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  · change r X • ((r X)⁻¹ • X.1) = X.1
    rw [smul_smul, mul_inv_cancel₀ (hr X).ne', one_smul]
  · change (r (rescale p))⁻¹ • (p.1.1 • p.2.1) = p.2.1
    rw [hrescale, smul_smul, inv_mul_cancel₀ (ne_of_gt p.1.2), one_smul]

private noncomputable def scaleComponents {k n d : ℕ} (A : Mat k n) (i₀ : Fin n) :
    ConnectedComponents (solutions d A) ≃ ConnectedComponents (unitSolutions (d := d) A) := by
  let e := scaleHomeomorph (d := d) A i₀
  haveI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩⟩
  have hf : Topology.IsQuotientMap (Prod.snd ∘ e) :=
    isQuotientMap_snd.comp e.isQuotientMap
  apply (hf.isCoinducing.connectedComponentsHomeomorph ?_).toEquiv
  intro y
  have : ConnectedSpace (Ioi (0 : ℝ)) := isConnected_iff_connectedSpace.mp isConnected_Ioi
  have hm : Continuous (fun t : Ioi (0 : ℝ) => e.symm (t, y)) :=
    e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have he : (Prod.snd ∘ e) ⁻¹' {y} = (fun t : Ioi (0 : ℝ) => e.symm (t, y)) '' univ := by
    ext X
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, mem_image,
      mem_univ, true_and]
    constructor
    · intro h
      exact ⟨(e X).1, by rw [← h, Prod.eta, e.symm_apply_apply]⟩
    · rintro ⟨t, rfl⟩
      simp
  rw [he]
  exact isConnected_univ.image _ hm.continuousOn

private lemma sdp_counterexample :
    ∃ (k n d : ℕ) (A : Mat k n), 0 < n ∧ 0 < d ∧
      (∃ G, gramFeasible A G) ∧ solutions d A = ∅ := by
  let A : Mat 1 3 := !![1, 1, 1]
  let B : Mat 3 3 := !![1, -1, 0; 0, 1, -1; -1, 0, 1]
  let G : Mat 3 3 := (1 / 2 : ℝ) • gram B
  have hAB : A * B = 0 := by
    ext i j
    fin_cases i
    fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨1, 3, 1, A, by decide, by decide, ⟨G, ?_⟩, ?_⟩
  · refine ⟨(gram_psd B).smul (by norm_num : (0 : ℝ) ≤ 1 / 2), ?_, ?_⟩
    · intro i
      change (1 / 2 : ℝ) * gram B i i = 1
      rw [gram_diag]
      fin_cases i <;> norm_num [B, rowSq, Fin.sum_univ_succ]
    · simp [G, gram, Matrix.mul_smul, ← Matrix.mul_assoc, hAB]
  · apply Set.eq_empty_iff_forall_notMem.2
    intro X hX
    obtain ⟨hAX, s, hs, hX⟩ := hX
    have hsq (i : Fin 3) : (X i 0) ^ 2 = s := by simpa using hX i
    have h0 : X 0 0 ≠ 0 := by
      intro h
      have h' := hsq 0
      simp [h] at h'
      exact hs.ne' h'.symm
    have hsign (i : Fin 3) : X i 0 = X 0 0 ∨ X i 0 = - X 0 0 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq i).trans (hsq 0).symm)
    have hsum : X 0 0 + X 1 0 + X 2 0 = 0 := by
      have h := congr_fun (congr_fun hAX 0) 0
      simpa [A, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc] using h
    rcases hsign 1 with h₁ | h₁ <;> rcases hsign 2 with h₂ | h₂ <;>
      rw [h₁, h₂] at hsum <;> exact h0 (by linarith)

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def erow {n d : ℕ} (X : Mat n d) (i : Fin n) : E d := WithLp.toLp 2 (X i)

private lemma inner_erow {n d : ℕ} (X : Mat n d) (i j : Fin n) :
    ⟪erow X i, erow X j⟫_ℝ = gram X j i := by
  simpa only [erow, gram, conjTranspose_eq_transpose_of_trivial] using
    (inner_matrix_row_row X X i j)

private lemma transpose_lin_basis {n d : ℕ} (X : Mat n d) (i : Fin n) :
    Xᵀ.toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ i) = erow X i := by
  rw [EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply, PiLp.ofLp_single,
    Matrix.mulVec_single_one]
  rfl

private lemma row_mem_range {n d : ℕ} (X : Mat n d) (i : Fin n) :
    erow X i ∈ LinearMap.range Xᵀ.toEuclideanLin :=
  ⟨_, transpose_lin_basis X i⟩

private lemma finrank_range_transpose {n d : ℕ} (X : Mat n d) :
    finrank ℝ (LinearMap.range Xᵀ.toEuclideanLin) = X.rank := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.rank_eq_finrank_range_toLin,
    Matrix.rank_transpose]

private lemma row_mul_transpose {n d : ℕ} (X : Mat n d) (Q : Mat d d) (i : Fin n) :
    erow (X * Qᵀ) i = Q.toEuclideanLin (erow X i) := by
  apply WithLp.ofLp_injective 2
  change (X * Qᵀ) i = Q *ᵥ X i
  ext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

open scoped MatrixOrder in
private lemma exists_square_gram_factor {n : ℕ} {G : Mat n n} (hG : G.PosSemidef) :
    ∃ R : Mat n n, gram R = G := by
  have hn : (0 : Mat n n) ≤ G := hG.nonneg
  obtain ⟨R, hR⟩ := (CStarAlgebra.nonneg_iff_eq_mul_star_self (a := G)).mp hn
  exact ⟨R, by
    simpa only [gram, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hR.symm⟩

private noncomputable def embedEuclidean (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {d : ℕ} (h : finrank ℝ W ≤ d) :
    W →ₗᵢ[ℝ] E d := by
  let b := stdOrthonormalBasis ℝ W
  let j : Fin (finrank ℝ W) ↪ Fin d := Fin.castLEEmb h
  let v : Fin (finrank ℝ W) → E d := (EuclideanSpace.basisFun (Fin d) ℝ) ∘ j
  have hv : Orthonormal ℝ v := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp j j.injective
  let f := b.toBasis.constr ℝ v
  have hf : Orthonormal ℝ (f ∘ b.toBasis) := by
    simpa only [f, Function.comp_def, Basis.constr_basis] using hv
  exact f.isometryOfOrthonormal b.orthonormal hf

/-- An isometric embedding of the span of the rows gives a factor with only `d` columns. -/
private lemma exists_gram_factor {n d : ℕ} {G : Mat n n} (hG : G.PosSemidef)
    (hd : G.rank ≤ d) : ∃ X : Mat n d, gram X = G := by
  obtain ⟨R, hR⟩ := exists_square_gram_factor hG
  let S := LinearMap.range Rᵀ.toEuclideanLin
  have hS : finrank ℝ S ≤ d := by
    change finrank ℝ (LinearMap.range Rᵀ.toEuclideanLin) ≤ d
    rwa [finrank_range_transpose, ← gram_rank, hR]
  let e := embedEuclidean S hS
  let X : Mat n d := of fun i => WithLp.ofLp (e ⟨erow R i, row_mem_range R i⟩)
  have hX (i : Fin n) : erow X i = e ⟨erow R i, row_mem_range R i⟩ := rfl
  use X
  calc
    gram X = gram R := by
      ext i j
      rw [← inner_erow X j i, ← inner_erow R j i, hX, hX]
      exact e.inner_map_map _ _
    _ = G := hR

private lemma sqnorm_transpose_lin {n d : ℕ} (X : Mat n d) (z : E n) :
    ‖Xᵀ.toEuclideanLin z‖ ^ 2 = ⟪z, (gram X).toEuclideanLin z⟫_ℝ := by
  have h : (Xᵀ.toEuclideanLin).adjoint = X.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial X,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint]
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, h, gram,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Equal Gram matrices give an isometry of the row spans, which extends to the ambient space. -/
private lemma exists_row_isometry {n d : ℕ} {X Y : Mat n d} (h : gram X = gram Y) :
    ∃ e : E d ≃ₗᵢ[ℝ] E d, ∀ i, e (erow X i) = erow Y i := by
  let F := Xᵀ.toEuclideanLin
  let H := Yᵀ.toEuclideanLin
  have hn (z : E n) : ‖F z‖ = ‖H z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖Xᵀ.toEuclideanLin z‖ ^ 2 = ‖Yᵀ.toEuclideanLin z‖ ^ 2
    rw [sqnorm_transpose_lin, sqnorm_transpose_lin, h]
  have hk : LinearMap.ker F ≤ LinearMap.ker H := by
    intro z hz
    rw [LinearMap.mem_ker, ← norm_eq_zero, ← hn, LinearMap.mem_ker.1 hz, norm_zero]
  let L := ((LinearMap.ker F).liftQ H hk).comp F.quotKerEquivRange.symm.toLinearMap
  have hL (z : E n) : L ⟨F z, LinearMap.mem_range_self F z⟩ = H z := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  let f : LinearMap.range F →ₗᵢ[ℝ] E d := ⟨L, by
    intro v
    obtain ⟨z, hz⟩ := v.2
    have hv : (⟨F z, LinearMap.mem_range_self F z⟩ : LinearMap.range F) = v := Subtype.ext hz
    rw [← hv, hL]
    exact (hn z).symm⟩
  let e := LinearIsometryEquiv.ofSurjective f.extend
    (LinearMap.surjective_of_injective (f := f.extend.toLinearMap) f.extend.injective)
  refine ⟨e, fun i => ?_⟩
  rw [← transpose_lin_basis X i, ← transpose_lin_basis Y i]
  let z := EuclideanSpace.basisFun (Fin n) ℝ i
  change f.extend (F z) = H z
  change f.extend (↑(⟨F z, LinearMap.mem_range_self F z⟩ : LinearMap.range F)) = H z
  rw [LinearIsometry.extend_apply]
  exact hL z

private noncomputable def isoMat {d : ℕ} (e : E d ≃ₗᵢ[ℝ] E d) : Mat d d :=
  Matrix.toEuclideanLin.symm e.toLinearMap

@[simp] private lemma isoMat_toLin {d : ℕ} (e : E d ≃ₗᵢ[ℝ] E d) :
    (isoMat e).toEuclideanLin = e.toLinearMap := by
  simp [isoMat]

@[simp] private lemma isoMat_one {d : ℕ} : isoMat (1 : E d ≃ₗᵢ[ℝ] E d) = 1 := by
  apply Matrix.toEuclideanLin.injective
  simp only [isoMat_toLin, Matrix.toLpLin_one]
  rfl

private lemma isoMat_mul {d : ℕ} (e f : E d ≃ₗᵢ[ℝ] E d) :
    isoMat (e * f) = isoMat e * isoMat f := by
  apply Matrix.toEuclideanLin.injective
  simp only [isoMat_toLin, Matrix.toLpLin_mul_same]
  rfl

private lemma isoMat_orthogonal {d : ℕ} (e : E d ≃ₗᵢ[ℝ] E d) :
    (isoMat e)ᵀ * isoMat e = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, isoMat_toLin, Matrix.toLpLin_one]
  exact e.toLinearIsometry.adjoint_comp_self'

private lemma isoMat_det {d : ℕ} (e : E d ≃ₗᵢ[ℝ] E d) :
    (isoMat e).det = LinearMap.det e.toLinearMap := by
  rw [← isoMat_toLin e, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private lemma mul_isoMat_of_rows {n d : ℕ} {X Y : Mat n d} {e : E d ≃ₗᵢ[ℝ] E d}
    (he : ∀ i, e (erow X i) = erow Y i) : X * (isoMat e)ᵀ = Y := by
  ext i j
  have h := row_mul_transpose X (isoMat e) i
  rw [isoMat_toLin] at h
  change erow (X * (isoMat e)ᵀ) i = e (erow X i) at h
  rw [he i] at h
  exact congr_fun (congrArg WithLp.ofLp h) j

private def orthoLevel (d : ℕ) (s : ℝ) : Set (Mat d d) :=
  {Q | Qᵀ * Q = 1 ∧ Q.det = s}

private lemma one_mem_orthoLevel (d : ℕ) : (1 : Mat d d) ∈ orthoLevel d 1 := by
  simp [orthoLevel]

private lemma orthoLevel_mul {d : ℕ} {a b : ℝ} :
    orthoLevel d a * orthoLevel d b ⊆ orthoLevel d (a * b) := by
  rintro _ ⟨P, hP, Q, hQ, rfl⟩
  refine ⟨?_, by rw [Matrix.det_mul, hP.2, hQ.2]⟩
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Qᵀ, hP.1, Matrix.mul_one,
    hQ.1]

private lemma det_orthogonal {d : ℕ} {Q : Mat d d} (h : Qᵀ * Q = 1) :
    Q.det = 1 ∨ Q.det = -1 := by
  apply mul_self_eq_one_iff.mp
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
    congrArg Matrix.det h

private noncomputable def reflect {d : ℕ} (v : E d) : E d ≃ₗᵢ[ℝ] E d :=
  (ℝ ∙ v)ᗮ.reflection

@[simp] private lemma reflect_zero {d : ℕ} : reflect (0 : E d) = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  change (ℝ ∙ (0 : E d))ᗮ.reflection x = x
  apply reflection_mem_subspace_eq_self
  simp

private lemma det_reflect {d : ℕ} {v : E d} (hv : v ≠ 0) : (isoMat (reflect v)).det = -1 := by
  rw [isoMat_det, reflect, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv, pow_one]

private lemma reflect_mul_self {d : ℕ} (v : E d) :
    isoMat (reflect v) * isoMat (reflect v) = 1 := by
  rw [← isoMat_mul, reflect, reflection_mul_reflection, isoMat_one]

private lemma reflect_matrix_formula {d : ℕ} (v : E d) :
    isoMat (reflect v) = 1 - (2 / ‖v‖ ^ 2 : ℝ) • Matrix.vecMulVec v.ofLp v.ofLp := by
  have h : (reflect v).toLinearMap = LinearMap.id -
      (2 / ‖v‖ ^ 2 : ℝ) • (InnerProductSpace.rankOne ℝ v v).toLinearMap := by
    apply LinearMap.ext
    intro x
    change (reflect v) x = x - (2 / ‖v‖ ^ 2 : ℝ) • (⟪v, x⟫_ℝ • v)
    rw [reflect, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      neg_sub, two_smul ℕ, ← two_smul ℝ, smul_smul, smul_smul]
    congr 2
    change 2 * (⟪v, x⟫_ℝ / ‖v‖ ^ 2) = 2 / ‖v‖ ^ 2 * ⟪v, x⟫_ℝ
    ring
  rw [isoMat, h, map_sub, map_smul, Matrix.toLpLin_symm_id,
    InnerProductSpace.symm_toEuclideanLin_rankOne]
  rfl

private lemma continuousOn_reflect {d : ℕ} :
    ContinuousOn (fun v : E d => isoMat (reflect v)) {0}ᶜ := by
  simp_rw [reflect_matrix_formula]
  have h : Continuous (WithLp.ofLp : E d → Fin d → ℝ) := PiLp.continuous_ofLp _ _
  have hq : ContinuousOn (fun v : E d => (2 : ℝ) / ‖v‖ ^ 2) {0}ᶜ :=
    continuousOn_const.div (continuous_norm.pow 2).continuousOn
      (fun v hv => pow_ne_zero 2 (norm_ne_zero_iff.mpr (by simpa using hv)))
  exact continuousOn_const.sub (hq.smul (h.matrix_vecMulVec h).continuousOn)

private lemma joined_reflections {d : ℕ} (hd : 0 < d) {v w : E d} (hv : v ≠ 0) (hw : w ≠ 0) :
    JoinedIn (orthoLevel d (-1)) (isoMat (reflect v)) (isoMat (reflect w)) := by
  by_cases h : 1 < d
  · have hr : 1 < Module.rank ℝ (E d) := one_lt_rank_of_one_lt_finrank (by simpa using h)
    have hp := (isPathConnected_compl_singleton_of_one_lt_rank hr (0 : E d)).joinedIn
      v (by simpa using hv) w (by simpa using hw)
    apply (hp.map_continuousOn continuousOn_reflect).mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨isoMat_orthogonal _, det_reflect (by simpa using hx)⟩
  · have hd₁ : d = 1 := by omega
    have hspan (x : E d) (hx : x ≠ 0) : ℝ ∙ x = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hx, finrank_euclideanSpace_fin, hd₁]
    have heq : reflect v = reflect w := by simp only [reflect, hspan v hv, hspan w hw]
    rw [← heq]
    exact JoinedIn.refl ⟨isoMat_orthogonal _, det_reflect hv⟩

/-- In the reflection factorization of a determinant-one isometry, move each nonzero
normal to the same fixed vector. The resulting product is the identity. -/
private lemma joined_isoMat {d : ℕ} (hd : 0 < d) (e : E d ≃ₗᵢ[ℝ] E d)
    (he : (isoMat e).det = 1) : JoinedIn (orthoLevel d 1) 1 (isoMat e) := by
  obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := E d)).mp
    (by simpa using hd)
  let R := isoMat (reflect w)
  have hlist (l : List (E d)) :
      ∃ Q : Mat d d, (Q = 1 ∨ Q = R) ∧
        JoinedIn (orthoLevel d (isoMat (l.map reflect).prod).det)
          (isoMat (l.map reflect).prod) Q := by
    induction l with
    | nil =>
      refine ⟨1, Or.inl rfl, ?_⟩
      simpa using JoinedIn.refl (one_mem_orthoLevel d)
    | cons v l ih =>
      obtain ⟨Q, hQ, hp⟩ := ih
      simp only [List.map_cons, List.prod_cons, isoMat_mul, Matrix.det_mul]
      by_cases hv : v = 0
      · subst v
        simpa only [reflect_zero, isoMat_one, Matrix.det_one, Matrix.one_mul, one_mul] using
          ⟨Q, hQ, hp⟩
      · refine ⟨R * Q, ?_, ?_⟩
        · rcases hQ with rfl | rfl
          · exact Or.inr (Matrix.mul_one R)
          · exact Or.inl (reflect_mul_self w)
        · rw [det_reflect hv]
          exact ((joined_reflections hd hv hw).mul hp).mono orthoLevel_mul
  obtain ⟨l, _, hl⟩ := e.reflections_generate_dim
  change e = (l.map reflect).prod at hl
  rw [hl] at he ⊢
  obtain ⟨Q, hQ, hp⟩ := hlist l
  rw [he] at hp
  rcases hQ with rfl | rfl
  · exact hp.symm
  · have hc : R.det = 1 := hp.target_mem.2
    change (isoMat (reflect w)).det = 1 at hc
    rw [det_reflect hw] at hc
    norm_num at hc

private lemma exists_nonzero_minor {n d : ℕ} (X : Mat n d) (h : X.rank = d) :
    ∃ I : Fin d → Fin n, minor X I ≠ 0 := by
  have hdim : finrank ℝ (Submodule.span ℝ (range X.row)) = d :=
    X.rank_eq_finrank_span_row.symm.trans h
  have hrows := Submodule.exists_fun_fin_finrank_span_eq ℝ (range X.row)
  rw [hdim] at hrows
  obtain ⟨v, hv, _, hi⟩ := hrows
  choose I hI using hv
  have hi' : LinearIndependent ℝ (X.submatrix I id).row := by
    have he : (X.submatrix I id).row = v := funext hI
    exact he ▸ hi
  exact ⟨I, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hi')).ne_zero⟩

/-- Equal signed minors force determinant one in full rank. In smaller rank a reflection
in the orthogonal complement of the rows can change the sign while fixing every row. -/
private lemma exists_oriented_row_isometry {n d : ℕ} {X Y : Mat n d}
    (hg : gram X = gram Y) (hm : minor X = minor Y) :
    ∃ e : E d ≃ₗᵢ[ℝ] E d, (isoMat e).det = 1 ∧ X * (isoMat e)ᵀ = Y := by
  obtain ⟨e, he⟩ := exists_row_isometry hg
  have hXY := mul_isoMat_of_rows he
  rcases det_orthogonal (isoMat_orthogonal e) with hdet | hdet
  · exact ⟨e, hdet, hXY⟩
  · have hz (I : Fin d → Fin n) : minor X I = 0 := by
      have h := congr_fun hm I
      rw [← hXY, minor_mul, Matrix.det_transpose, hdet] at h
      linarith
    have hrank : X.rank < d :=
      lt_of_le_of_ne X.rank_le_width fun h => by
        obtain ⟨I, hI⟩ := exists_nonzero_minor X h
        exact hI (hz I)
    let S := LinearMap.range Xᵀ.toEuclideanLin
    have hS : S ≠ ⊤ := by
      intro h
      have hdim : finrank ℝ S = X.rank := finrank_range_transpose X
      rw [h, finrank_top, finrank_euclideanSpace_fin] at hdim
      exact hrank.ne hdim.symm
    obtain ⟨v, hv, hv₀⟩ := Sᗮ.ne_bot_iff.mp (fun h => hS (Submodule.orthogonal_eq_bot_iff.mp h))
    have hfix (i : Fin n) : reflect v (erow X i) = erow X i :=
      reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr
        (hv _ (row_mem_range X i)))
    refine ⟨e * reflect v, ?_, mul_isoMat_of_rows fun i => ?_⟩
    · rw [isoMat_mul, Matrix.det_mul, hdet, det_reflect hv₀]
      norm_num
    · change e (reflect v (erow X i)) = erow Y i
      rw [hfix, he]

private lemma gram_mul_orthogonal {n d : ℕ} (X : Mat n d) {Q : Mat d d} (h : Qᵀ * Q = 1) :
    gram (X * Qᵀ) = gram X := by
  rw [gram, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc X, h, Matrix.mul_one, gram]

private lemma unitSolution_mul_orthogonal {k n d : ℕ} {A : Mat k n} {X : Mat n d}
    (hX : X ∈ unitSolutions A) {Q : Mat d d} (hQ : Qᵀ * Q = 1) :
    X * Qᵀ ∈ unitSolutions A :=
  ⟨by rw [← Matrix.mul_assoc, hX.1, Matrix.zero_mul],
    fun i => by rw [← gram_diag, gram_mul_orthogonal X hQ, gram_diag, hX.2 i]⟩

private lemma eq_or_eq_neg_of_mul_eq {ι : Type*} (f g : ι → ℝ)
    (h : ∀ i j, f i * f j = g i * g j) : f = g ∨ f = -g := by
  by_cases hg : ∃ i, g i ≠ 0
  · obtain ⟨i, hi⟩ := hg
    rcases mul_self_eq_mul_self_iff.mp (h i i) with hpos | hneg
    · left
      funext j
      apply mul_left_cancel₀ hi
      simpa only [hpos] using h i j
    · right
      funext j
      apply mul_left_cancel₀ (neg_ne_zero.mpr hi)
      calc
        (-g i) * f j = g i * g j := by simpa only [hneg] using h i j
        _ = (-g i) * (-g j) := (neg_mul_neg _ _).symm
  · left
    funext j
    have hj : g j = 0 := not_ne_iff.mp fun h' => hg ⟨j, h'⟩
    have hh := h j j
    rw [hj, mul_zero] at hh
    exact (mul_self_eq_zero.mp hh).trans hj.symm

private lemma toOriented_surjective {k n d : ℕ} (A : Mat k n) (hd : 0 < d) :
    Function.Surjective (toOriented (d := d) A) := by
  rintro ⟨⟨G, u⟩, h⟩
  obtain ⟨hG, hr, hm⟩ := h
  obtain ⟨X, hX⟩ := exists_gram_factor hG.1 hr
  have hunit : X ∈ unitSolutions A := by
    refine ⟨mul_eq_zero_of_mul_gram_eq_zero (hX.symm ▸ hG.2.2), fun i => ?_⟩
    rw [← gram_diag, hX]
    exact hG.2.1 i
  have hu : ∀ I J, u I * u J = minor X I * minor X J := fun I J =>
    (hm I J).trans (hX ▸ det_gram_minor X I J)
  rcases eq_or_eq_neg_of_mul_eq u (minor X) hu with hpos | hneg
  · exact ⟨⟨X, hunit⟩, Subtype.ext (Prod.ext hX hpos.symm)⟩
  · obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := E d)).mp
      (by simpa using hd)
    let Q := isoMat (reflect v)
    have hQ : Qᵀ * Q = 1 := isoMat_orthogonal _
    refine ⟨⟨X * Qᵀ, unitSolution_mul_orthogonal hunit hQ⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (gram_mul_orthogonal X hQ).trans hX
    · funext I
      change minor (X * Qᵀ) I = u I
      rw [minor_mul, Matrix.det_transpose, det_reflect hv, hneg]
      simp

/-- Every oriented Gram fiber is the image of the identity path component of the
determinant-one orthogonal matrices acting on a chosen representative. -/
private lemma toOriented_connected_fibers {k n d : ℕ} (A : Mat k n) (hd : 0 < d)
    (g : orientedGrams d A) : IsConnected ((toOriented A) ⁻¹' {g}) := by
  obtain ⟨X, hX⟩ := toOriented_surjective A hd g
  let C := pathComponentIn (orthoLevel d 1) (1 : Mat d d)
  have hC (Q : C) : Q.1 ∈ orthoLevel d 1 := pathComponentIn_subset Q.2
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
    (isPathConnected_pathComponentIn (one_mem_orthoLevel d)).isConnected
  let f (Q : C) : unitSolutions A :=
    ⟨X.1 * Q.1ᵀ, unitSolution_mul_orthogonal X.2 (hC Q).1⟩
  have hcf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_const.matrix_mul continuous_subtype_val.matrix_transpose
  have he : range f = toOriented A ⁻¹' {g} := by
    ext Y
    change (∃ Q, f Q = Y) ↔ toOriented A Y = g
    constructor
    · rintro ⟨Q, rfl⟩
      rw [← hX]
      apply Subtype.ext
      refine Prod.ext (gram_mul_orthogonal X.1 (hC Q).1) ?_
      funext I
      change minor (X.1 * Q.1ᵀ) I = minor X.1 I
      rw [minor_mul, Matrix.det_transpose, (hC Q).2, mul_one]
    · intro hY
      have h := congrArg Subtype.val (hX.trans hY.symm)
      have hg : gram X.1 = gram Y.1 := congrArg Prod.fst h
      have hm : minor X.1 = minor Y.1 := congrArg Prod.snd h
      obtain ⟨e, hdet, hXY⟩ := exists_oriented_row_isometry hg hm
      exact ⟨⟨isoMat e, joined_isoMat hd e hdet⟩, Subtype.ext hXY⟩
  rw [← he]
  exact isConnected_range hcf

private noncomputable def orientedComponents {k n d : ℕ} (A : Mat k n) (hd : 0 < d) :
    ConnectedComponents (unitSolutions (d := d) A) ≃ ConnectedComponents (orientedGrams d A) := by
  haveI : CompactSpace (unitSolutions (d := d) A) :=
    isCompact_iff_compactSpace.mp (compact_unitSolutions A)
  have hc := continuous_toOriented (d := d) A
  have hf := hc.isClosedMap.isQuotientMap hc (toOriented_surjective A hd)
  exact (hf.isCoinducing.connectedComponentsHomeomorph (toOriented_connected_fibers A hd)).toEquiv

end OMA.MO497272

open OMA.MO497272

theorem OMA.solution : type_of% @OMA.S_mo_497272.main := by
  constructor
  · intro k n d A hn hd
    exact ⟨(scaleComponents (d := d) A ⟨0, hn⟩).trans (orientedComponents A hd)⟩
  · exact sdp_counterexample
