import OMAStatements.S_arxiv_2405_00947

open OMA.S_arxiv_2405_00947
open scoped InnerProductSpace Matrix

lemma charging_inner_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Vec n) (v : Vec m) :
    ⟪v, M.toEuclideanLin u⟫_ℝ = ⟪M.transpose.toEuclideanLin v, u⟫_ℝ := by
  have hM : M.transpose.toEuclideanLin =
      LinearMap.adjoint (M.toEuclideanLin : Vec n →ₗ[ℝ] Vec m) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [hM]
  exact (LinearMap.adjoint_inner_left (M.toEuclideanLin : Vec n →ₗ[ℝ] Vec m) u v).symm

lemma charging_quadratic_gradient {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (hL : L.transpose = L) {f : Vec n → Vec m} {F : Vec n →L[ℝ] Vec m}
    {x : Vec n} (hf : HasFDerivAt f F x) (g : Vec n)
    (hg : ∀ v : Vec n, ⟪L.toEuclideanLin (f x), F v⟫_ℝ = ⟪g, v⟫_ℝ) :
    HasGradientAt (fun y => ⟪f y, L.toEuclideanLin (f y)⟫_ℝ) ((2 : ℝ) • g) x := by
  let A : Vec m →L[ℝ] Vec m :=
    (L.toEuclideanLin : Vec m →ₗ[ℝ] Vec m).toContinuousLinearMap
  have hLf : HasFDerivAt (fun y => L.toEuclideanLin (f y)) (A.comp F) x := by
    exact A.hasFDerivAt.comp x hf
  have hderiv :
      (fderivInnerCLM ℝ (f x, L.toEuclideanLin (f x))).comp (F.prod (A.comp F)) =
        InnerProductSpace.toDual ℝ (Vec n) ((2 : ℝ) • g) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    change ⟪f x, L.toEuclideanLin (F v)⟫_ℝ + ⟪F v, L.toEuclideanLin (f x)⟫_ℝ =
      (2 : ℝ) * ⟪g, v⟫_ℝ
    have hsymm : ⟪f x, L.toEuclideanLin (F v)⟫_ℝ =
        ⟪L.toEuclideanLin (f x), F v⟫_ℝ := by
      simpa only [hL] using charging_inner_transpose L (F v) (f x)
    rw [hsymm, real_inner_comm (L.toEuclideanLin (f x)) (F v), hg v, two_mul]
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [← hderiv]
  exact HasFDerivAt.inner ℝ hf hLf

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  constructor
  · have hLT : L.transpose = L := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.isHermitian.eq
    let B : Vec n →L[ℝ] Vec m :=
      (B₂.toEuclideanLin : Vec n →ₗ[ℝ] Vec m).toContinuousLinearMap
    have hf : HasFDerivAt (fun ε : Vec n => B₁ + B₂.toEuclideanLin ε) B 0 := by
      exact B.hasFDerivAt.const_add B₁
    have hzero : B₁ + B₂.toEuclideanLin (0 : Vec n) = B₁ := by
      change B₁ + (B₂.toEuclideanLin : Vec n →ₗ[ℝ] Vec m) 0 = B₁
      rw [map_zero, add_zero]
    unfold gramianObjective
    refine charging_quadratic_gradient L hLT hf
      (B₂.transpose.toEuclideanLin (L.toEuclideanLin B₁)) ?_
    intro v
    change ⟪L.toEuclideanLin (B₁ + B₂.toEuclideanLin (0 : Vec n)), B₂.toEuclideanLin v⟫_ℝ =
      ⟪B₂.transpose.toEuclideanLin (L.toEuclideanLin B₁), v⟫_ℝ
    rw [hzero]
    exact charging_inner_transpose B₂ v (L.toEuclideanLin B₁)
  · have hD : (Matrix.diagonal β).transpose = Matrix.diagonal β :=
      (Matrix.isSymm_diagonal β).eq
    have hf : HasFDerivAt (fun y : Vec n => y - demand)
        (ContinuousLinearMap.id ℝ (Vec n)) current :=
      (hasFDerivAt_id (𝕜 := ℝ) current).sub_const demand
    unfold incentiveObjective
    exact charging_quadratic_gradient (Matrix.diagonal β) hD hf
      ((Matrix.diagonal β).toEuclideanLin (current - demand)) (fun _ => rfl)
