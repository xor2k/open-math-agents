import OMAStatements.S_mo_421110

open Bundle Filter Manifold Module
open scoped BigOperators ContDiff Topology
open OMA.S_mo_421110

namespace OMA.Mo421110

private noncomputable def detSign (r : ℝ) : ℤ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

private lemma detSign_mul (r t : ℝ) : detSign (r * t) = detSign r * detSign t := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;>
    rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [detSign, hr, ht, hr.not_gt, ht.not_gt, mul_pos_of_neg_of_neg hr ht]
  · simp [detSign]
  · have h := mul_neg_of_neg_of_pos hr ht
    simp [detSign, hr, ht, hr.not_gt, h, h.not_gt]
  · simp [detSign]
  · simp [detSign]
  · simp [detSign]
  · have h := mul_neg_of_pos_of_neg hr ht
    simp [detSign, hr, ht, ht.not_gt, h, h.not_gt]
  · simp [detSign]
  · simp [detSign, hr, ht, mul_pos hr ht]

private lemma sign_coprod
    {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (b : Basis (Fin 2) ℝ U) (c : Basis (Fin 2) ℝ V) (a : Basis (Fin 4) ℝ W)
    (A : U →ₗ[ℝ] W) (B : V →ₗ[ℝ] W) (D : U →ₗ[ℝ] V) :
    localSign ((b.prod b).reindex finSumFinEquiv) a
        (A.coprod (A + B.comp D)) =
      localSign ((b.prod c).reindex finSumFinEquiv) a (A.coprod B) * localSign b c D := by
  let T : U × U →ₗ[ℝ] U × V :=
    (LinearMap.id.coprod LinearMap.id).prod (D.comp (LinearMap.snd ℝ U U))
  have hT : (A.coprod B).comp T = A.coprod (A + B.comp D) := by
    apply LinearMap.ext
    intro p
    simp [T, LinearMap.coprod_apply, map_add, add_assoc]
  have hM : LinearMap.toMatrix (b.prod b) (b.prod c) T =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 (LinearMap.toMatrix b c D) := by
    ext i j
    cases i <;> cases j <;>
      simp [T, LinearMap.toMatrix_apply, Basis.prod_apply, Basis.prod_repr_inl,
        Basis.prod_repr_inr, Basis.repr_self, LinearMap.coprod_apply, Matrix.one_apply,
        Finsupp.single_apply, eq_comm]
  have hR : LinearMap.toMatrix ((b.prod b).reindex finSumFinEquiv)
      ((b.prod c).reindex finSumFinEquiv) T =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (LinearMap.toMatrix (b.prod b) (b.prod c) T) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.reindex_apply]
  have hdet : (LinearMap.toMatrix ((b.prod b).reindex finSumFinEquiv)
      ((b.prod c).reindex finSumFinEquiv) T).det = (LinearMap.toMatrix b c D).det := by
    rw [hR, Matrix.det_reindex_self, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  change detSign _ = detSign _ * detSign _
  rw [← hT, LinearMap.toMatrix_comp _ ((b.prod c).reindex finSumFinEquiv),
    Matrix.det_mul, hdet, detSign_mul]

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace Plane S] [ChartedSpace (EuclideanHalfSpace 4) X]
  {N : S → Type*} [∀ x, AddCommGroup (N x)] [∀ x, Module ℝ (N x)]
  [TopologicalSpace (TotalSpace Plane N)] [∀ x, TopologicalSpace (N x)]
  [FiberBundle Plane N] [VectorBundle ℝ Plane N]

private noncomputable def bundleParam (x : S) (p : S × Plane) : TotalSpace Plane N :=
  TotalSpace.mk' Plane p.1 ((trivializationAt Plane N x).symmL ℝ p.1 p.2)

omit [ChartedSpace Plane S] in
private lemma param_zero (x y : S) :
    bundleParam (N := N) x (y, 0) = TotalSpace.mk' Plane y (0 : N y) := by
  simp [bundleParam]

private lemma smooth_param (x : S) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (bundleParam (N := N) x) (x, 0) := by
  let e := trivializationAt Plane N x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt Plane N x
  refine contMDiffAt_totalSpace.mpr ⟨contMDiffAt_fst, ?_⟩
  apply contMDiffAt_snd.congr_of_eventuallyEq
  have h : ∀ᶠ p : S × Plane in 𝓝 (x, (0 : Plane)), p.1 ∈ e.baseSet :=
    continuous_fst.continuousAt.eventually (e.open_baseSet.mem_nhds hx)
  filter_upwards [h] with p hp
  change (e (TotalSpace.mk' Plane p.1 (e.symmL ℝ p.1 p.2))).2 = p.2
  rw [e.symmL_apply hp, e.apply_mk_symm hp]

omit [ChartedSpace Plane S] in
private lemma param_section {x y : S} {v : N y}
    (hy : y ∈ (trivializationAt Plane N x).baseSet) :
    bundleParam (N := N) x (y, ((trivializationAt Plane N x) (TotalSpace.mk' Plane y v)).2) =
      TotalSpace.mk' Plane y v := by
  unfold bundleParam
  rw [Trivialization.symmL_apply _ hy, Trivialization.symm_apply_apply_mk _ hy]

omit [ChartedSpace Plane S] in
private lemma coord_zero (x : S) :
    ((trivializationAt Plane N x) (TotalSpace.mk' Plane x (0 : N x))).2 = 0 := by
  let e := trivializationAt Plane N x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt Plane N x
  have he := e.apply_mk_symm hx (0 : Plane)
  rw [← e.symmL_apply (R := ℝ) hx, map_zero] at he
  exact congrArg Prod.snd he

private lemma push_derivative
    (f : S → X) (tube : OpenPartialHomeomorph (TotalSpace Plane N) X)
    (htube : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ tube tube.source)
    (hzero : ∀ y, TotalSpace.mk' Plane y (0 : N y) ∈ tube.source ∧
      tube (TotalSpace.mk' Plane y (0 : N y)) = f y)
    (s : (y : S) → N y)
    (hs : ContMDiff (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun y ↦ TotalSpace.mk' Plane y (s y)))
    {x : S} (hx : s x = 0) (u : Plane) :
    mfderiv (𝓡 2) (𝓡∂ 4) (fun y ↦ tube (TotalSpace.mk' Plane y (s y))) x u =
      Add.add (α := EuclideanSpace ℝ (Fin 4)) (mfderiv (𝓡 2) (𝓡∂ 4) f x u)
        (mfderiv (𝓡 2) (𝓡∂ 4)
          (fun v : Plane ↦ tube (TotalSpace.mk' Plane x
            ((trivializationAt Plane N x).symmL ℝ x v))) 0 (sectionDerivative s x u)) := by
  let k : S → Plane := fun y ↦
    ((trivializationAt Plane N x) (TotalSpace.mk' Plane y (s y))).2
  have hk0 : k x = 0 := by
    change ((trivializationAt Plane N x) (TotalSpace.mk' Plane x (s x))).2 = 0
    rw [hx, coord_zero]
  have hk : MDifferentiableAt (𝓡 2) (𝓡 2) k x :=
    ((contMDiffAt_section x).mp hs.contMDiffAt).mdifferentiableAt (by simp)
  have hkD : HasMFDerivAt (𝓡 2) (𝓡 2) k x (sectionDerivative s x) := hk.hasMFDerivAt
  let F : S × Plane → X := tube ∘ bundleParam (N := N) x
  have hmem : bundleParam (N := N) x (x, 0) ∈ tube.source := by
    rw [param_zero]
    exact (hzero x).1
  have hF : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x, 0) :=
    ((htube.contMDiffAt (tube.open_source.mem_nhds hmem)).comp (x, 0)
      (smooth_param (N := N) x)).mdifferentiableAt (by simp)
  let D : Plane × Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x, 0)
  have hFD : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x, 0) D := hF.hasMFDerivAt
  have hFD' : HasMFDerivAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (x, k x) D := by
    rw [hk0]
    exact hFD
  have hid := hasMFDerivAt_id (I := 𝓡 2) x
  have hzeroD := hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡 2) (0 : Plane) x
  have hconstD := hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡 2) x (0 : Plane)
  have hvid := hasMFDerivAt_id (I := 𝓡 2) (0 : Plane)
  have hgraph : (fun y ↦ tube (TotalSpace.mk' Plane y (s y))) =ᶠ[𝓝 x]
      (fun y ↦ F (y, k y)) := by
    let e := trivializationAt Plane N x
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt Plane N x)]
      with y hy
    change tube (TotalSpace.mk' Plane y (s y)) = tube (bundleParam x (y, k y))
    rw [param_section hy]
  have hbase : f = fun y ↦ F (y, 0) := by
    funext y
    change f y = tube (bundleParam x (y, 0))
    rw [param_zero, (hzero y).2]
  have hg := (hFD'.comp x (hid.prodMk hkD)).mfderiv
  have hf := (hFD.comp x (hid.prodMk hzeroD)).mfderiv
  have hv := (hFD.comp (0 : Plane) (hconstD.prodMk hvid)).mfderiv
  have hg' := hgraph.mfderiv_eq.trans hg
  have hf' : mfderiv (𝓡 2) (𝓡∂ 4) f x =
      D.comp ((ContinuousLinearMap.id ℝ Plane).prod (0 : Plane →L[ℝ] Plane)) := by
    exact (hbase ▸ rfl : mfderiv (𝓡 2) (𝓡∂ 4) f x =
      mfderiv (𝓡 2) (𝓡∂ 4) (fun y ↦ F (y, 0)) x).trans hf
  have hsum : D (u, sectionDerivative s x u) =
      Add.add (α := EuclideanSpace ℝ (Fin 4)) (D (u, 0)) (D (0, sectionDerivative s x u)) := by
    simpa using! D.map_add (u, 0) (0, sectionDerivative s x u)
  exact (congrArg (fun L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦ L u) hg').trans
    (hsum.trans (congrArg₂ (Add.add (α := EuclideanSpace ℝ (Fin 4)))
      (congrArg (fun L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦ L u) hf'.symm)
      (congrArg (fun L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦ L (sectionDerivative s x u))
        hv.symm)))

end OMA.Mo421110

open OMA.Mo421110 in
theorem OMA.solution : type_of% @OMA.S_mo_421110.main := by
  intro S X _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ _ _ _ _ oS oX
    f hf hf_interior tube htube_smooth htube_inverse htube_interior htube_zero
    s hs_smooth hs_small hs_transverse
  let g : S → X := fun y ↦ tube (TotalSpace.mk' Plane y (s y))
  change intersectionNumber oS oX f g = normalChernNumber oS oX f tube s ∨
    intersectionNumber oS oX f g = -normalChernNumber oS oX f tube s
  left
  let e : {x : S // s x = 0} → {p : S × S // f p.1 = g p.2} := fun z ↦
    ⟨(z.val, z.val), by
      change f z.val = tube (TotalSpace.mk' Plane z.val (s z.val))
      rw [z.property, (htube_zero z.val).2]⟩
  have he : Function.Bijective e := by
    constructor
    · intro z w h
      exact Subtype.ext (congrArg (fun p : {p : S × S // f p.1 = g p.2} ↦ p.val.1) h)
    · rintro ⟨⟨x, y⟩, h⟩
      have hy : TotalSpace.mk' Plane y (s y) ∈ tube.source := by
        simpa using hs_small y 1 (by simp)
      have hxy : TotalSpace.mk' Plane x (0 : N x) = TotalSpace.mk' Plane y (s y) :=
        tube.injOn (htube_zero x).1 hy ((htube_zero x).2.trans h)
      have hbase : x = y := congrArg (fun p : TotalSpace Plane N ↦ p.proj) hxy
      subst y
      have hz : s x = 0 := (TotalSpace.mk_injective x hxy).symm
      exact ⟨⟨x, hz⟩, rfl⟩
  unfold intersectionNumber normalChernNumber
  symm
  refine finsum_eq_of_bijective e he (fun z ↦ ?_)
  let x := z.val
  let b : Basis (Fin 2) ℝ Plane := orientedBasis (oS.fiber x)
  let c : Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let a : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := orientedBasis (oX.fiber (f x))
  let A : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv (𝓡 2) (𝓡∂ 4) f x).toLinearMap
  let B : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 2) (𝓡∂ 4)
      (fun v : Plane ↦ tube (TotalSpace.mk' Plane x
        ((trivializationAt Plane N x).symmL ℝ x v))) 0).toLinearMap
  let D : Plane →ₗ[ℝ] Plane := (sectionDerivative s x).toLinearMap
  let G : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv (𝓡 2) (𝓡∂ 4) g x).toLinearMap
  have hG : G = A + B.comp D := by
    apply LinearMap.ext
    intro u
    exact push_derivative f tube htube_smooth htube_zero s hs_smooth z.property u
  change localSign ((b.prod c).reindex finSumFinEquiv) a (A.coprod B) * localSign b c D =
    localSign ((b.prod b).reindex finSumFinEquiv) a (A.coprod G)
  rw [hG]
  exact (sign_coprod b c a A B D).symm
