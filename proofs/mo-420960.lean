import OMAStatements.S_mo_420960

open scoped BigOperators

namespace CurvatureProof

open OMA.S_mo_420960

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {θ : L ≃ₗ⁅ℝ⁆ L}

private noncomputable abbrev K : LinearMap.BilinForm ℝ L := -killingForm ℝ L

private theorem ksym (x y : L) : K x y = K y x := by
  change -(killingForm ℝ L x y) = -(killingForm ℝ L y x)
  rw [show killingForm ℝ L x y = killingForm ℝ L y x from
    LieModule.traceForm_comm ℝ L L x y]

private theorem kinv (x y z : L) : K ⁅x, y⁆ z = K x ⁅y, z⁆ := by
  change -(killingForm ℝ L ⁅x, y⁆ z) = -(killingForm ℝ L x ⁅y, z⁆)
  rw [show killingForm ℝ L ⁅x, y⁆ z = killingForm ℝ L x ⁅y, z⁆ from
    LieModule.traceForm_apply_lie_apply ℝ L L x y z]

private theorem kpos (hk : ∀ a : L, a ≠ 0 → killingForm ℝ L a a < 0)
    {a : L} (ha : a ≠ 0) : 0 < K a a := by
  change 0 < -(killingForm ℝ L a a)
  exact neg_pos.mpr (hk a ha)

private theorem fixed_bracket (x y : tangentSpace θ) :
    θ ⁅x.val, y.val⁆ = ⁅x.val, y.val⁆ := by
  have hx : θ x.val + x.val = 0 := x.property
  have hy : θ y.val + y.val = 0 := y.property
  rw [LieEquiv.map_lie, eq_neg_of_add_eq_zero_left hx,
    eq_neg_of_add_eq_zero_left hy, neg_lie, lie_neg, neg_neg]

private def triple (x y z : tangentSpace θ) : tangentSpace θ :=
  isotropyAction θ ⁅x.val, y.val⁆ (fixed_bracket x y) z

private theorem triple_cycle (x y z : tangentSpace θ) :
    triple x y z + triple y z x + triple z x y = 0 := by
  apply Subtype.ext
  change ⁅⁅x.val, y.val⁆, z.val⁆ + ⁅⁅y.val, z.val⁆, x.val⁆ +
    ⁅⁅z.val, x.val⁆, y.val⁆ = 0
  have h := leibniz_lie x.val y.val z.val
  rw [← lie_skew x.val ⁅y.val, z.val⁆, ← lie_skew y.val ⁅x.val, z.val⁆,
    ← lie_skew x.val z.val, neg_lie, neg_neg] at h
  calc
    _ = (⁅⁅x.val, y.val⁆, z.val⁆ + ⁅⁅z.val, x.val⁆, y.val⁆) +
        ⁅⁅y.val, z.val⁆, x.val⁆ := by abel
    _ = 0 := by rw [← h, neg_add_cancel]

private theorem pair_swap {V : Type*} (R : V → V → V → V → ℝ)
    (h₁ : ∀ x y z w, R y x z w = -R x y z w)
    (h₂ : ∀ x y z w, R x y w z = -R x y z w)
    (hc : ∀ x y z w, R x y z w + R y z x w + R z x y w = 0)
    (x y z w : V) : R x y z w = R z w x y := by
  have hxy := hc x y z w
  have hxw := hc x y w z
  have hxz := hc x z w y
  have hyz := hc y z w x
  rw [h₁ x z y w] at hxy
  rw [h₂ x y z w, h₁ x w y z] at hxw
  rw [h₂ x z y w, h₁ x w z y, h₂ x w y z, neg_neg] at hxz
  rw [h₂ y z x w, h₂ z w x y, h₁ y w z x, h₂ y w x z, neg_neg] at hyz
  linarith only [hxy, hxw, hxz, hyz]

private theorem curv_swap (g : LinearMap.BilinForm ℝ (tangentSpace θ))
    (hg : isSymmetricMetric θ g) (x y z w : tangentSpace θ) :
    curvaturePairing θ g x y z w = curvaturePairing θ g z w x y := by
  let R := fun x y z w : tangentSpace θ => g (triple x y z) w
  have hswap (x y z w : tangentSpace θ) : curvaturePairing θ g x y z w = R x y z w := by
    change -g (triple x y w) z = g (triple x y z) w
    have h := hg.2.2 ⁅x.val, y.val⁆ (fixed_bracket x y) w z
    change g (triple x y w) z + g w (triple x y z) = 0 at h
    rw [hg.1 w (triple x y z)] at h
    linarith only [h]
  rw [hswap, hswap]
  apply pair_swap R
  · intro a b c d
    have h : triple b a c = -triple a b c := by
      apply Subtype.ext
      change ⁅⁅b.val, a.val⁆, c.val⁆ = -⁅⁅a.val, b.val⁆, c.val⁆
      rw [← lie_skew b.val a.val, neg_lie]
    change g (triple b a c) d = -g (triple a b c) d
    rw [h, map_neg, LinearMap.neg_apply]
  · intro a b c d
    have h := hg.2.2 ⁅a.val, b.val⁆ (fixed_bracket a b) d c
    change g (triple a b d) c + g d (triple a b c) = 0 at h
    rw [hg.1 d (triple a b c)] at h
    change g (triple a b d) c = -g (triple a b c) d
    linarith only [h]
  · intro a b c d
    change g (triple a b c) d + g (triple b c a) d + g (triple c a b) d = 0
    simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply]
      using congrArg (fun v => g v d) (triple_cycle a b c)

private theorem curv_killing (g : LinearMap.BilinForm ℝ (tangentSpace θ))
    (hg : isSymmetricMetric θ g) (T : tangentSpace θ →ₗ[ℝ] tangentSpace θ)
    (hT : ∀ z w, K (T z).val w.val = g z w)
    (x y z w : tangentSpace θ) :
    curvaturePairing θ g x y z w = K ⁅x.val, y.val⁆ ⁅(T z).val, w.val⁆ := by
  change -g (triple x y w) z = _
  rw [hg.1 (triple x y w) z, ← hT]
  change -K (T z).val ⁅⁅x.val, y.val⁆, w.val⁆ = _
  rw [← lie_skew ⁅x.val, y.val⁆ w.val, map_neg, neg_neg, ← kinv]
  exact ksym _ _

private abbrev formCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) : InnerProductSpace.Core ℝ V where
  inner x y := B x y
  conj_inner_symm x y := by simpa using hs y x
  re_inner_nonneg x := by
    change 0 ≤ B x x
    by_cases h : x = 0
    · simp [h]
    · exact (hp x h).le
  add_left x y z := by simp
  smul_left x y r := by
    change B (r • x) y = r * B x y
    simp [smul_eq_mul]
  definite x h := by
    by_contra hn
    exact (ne_of_gt (hp x hn)) h

private theorem weighted_nonneg {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : ∀ v, 0 ≤ B v v) (c : ι → V) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i j, a i * B (c i) (c j) = a j * B (c i) (c j)) :
    0 ≤ B (∑ i, c i) (∑ i, a i • c i) := by
  have hentry (i j : ι) :
      a j * B (c i) (c j) = Real.sqrt (a j) * (Real.sqrt (a i) * B (c i) (c j)) := by
    by_cases hz : B (c i) (c j) = 0
    · simp [hz]
    · have he := mul_right_cancel₀ hz (hc i j)
      rw [he, ← mul_assoc, Real.mul_self_sqrt (ha j)]
  have heq : B (∑ i, c i) (∑ i, a i • c i) =
      B (∑ i, Real.sqrt (a i) • c i) (∑ i, Real.sqrt (a i) • c i) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hentry i j
  rw [heq]
  exact hB _

private theorem prove [FiniteDimensional ℝ L]
    (hk : ∀ a : L, a ≠ 0 → killingForm ℝ L a a < 0)
    (g : LinearMap.BilinForm ℝ (tangentSpace θ)) (hg : isSymmetricMetric θ g)
    (n : ℕ) (x y : Fin n → tangentSpace θ) :
    0 ≤ ∑ i, ∑ j, curvaturePairing θ g (x i) (y i) (x j) (y j) := by
  classical
  let V := tangentSpace θ
  let B : LinearMap.BilinForm ℝ V := K.restrict V
  have Bsym (v w : V) : B v w = B w v := ksym v.val w.val
  have Bpos (v : V) (hv : v ≠ 0) : 0 < B v v :=
    kpos hk (fun h => hv (Subtype.ext h))
  have Bnd : B.Nondegenerate := by
    constructor
    · intro v h
      by_contra hv
      exact (ne_of_gt (Bpos v hv)) (h v)
    · intro v h
      by_contra hv
      exact (ne_of_gt (Bpos v hv)) (h v)
  let T : V →ₗ[ℝ] V := (B.toDual Bnd).symm.toLinearMap.comp g
  have hT (v w : V) : K (T v).val w.val = g v w :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := Bnd) (g v) w
  let core := formCore B Bsym Bpos
  let _ : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ core
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hTs : T.IsSymmetric := by
    intro v w
    change B (T v) w = B v (T w)
    exact (hT v w).trans <| (hg.1 v w).trans <| (hT w v).symm.trans (Bsym _ _)
  let d := Module.finrank ℝ V
  let b : Module.Basis (Fin d) ℝ V := (hTs.eigenvectorBasis rfl).toBasis
  let a : Fin d → ℝ := hTs.eigenvalues rfl
  have he (k : Fin d) : T (b k) = a k • b k := hTs.apply_eigenvectorBasis rfl k
  have hapos (k : Fin d) : 0 ≤ a k := by
    have hv := hg.2.1 (b k) (b.ne_zero k)
    rw [← hT, he] at hv
    change 0 < B (a k • b k) (b k) at hv
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hv
    exact (pos_of_mul_pos_left hv (Bpos _ (b.ne_zero k)).le).le
  let v (i : Fin n) (k : Fin d) : V := b.repr (x i) k • b k
  let F (i : Fin n) (k : Fin d) : L := ⁅(v i k).val, (y i).val⁆
  let c (k : Fin d) : L := ∑ i, F i k
  have hv (i : Fin n) (k : Fin d) : T (v i k) = a k • v i k := by
    simp only [v, map_smul, he, smul_smul, mul_comm]
  have hsum (i : Fin n) : ∑ k, v i k = x i := b.sum_repr (x i)
  have hc₁ : ∑ k, c k = ∑ i, ⁅(x i).val, (y i).val⁆ := by
    unfold c
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hsum i]
    change _ = ⁅V.subtype (∑ k, v i k), (y i).val⁆
    rw [map_sum, sum_lie]
    simp only [F, Submodule.subtype_apply]
  have hc₂ : ∑ k, a k • c k = ∑ i, ⁅(T (x i)).val, (y i).val⁆ := by
    simp only [c, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hsum i, map_sum]
    change _ = ⁅V.subtype (∑ k, T (v i k)), (y i).val⁆
    rw [map_sum, sum_lie]
    simp only [hv, Submodule.subtype_apply, Submodule.coe_smul, smul_lie, F]
  have hentry (i j : Fin n) (k l : Fin d) :
      a k * K (F i k) (F j l) = a l * K (F i k) (F j l) := by
    have h := curv_swap g hg (v i k) (y i) (v j l) (y j)
    simp only [curv_killing g hg T hT, hv, Submodule.coe_smul, smul_lie, map_smul,
      smul_eq_mul] at h
    change a l * K (F i k) (F j l) = a k * K (F j l) (F i k) at h
    rw [ksym (F j l) (F i k)] at h
    exact h.symm
  have horth (k l : Fin d) : a k * K (c k) (c l) = a l * K (c k) (c l) := by
    simp only [c, map_sum, LinearMap.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => hentry j i k l
  have hn := weighted_nonneg K (fun z : L => by
    by_cases hz : z = 0
    · simp [hz]
    · exact (kpos hk hz).le) c a hapos horth
  rw [hc₁, hc₂] at hn
  simp only [curv_killing g hg T hT]
  rw [Finset.sum_comm]
  simpa only [map_sum, LinearMap.sum_apply] using hn

end CurvatureProof

theorem OMA.solution : type_of% @OMA.S_mo_420960.main := by
  intro L _ _ _ θ _ hk g hg n x y
  exact CurvatureProof.prove hk g hg n x y
