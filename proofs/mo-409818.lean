import OMAStatements.S_mo_409818
open OMA.S_mo_409818
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Quadric409818

open MvPolynomial HomogeneousLocalization

abbrev P := MvPolynomial (Fin 8) ℤ

def qv {R : Type*} [CommRing R] (x : Fin 8 → R) : R :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
    - x 0 * x 1 - x 0 * x 2 - x 2 * x 3 - x 0 * x 4 - x 4 * x 5 - x 5 * x 6 - x 6 * x 7

noncomputable def q : P := qv X
noncomputable abbrev G := homogeneousSubmodule (Fin 8) ℤ

noncomputable instance : GradedAlgebra G := MvPolynomial.gradedAlgebra

lemma q_hom : q ∈ G 2 := by
  apply (mem_homogeneousSubmodule _ _).mpr
  unfold q qv
  have hs (i : Fin 8) : (X i ^ 2 : P).IsHomogeneous 2 := (isHomogeneous_X ℤ i).pow 2
  have hm (i j : Fin 8) : (X i * X j : P).IsHomogeneous 2 :=
    (isHomogeneous_X ℤ i).mul (isHomogeneous_X ℤ j)
  exact (((((((((((((((hs 0).add (hs 1)).add (hs 2)).add (hs 3)).add (hs 4)).add (hs 5)).add (hs 6)).add (hs 7)).sub (hm 0 1)).sub (hm 0 2)).sub (hm 2 3)).sub (hm 0 4)).sub (hm 4 5)).sub (hm 5 6)).sub (hm 6 7))

noncomputable def J : Ideal P := Ideal.span {q}
abbrev A := P ⧸ J
noncomputable abbrev π : P →ₐ[ℤ] A := Ideal.Quotient.mkₐ ℤ J

lemma J_hom : J.IsHomogeneous G :=
  Ideal.homogeneous_span G _ (by
    intro x hx
    have : x = q := hx
    subst x
    exact ⟨2, q_hom⟩)

noncomputable def D (i : ℕ) : Submodule ℤ A := (G i).map π.toLinearMap

lemma mem_D {i : ℕ} {a : A} : a ∈ D i ↔ ∃ p ∈ G i, π p = a :=
  Submodule.mem_map

instance : SetLike.GradedMonoid D where
  one_mem := mem_D.mpr ⟨1, SetLike.one_mem_graded G, map_one π⟩
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨p, hp, rfl⟩ := mem_D.mp ha
    obtain ⟨r, hr, rfl⟩ := mem_D.mp hb
    exact mem_D.mpr ⟨p * r, SetLike.mul_mem_graded hp hr, map_mul π p r⟩

noncomputable def componentMap (i : ℕ) : G i →+ D i where
  toFun p := ⟨π p, mem_D.mpr ⟨p, p.property, rfl⟩⟩
  map_zero' := by ext; simp
  map_add' p r := by ext; simp

noncomputable def predecomp : P →+ DirectSum ℕ (fun i => D i) :=
  (DirectSum.map componentMap).comp (DirectSum.decomposeAddEquiv G).toAddMonoidHom

lemma predecomp_zero {p : P} (hp : p ∈ J) : predecomp p = 0 := by
  ext i
  rw [show predecomp p = DirectSum.map componentMap (DirectSum.decompose G p) from rfl,
    DirectSum.map_apply]
  change π _ = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (J_hom.mem_iff.mp hp i)

noncomputable def decomp : A →+ DirectSum ℕ (fun i => D i) :=
  QuotientAddGroup.lift J.toAddSubgroup predecomp (fun _ h => predecomp_zero h)

lemma predecomp_hom {i : ℕ} {p : P} (hp : p ∈ G i) :
    predecomp p = DirectSum.of (fun i => D i) i ⟨π p, mem_D.mpr ⟨p, hp, rfl⟩⟩ := by
  change DirectSum.map componentMap (DirectSum.decompose G p) = _
  rw [DirectSum.decompose_of_mem G hp, DirectSum.map_of]
  rfl

noncomputable instance : GradedRing D := by
  let e := DirectSum.coeAddMonoidHom D
  refine { (inferInstance : SetLike.GradedMonoid D) with
    toDecomposition := DirectSum.Decomposition.ofAddHom D decomp ?_ ?_ }
  · ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change e (predecomp p) = π p
    have H : e.comp (DirectSum.map componentMap) =
        π.toRingHom.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom G) := by
      apply DirectSum.addHom_ext
      intro i x
      simp [e, componentMap]
    change (e.comp (DirectSum.map componentMap)) (DirectSum.decompose G p) = _
    rw [H]
    exact congrArg π (DirectSum.Decomposition.left_inv (ℳ := G) p)
  · apply DirectSum.addHom_ext
    intro i a
    obtain ⟨p, hp, he⟩ := mem_D.mp a.property
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    change decomp a.val = _
    rw [← he]
    change predecomp p = _
    rw [predecomp_hom hp]
    exact congrArg (DirectSum.of (fun i => D i) i) (Subtype.ext he)

def gv {R : Type*} [CommRing R] (x : Fin 8 → R) : Fin 8 → R :=
  ![(x 0 + x 0 - x 1 - x 2 - x 4), (x 1 + x 1 - x 0), (x 2 + x 2 - x 0 - x 3), (x 3 + x 3 - x 2), (x 4 + x 4 - x 0 - x 5), (x 5 + x 5 - x 4 - x 6), (x 6 + x 6 - x 5 - x 7), (x 7 + x 7 - x 6)]

noncomputable def g (i : Fin 8) : P := gv X i

lemma g_hom (i : Fin 8) : g i ∈ G 1 := by
  have hx (j : Fin 8) : (X j : P).IsHomogeneous 1 := isHomogeneous_X ℤ j
  fin_cases i
  · exact ((((hx 0).add (hx 0)).sub (hx 1)).sub (hx 2)).sub (hx 4)
  · exact ((hx 1).add (hx 1)).sub (hx 0)
  · exact (((hx 2).add (hx 2)).sub (hx 0)).sub (hx 3)
  · exact ((hx 3).add (hx 3)).sub (hx 2)
  · exact (((hx 4).add (hx 4)).sub (hx 0)).sub (hx 5)
  · exact (((hx 5).add (hx 5)).sub (hx 4)).sub (hx 6)
  · exact (((hx 6).add (hx 6)).sub (hx 5)).sub (hx 7)
  · exact ((hx 7).add (hx 7)).sub (hx 6)

lemma gv_eq_zero {R : Type*} [CommRing R] {x : Fin 8 → R}
    (h : ∀ i, gv x i = 0) : ∀ i, x i = 0 := by
  have h0 : x 0 + x 0 - x 1 - x 2 - x 4 = 0 := h 0
  have h1 : x 1 + x 1 - x 0 = 0 := h 1
  have h2 : x 2 + x 2 - x 0 - x 3 = 0 := h 2
  have h3 : x 3 + x 3 - x 2 = 0 := h 3
  have h4 : x 4 + x 4 - x 0 - x 5 = 0 := h 4
  have h5 : x 5 + x 5 - x 4 - x 6 = 0 := h 5
  have h6 : x 6 + x 6 - x 5 - x 7 = 0 := h 6
  have h7 : x 7 + x 7 - x 6 = 0 := h 7
  intro i
  fin_cases i
  · change x 0 = 0
    linear_combination 30 * h0 + 15 * h1 + 20 * h2 + 10 * h3 + 24 * h4 + 18 * h5 + 12 * h6 + 6 * h7
  · change x 1 = 0
    linear_combination 15 * h0 + 8 * h1 + 10 * h2 + 5 * h3 + 12 * h4 + 9 * h5 + 6 * h6 + 3 * h7
  · change x 2 = 0
    linear_combination 20 * h0 + 10 * h1 + 14 * h2 + 7 * h3 + 16 * h4 + 12 * h5 + 8 * h6 + 4 * h7
  · change x 3 = 0
    linear_combination 10 * h0 + 5 * h1 + 7 * h2 + 4 * h3 + 8 * h4 + 6 * h5 + 4 * h6 + 2 * h7
  · change x 4 = 0
    linear_combination 24 * h0 + 12 * h1 + 16 * h2 + 8 * h3 + 20 * h4 + 15 * h5 + 10 * h6 + 5 * h7
  · change x 5 = 0
    linear_combination 18 * h0 + 9 * h1 + 12 * h2 + 6 * h3 + 15 * h4 + 12 * h5 + 8 * h6 + 4 * h7
  · change x 6 = 0
    linear_combination 12 * h0 + 6 * h1 + 8 * h2 + 4 * h3 + 10 * h4 + 8 * h5 + 6 * h6 + 3 * h7
  · change x 7 = 0
    linear_combination 6 * h0 + 3 * h1 + 4 * h2 + 2 * h3 + 5 * h4 + 4 * h5 + 3 * h6 + 2 * h7

lemma qv_rat {x : Fin 8 → ℚ} (h : qv x = 0) : ∀ i, x i = 0 := by
  have hsum : 120 * qv x = 2 * x 0 ^ 2 + 30 * (2*x 1-x 0)^2 +
      10 * (3*x 2-2*x 0)^2 + 30 * (2*x 3-x 2)^2 +
      3 * (5*x 4-4*x 0)^2 + 5 * (4*x 5-3*x 4)^2 +
      10 * (3*x 6-2*x 5)^2 + 30 * (2*x 7-x 6)^2 := by unfold qv; ring
  rw [h, mul_zero] at hsum
  have hs0 : x 0 ^ 2 = 0 := by
    nlinarith only [hsum, sq_nonneg (x 0), sq_nonneg (2*x 1-x 0), sq_nonneg (3*x 2-2*x 0),
      sq_nonneg (2*x 3-x 2), sq_nonneg (5*x 4-4*x 0), sq_nonneg (4*x 5-3*x 4),
      sq_nonneg (3*x 6-2*x 5), sq_nonneg (2*x 7-x 6)]
  have h0 : x 0 = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using hs0)
  have hs : (2*x 1-x 0)^2 = 0 ∧ (3*x 2-2*x 0)^2 = 0 ∧
      (2*x 3-x 2)^2 = 0 ∧ (5*x 4-4*x 0)^2 = 0 ∧
      (4*x 5-3*x 4)^2 = 0 ∧ (3*x 6-2*x 5)^2 = 0 ∧
      (2*x 7-x 6)^2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hsum, sq_nonneg (x 0), sq_nonneg (2*x 1-x 0), sq_nonneg (3*x 2-2*x 0),
        sq_nonneg (2*x 3-x 2), sq_nonneg (5*x 4-4*x 0), sq_nonneg (4*x 5-3*x 4),
        sq_nonneg (3*x 6-2*x 5), sq_nonneg (2*x 7-x 6)]
  rcases hs with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  have H (a : ℚ) (ha : a^2 = 0) : a = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using ha)
  have e1 := H _ h1
  have e2 := H _ h2
  have e3 := H _ h3
  have e4 := H _ h4
  have e5 := H _ h5
  have e6 := H _ h6
  have e7 := H _ h7
  intro i
  fin_cases i
  · change x 0 = 0
    linarith only [h0,e1,e2,e3,e4,e5,e6,e7]
  · change x 1 = 0
    linarith only [h0,e1,e2,e3,e4,e5,e6,e7]
  · change x 2 = 0
    linarith only [h0,e1,e2,e3,e4,e5,e6,e7]
  · change x 3 = 0
    linarith only [h0,e1,e2,e3,e4,e5,e6,e7]
  · change x 4 = 0
    linarith only [h0,e1,e2,e3,e4,e5,e6,e7]
  · change x 5 = 0
    linarith only [h0,e1,e2,e3,e4,e5,e6,e7]
  · change x 6 = 0
    linarith only [h0,e1,e2,e3,e4,e5,e6,e7]
  · change x 7 = 0
    linarith only [h0,e1,e2,e3,e4,e5,e6,e7]

lemma map_qv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin 8 → R) :
    f (qv x) = qv (fun i => f (x i)) := by simp [qv]

lemma map_gv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Fin 8 → R) (i : Fin 8) : f (gv x i) = gv (fun j => f (x j)) i := by
  fin_cases i <;> simp [gv]

lemma q_update {R : Type*} [CommRing R] (x : Fin 8 → R) (i : Fin 8) (d : R) :
    qv (Function.update x i (x i + d)) = qv x + d * gv x i + d ^ 2 := by
  fin_cases i <;> simp [qv, gv] <;> ring

lemma aeval_q {R : Type*} [CommRing R] (x : Fin 8 → R) :
    aeval x q = qv x := by simp [q, qv]

lemma aeval_g {R : Type*} [CommRing R] (x : Fin 8 → R) (i : Fin 8) :
    aeval x (g i) = gv x i := by
  simpa [g, Function.comp_def] using map_gv (aeval x : P →ₐ[ℤ] R).toRingHom X i

lemma π_q : π q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

noncomputable def pLift {R : Type*} [CommRing R] (x : Fin 8 → R)
    (h : qv x = 0) : A →ₐ[ℤ] R :=
  Ideal.Quotient.liftₐ J (aeval x) (by
    intro p hp
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hp
    rw [ha, map_mul, aeval_q, h, zero_mul])

@[simp] lemma pLift_π {R : Type*} [CommRing R] (x : Fin 8 → R)
    (h : qv x = 0) (p : P) : pLift x h (π p) = aeval x p := rfl

noncomputable abbrev grad (i : Fin 8) : A := π (g i)
lemma grad_mem (i : Fin 8) : grad i ∈ D 1 := mem_D.mpr ⟨_, g_hom i, rfl⟩

abbrev Cht (i : Fin 8) := Away D (grad i)
abbrev Loc (i : Fin 8) := Localization.Away (grad i)

noncomputable def xc (i j : Fin 8) : Cht i :=
  Away.mk D (grad_mem i) 1 (π (X j)) (mem_D.mpr ⟨_, isHomogeneous_X ℤ j, rfl⟩)

noncomputable def invG (i : Fin 8) : Loc i := IsLocalization.Away.invSelf (grad i)

lemma xc_val (i j : Fin 8) :
    (xc i j).val = (algebraMap A (Loc i)) (π (X j)) * invG i := by
  rw [xc, Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  symm
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  change invG i * (algebraMap A (Loc i)) (grad i ^ 1) = _
  rw [pow_one, mul_comm, map_one]
  exact IsLocalization.Away.mul_invSelf (S := Loc i) (grad i)

lemma aeval_scale {R : Type*} [CommRing R] (f : ℤ →+* R) (x : Fin 8 → R) (u : R)
    {p : P} {n : ℕ} (h : p.IsHomogeneous n) :
    eval₂ f (fun j => x j * u) p = eval₂ f x p * u ^ n := by
  classical
  simp only [eval₂_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have H : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp hd)
  have hu : (∏ j ∈ d.support, u ^ d j) = u ^ n := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, H]
  simp only [mul_pow, Finset.prod_mul_distrib, hu, mul_assoc]

lemma eval_chart_val (i : Fin 8) {p : P} {n : ℕ} (hp : p.IsHomogeneous n) :
    (aeval (xc i) p).val = (algebraMap A (Loc i)) (π p) * invG i ^ n := by
  let v : Cht i →+* Loc i := algebraMap _ _
  have E : v.comp (aeval (xc i)).toRingHom =
      eval₂Hom (algebraMap ℤ (Loc i)) (fun j => (algebraMap A (Loc i)) (π (X j)) * invG i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [v, map_intCast]
    · intro j
      change v (aeval (xc i) (X j)) = eval₂Hom _ _ (X j)
      rw [aeval_X]
      simpa [v, HomogeneousLocalization.algebraMap_apply] using xc_val i j
  have E' : (algebraMap A (Loc i)).comp π.toRingHom =
      eval₂Hom (algebraMap ℤ (Loc i)) (fun j => (algebraMap A (Loc i)) (π (X j))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [map_intCast]
    · intro j
      simp
  change (v.comp (aeval (xc i)).toRingHom) p = _
  rw [E]
  change eval₂ (algebraMap ℤ (Loc i)) (fun j => (algebraMap A (Loc i)) (π (X j)) * invG i) p = _
  trans eval₂ (algebraMap ℤ (Loc i)) (fun j => (algebraMap A (Loc i)) (π (X j))) p * invG i ^ n
  · exact aeval_scale _ _ _ hp
  · exact congrArg (· * invG i ^ n) (congrArg (fun f : P →+* Loc i => f p) E').symm

lemma xc_q (i : Fin 8) : qv (xc i) = 0 := by
  rw [← aeval_q]
  apply val_injective (Submonoid.powers (grad i))
  rw [eval_chart_val i (show q.IsHomogeneous 2 from q_hom), π_q, map_zero, zero_mul]
  exact (map_zero (algebraMap (Cht i) (Loc i))).symm

lemma xc_g (i : Fin 8) : gv (xc i) i = 1 := by
  rw [← aeval_g]
  apply val_injective (Submonoid.powers (grad i))
  rw [eval_chart_val i (show (g i).IsHomogeneous 1 from g_hom i), pow_one]
  exact (IsLocalization.Away.mul_invSelf (S := Loc i) (grad i)).trans
    (map_one (algebraMap (Cht i) (Loc i))).symm

lemma eval_chart_surj (i : Fin 8) : Function.Surjective (aeval (xc i) : P →ₐ[ℤ] Cht i) := by
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective D (grad_mem i) z
  have ha' : a ∈ D n := by simpa using ha
  obtain ⟨p, hp, rfl⟩ := mem_D.mp ha'
  refine ⟨p, val_injective (Submonoid.powers (grad i)) ?_⟩
  rw [Away.val_mk, Localization.mk_eq_mk', eval_chart_val i (show p.IsHomogeneous n from hp)]
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  change (algebraMap A (Loc i)) (π p) * invG i ^ n *
    (algebraMap A (Loc i)) (grad i ^ n) = _
  rw [map_pow, mul_assoc, ← mul_pow, mul_comm (invG i),
    show (algebraMap A (Loc i)) (grad i) * invG i = 1 from IsLocalization.Away.mul_invSelf (grad i), one_pow, mul_one]

lemma chart_sm (i : Fin 8) : Algebra.Smooth ℤ (Cht i) := by
  letI : Algebra.FiniteType ℤ (Cht i) := Algebra.FiniteType.of_surjective _ (eval_chart_surj i)
  letI : Algebra.FinitePresentation ℤ (Cht i) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.FormallySmooth.of_comp_surjective ?_, inferInstance⟩
  intro B _ aB I hI f
  have hB : aB = Ring.toIntAlgebra B := Subsingleton.elim _ _
  subst aB
  let m := Ideal.Quotient.mk I
  have sqI (b : B) (hb : m b = 0) : b ^ 2 = 0 := by
    have H := Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hb)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb)
    simpa [← pow_two, hI] using H
  choose x hx using fun j => Ideal.Quotient.mk_surjective (f (xc i j))
  change ∀ j, m (x j) = f (xc i j) at hx
  have Hq : m (qv x) = 0 := by
    rw [map_qv]
    simp_rw [hx]
    change qv (fun j => f.toRingHom (xc i j)) = 0
    rw [← map_qv f.toRingHom (xc i), xc_q, map_zero]
  have Hg : m (gv x i) = 1 := by
    rw [map_gv]
    simp_rw [hx]
    change gv (fun j => f.toRingHom (xc i j)) i = 1
    rw [← map_gv f.toRingHom (xc i), xc_g, map_one]
  let d := -qv x * (2 - gv x i)
  have Hd : m d = 0 := by simp [d, Hq]
  have Hinv : gv x i * (2 - gv x i) = 1 := by
    have h := sqI (gv x i - 1) (by simp [Hg])
    linear_combination -h
  let y := Function.update x i (x i + d)
  have hy (j : Fin 8) : m (y j) = f (xc i j) := by
    by_cases h : j = i
    · subst j
      simp [y, Hd, hx]
    · simp [y, h, hx]
  have yq : qv y = 0 := by
    rw [q_update, sqI d Hd, add_zero]
    unfold d
    rw [mul_assoc, mul_comm (2 - gv x i), Hinv, mul_one, add_neg_cancel]
  let k := (pLift y yq).toRingHom
  have kk : m (k (grad i)) = 1 := by
    change m (aeval y (g i)) = 1
    rw [aeval_g, map_gv]
    simp_rw [hy]
    change gv (fun j => f.toRingHom (xc i j)) i = 1
    rw [← map_gv f.toRingHom (xc i), xc_g, map_one]
  have ku : IsUnit (k (grad i)) := by
    apply isUnit_of_dvd_one
    refine ⟨2 - k (grad i), ?_⟩
    have h := sqI (k (grad i) - 1) (by simp [kk])
    linear_combination h
  let l : Loc i →+* B := IsLocalization.Away.lift (grad i) ku
  have ll (a : A) : l (algebraMap A (Loc i) a) = k a := IsLocalization.Away.lift_eq _ ku _
  let F := (l.comp (algebraMap (Cht i) (Loc i))).toIntAlgHom
  have Hinv' : m (l (invG i)) = 1 := by
    have h := congrArg (fun b => m (l b)) (IsLocalization.Away.mul_invSelf (S := Loc i) (grad i))
    simpa only [map_mul, ll, kk, one_mul, map_one, invG] using h
  have hf (j : Fin 8) : m (F (xc i j)) = f (xc i j) := by
    change m (l (xc i j).val) = _
    rw [xc_val, map_mul, ll, map_mul, Hinv', mul_one]
    change m (aeval y (X j)) = _
    rw [aeval_X]
    exact hy j
  refine ⟨F, ?_⟩
  have he : ((Ideal.Quotient.mkₐ ℤ I).comp F).comp (aeval (xc i)) =
      f.comp (aeval (xc i)) := by
    ext j
    simpa using hf j
  ext z
  obtain ⟨p, rfl⟩ := eval_chart_surj i z
  exact congrArg (fun φ : P →ₐ[ℤ] B ⧸ I => φ p) he

lemma q_eval0 : (aeval (fun _ : Fin 8 => (0 : ℤ))) q = 0 := by rw [aeval_q]; decide

def e0 (j : Fin 8) : ℤ := if j = 0 then 1 else 0
lemma q_eval1 : aeval e0 q = 1 := by rw [aeval_q]; decide

lemma q_ne : q ≠ 0 := by
  intro h
  have H := q_eval1
  rw [h, map_zero] at H
  exact zero_ne_one H

lemma q_nonunit : ¬ IsUnit q := by
  intro h
  have H := h.map (aeval (fun _ : Fin 8 => (0 : ℤ)))
  rw [q_eval0] at H
  exact not_isUnit_zero H

lemma hom_one_of (p : P) (hd : p.totalDegree = 1)
    (h0 : aeval (fun _ : Fin 8 => (0 : ℤ)) p = 0) : p.IsHomogeneous 1 := by
  have hh : p.coeff 0 = 0 := by
    change aeval (0 : Fin 8 → ℤ) p = 0 at h0
    rw [aeval_eq_eval, eval_zero] at h0
    exact h0
  have hs := sum_homogeneousComponent p
  rw [hd] at hs
  simp [Finset.sum_range_succ, hh] at hs
  rw [← hs]
  exact homogeneousComponent_isHomogeneous _ _

lemma lin_factor (p r : P) (hp : p.IsHomogeneous 1) (h : q = p * r) : False := by
  classical
  have hp' : p ∈ Submodule.span ℤ (Set.range (X : Fin 8 → P)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hp'
  let x : Fin 8 → ℚ := if c 0 = 0 then fun j => if j = 0 then 1 else 0
    else fun j => if j = 0 then (c 1 : ℚ) else if j = 1 then -(c 0 : ℚ) else 0
  have hx : aeval x p = 0 := by
    rw [← hc, map_sum]
    simp only [map_smul, aeval_X, zsmul_eq_mul, Fin.sum_univ_succ]
    by_cases h0 : c 0 = 0 <;> simp [x, h0] <;> ring
  have H := congrArg (aeval x) h
  rw [aeval_q, map_mul, hx, zero_mul] at H
  have e := qv_rat H
  by_cases h0 : c 0 = 0
  · have ee := e 0
    simp [x, h0] at ee
  · have ee := e 1
    simp [x, h0] at ee

lemma constant_factor (p r : P) (hp : p.totalDegree = 0) (h : q = p * r) :
    IsUnit p := by
  have he : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hp
  have H := congrArg (aeval e0) h
  rw [q_eval1, map_mul, he, aeval_C] at H
  have hu : IsUnit (p.coeff 0) := isUnit_of_dvd_one ⟨aeval e0 r, by simpa using H⟩
  rw [he]
  exact hu.map C

lemma q_prime : Prime q := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨q_nonunit, ?_⟩
  intro p r h
  have hp : p ≠ 0 := by rintro rfl; exact q_ne (by simpa using h)
  have hr : r ≠ 0 := by rintro rfl; exact q_ne (by simpa using h)
  have hd : p.totalDegree + r.totalDegree = 2 := by
    rw [← totalDegree_mul_of_isDomain hp hr, ← h]
    exact (show q.IsHomogeneous 2 from q_hom).totalDegree q_ne
  by_cases hp0 : p.totalDegree = 0
  · exact Or.inl (constant_factor p r hp0 h)
  by_cases hr0 : r.totalDegree = 0
  · exact Or.inr (constant_factor r p hr0 (h.trans (mul_comm _ _)))
  exfalso
  have H := congrArg (aeval (fun _ : Fin 8 => (0 : ℤ))) h
  rw [q_eval0, map_mul, eq_comm, mul_eq_zero] at H
  rcases H with H | H
  · exact lin_factor p r (hom_one_of p (by omega) H) h
  · exact lin_factor r p (hom_one_of r (by omega) H) (h.trans (mul_comm _ _))

instance : J.IsPrime := (Ideal.span_singleton_prime q_ne).mpr q_prime
instance : IsDomain A := Ideal.Quotient.isDomain J

lemma vars_span : Ideal.span (Set.range (fun j : Fin 8 => π (X j))) ≤ Ideal.span (Set.range grad) := by
  let L : Ideal A := Ideal.span (Set.range grad)
  let m := Ideal.Quotient.mk L
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply gv_eq_zero (x := fun j => m (π (X j))) _ j
  intro i
  have E := map_gv (R := P) (S := A ⧸ L) (m.comp π.toRingHom) X i
  exact E.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩))

lemma grad_covers : (HomogeneousIdeal.irrelevant D).toIdeal ≤ Ideal.span (Set.range grad) := by
  rw [HomogeneousIdeal.irrelevant_eq_span]
  rw [Ideal.span_le]
  intro a ha
  simp only [Set.mem_iUnion] at ha
  obtain ⟨n, hn, h⟩ := ha
  have H : a ∈ Ideal.span (Set.range (fun j : Fin 8 => π (X j))) ^ n := by
    obtain ⟨p, hp, rfl⟩ := mem_D.mp h
    apply (Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).mpr
    have e : (aeval (fun j : Fin 8 => π (X j)) : P →ₐ[ℤ] A) = π := by ext j; simp
    exact ⟨MvPolynomial.map (algebraMap ℤ A) p,
      (show p.IsHomogeneous n from hp).map _, by rw [MvPolynomial.eval_map, ← aeval_def, e]⟩
  exact vars_span (Ideal.pow_le_self (by omega) H)

noncomputable abbrev cover : (Proj D).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan D grad grad_mem (fun _ => by decide) grad_covers

noncomputable abbrev chart (i : Fin 8) : Spec (CommRingCat.of (Cht i)) ⟶ Proj D :=
  Proj.awayι D _ (grad_mem i) (by decide)

noncomputable def baseMap : Proj D ⟶ Spec (CommRingCat.of ℤ) :=
  Proj.toSpecZero D ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ (D 0)))

lemma base_iso : IsIso (CommRingCat.ofHom (algebraMap ℤ (D 0))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (algebraMap ℤ (D 0))
  constructor
  · intro a b hab
    have h := congrArg (fun z : D 0 => pLift (fun _ => (0 : ℤ)) (by simp [qv]) z.val) hab
    change pLift (fun _ => (0 : ℤ)) _ (algebraMap ℤ A a) =
      pLift (fun _ => (0 : ℤ)) _ (algebraMap ℤ A b) at h
    rwa [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self] at h
  · rintro ⟨a, ha⟩
    obtain ⟨p, hp, rfl⟩ := mem_D.mp ha
    have he := (totalDegree_eq_zero_iff_eq_C (p := p)).mp (by
      have hp' : p.IsHomogeneous 0 := hp
      by_cases h : p = 0
      · rw [h]; exact totalDegree_zero
      · exact hp'.totalDegree h)
    refine ⟨p.coeff 0, Subtype.ext ?_⟩
    change algebraMap ℤ A (p.coeff 0) = π p
    rw [← π.commutes, MvPolynomial.algebraMap_eq, ← he]

lemma base_proper : IsProper baseMap := by
  haveI : Algebra.FiniteType ℤ A := Algebra.FiniteType.of_surjective π (Ideal.Quotient.mkₐ_surjective _ _)
  haveI : IsScalarTower ℤ (D 0) A := ⟨fun r x a => by
    change (r • x.val) * a = r • (x.val * a)
    simp only [zsmul_eq_mul, mul_assoc]⟩
  haveI : Algebra.FiniteType (D 0) A := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  haveI := base_iso
  unfold baseMap
  infer_instance

lemma base_smooth : Smooth baseMap := by
  haveI : HasRingHomProperty @Smooth.{0} RingHom.Smooth := inferInstance
  haveI : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth.{0})
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{0}) cover.openCover).mpr
  intro i
  change Fin 8 at i
  change Smooth (chart i ≫ baseMap)
  unfold chart baseMap
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth.{0})).mpr
  have H : ((fromZeroRingHom D (Submonoid.powers (grad i))).comp (algebraMap ℤ (D 0))) =
      algebraMap ℤ (Cht i) := by
    first | exact Subsingleton.elim _ _ | ext n <;> simp [algebraMap_int_eq]
  rw [CommRingCat.hom_comp]
  change ((fromZeroRingHom D (Submonoid.powers (grad i))).comp (algebraMap ℤ (D 0))).Smooth
  rw [H]
  exact RingHom.smooth_algebraMap.mpr (chart_sm i)

lemma no_point (f : Spec (CommRingCat.of ℚ) ⟶ Proj D) : False := by
  classical
  let x : (Spec (CommRingCat.of ℚ)).carrier := default
  obtain ⟨i, y, hy⟩ := cover.openCover.exists_eq (f x)
  change Fin 8 at i
  have hr : Set.range (fun z => f z) ⊆ Set.range (fun z => chart i z) := by
    rintro _ ⟨z, rfl⟩
    have hz : z = x := Subsingleton.elim _ _
    subst z
    exact ⟨y, hy⟩
  let l := IsOpenImmersion.lift (chart i) f hr
  let r : Cht i →+* ℚ := (Spec.preimage l).hom
  have H : qv (fun j => r (xc i j)) = 0 := by
    rw [← map_qv r (xc i), xc_q, map_zero]
  have G : gv (fun j => r (xc i j)) i = 1 := by
    rw [← map_gv r (xc i) i, xc_g, map_one]
  have Z := qv_rat H
  simp_rw [Z] at G
  fin_cases i <;> norm_num [gv] at G

lemma grad_ne (i : Fin 8) : grad i ≠ 0 := by
  intro h
  have gn : g i ≠ 0 := by
    intro he
    have H := congrArg (aeval (fun j : Fin 8 => if j = i then (1 : ℤ) else 0)) he
    rw [aeval_g, map_zero] at H
    have e : ∀ j : Fin 8, gv (fun k : Fin 8 => if k = j then (1 : ℤ) else 0) j = 2 := by decide
    rw [e i] at H
    exact (by decide : (2 : ℤ) ≠ 0) H
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have H := totalDegree_mul_of_isDomain q_ne (show a ≠ 0 by
    rintro rfl
    exact gn (by simpa using ha))
  rw [← ha, (show (g i).IsHomogeneous 1 from g_hom i).totalDegree gn,
    (show q.IsHomogeneous 2 from q_hom).totalDegree q_ne] at H
  omega

lemma integral_quadric : AlgebraicGeometry.IsIntegral (Proj D) := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · let z : ProjectiveSpectrum D := ⟨⊥, Ideal.isPrime_bot, by
      intro h
      have hh := h (HomogeneousIdeal.mem_irrelevant_of_mem D (by decide : 0 < 1) (grad_mem 0))
      change grad 0 ∈ (⊥ : Ideal A) at hh
      exact grad_ne 0 (Ideal.mem_bot.mp hh)⟩
    have hz : IsGenericPoint z Set.univ := by
      change closure {z} = Set.univ
      apply Set.eq_univ_of_forall
      intro y
      apply (ProjectiveSpectrum.le_iff_mem_closure D z y).mp
      apply (ProjectiveSpectrum.as_ideal_le_as_ideal D z y).mp
      exact bot_le
    letI : PreirreducibleSpace (Proj D) := ⟨hz.isIrreducible.2⟩
    exact ⟨⟨z⟩⟩
  · apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ cover.openCover).mpr
    intro i
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Cht i)))
    haveI : IsDomain (Loc i) := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (grad i))
      (S := Loc i) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (grad_ne i)))
    haveI : IsDomain (Cht i) := (val_injective (Submonoid.powers (grad i))).isDomain
      (algebraMap (Cht i) (Loc i))
    infer_instance

end Quadric409818

theorem OMA.solution : type_of% @OMA.S_mo_409818.main := by
  refine ⟨Proj Quadric409818.D, Quadric409818.baseMap, Quadric409818.integral_quadric,
    Quadric409818.base_smooth, Quadric409818.base_proper, ?_⟩
  rintro ⟨n, j, act, hj, hd, he⟩
  let e : AddMonoidAlgebra ℤ (Fin n → ℤ) →ₐ[ℤ] ℚ := AddMonoidAlgebra.lift ℤ ℚ _ 1
  exact Quadric409818.no_point (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j)
