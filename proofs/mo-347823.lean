import OMAStatements.S_mo_347823
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial OMA.S_mo_347823
noncomputable section
namespace OMA_Helpers

variable {K : Type} [Field K] [IsAlgClosed K]
lemma red {X : Scheme.{0}} (Z : TopologicalSpace.Closeds X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  refine @AlgebraicGeometry.IsReduced.of_openCover _ I.subschemeCover.openCover ?_
  intro U
  change AlgebraicGeometry.IsReduced (Spec (.of (_ ⧸ I.ideal U)))
  rw [affine_isReduced_iff]
  apply (Ideal.isRadical_iff_quotient_reduced (I.ideal U)).mp
  unfold I
  erw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

lemma oneIso {Y : Scheme.{0}} [Subsingleton Y] [AlgebraicGeometry.IsReduced Y]
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] (x : Y) : IsIso f := by
  have hx : IsClosed ({x} : Set Y) := by
    rw [Set.eq_univ_of_forall (s := {x}) (fun y => (Subsingleton.elim y x : y = x))]
    exact isClosed_univ
  have : IsClosedImmersion (Y.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : Surjective (Y.fromSpecResidueField x) :=
    ⟨fun _ => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (Y.fromSpecResidueField x)
  have : IsIso (Y.fromSpecResidueField x ≫ f) := by
    rw [← SpecMap_residueFieldIsoBase_inv f x hx]
    infer_instance
  exact IsIso.of_isIso_comp_left (Y.fromSpecResidueField x) f


set_option maxHeartbeats 1500000 in
lemma swap {Y : Scheme.{0}} [DiscreteTopology Y] [Nontrivial Y]
    [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (h : ∀ e : Y ≅ Y, e.hom ≫ f = f → e.hom = 𝟙 _) : False := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne Y
  let U : Y → Y.Opens := fun y => ⟨{y}, isOpen_discrete _⟩
  let V := Y.openCoverOfIsOpenCover U (by ext; simp [U])
  let s : Equiv.Perm V.I₀ := Equiv.swap (a : V.I₀) (b : V.I₀)
  have hv (i : V.I₀) (z : V.X i) : V.f i z = (i : Y) := z.2
  let t (i : V.I₀) := V.f i ≫ f
  have ti (i : V.I₀) : IsIso (t i) := by
    have : Subsingleton (V.X i) := ⟨fun x y => Subtype.ext ((hv i x).trans (hv i y).symm)⟩
    exact oneIso (V.f i ≫ f) (⟨i,rfl⟩ : U i)
  let g (i : V.I₀) := t i ≫ inv (t (s i)) ≫ V.f (s i)
  have hc : ∀ i j : V.I₀, pullback.fst (V.f i) (V.f j) ≫ g i =
      pullback.snd (V.f i) (V.f j) ≫ g j := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [(cancel_mono (V.f i)).mp pullback.condition]
    have : IsEmpty (↑(pullback (V.f i) (V.f j) : Scheme)) := by
      refine ⟨fun z => hij ?_⟩
      exact (hv i _).symm.trans ((congrArg (fun m : pullback (V.f i) (V.f j) ⟶ Y => m z)
        pullback.condition).trans (hv j _))
    exact isInitialOfIsEmpty.hom_ext _ _
  let m := V.glueMorphisms g hc
  have hm (i : V.I₀) : V.f i ≫ m = g i := V.ι_glueMorphisms _ _ _
  have mm : m ≫ m = 𝟙 _ := by
    apply V.hom_ext
    intro i
    rw [← Category.assoc, hm]
    simp only [g, Category.assoc, hm]
    have ss : s (s i) = i := Equiv.swap_apply_self _ _ _
    simp
    exact (congrArg (fun j => t i ≫ inv (t j) ≫ V.f j) ss).trans (by simp)
  have mf : m ≫ f = f := by
    apply V.hom_ext
    intro i
    rw [← Category.assoc, hm]
    simp only [g, Category.assoc]
    change t i ≫ inv (t (s i)) ≫ t (s i) = t i
    simp
  have he : m = 𝟙 _ := h ⟨m,m,mm,mm⟩ mf
  have ha := hm a
  rw [he, Category.comp_id] at ha
  let z : V.X a := (⟨a,rfl⟩ : U a)
  have eq := congrArg (fun k : V.X a ⟶ Y => k z) ha
  apply hab
  exact (hv a z).symm.trans (eq.trans ((hv (s a) _).trans (Equiv.swap_apply_left a b)))


abbrev R (K : Type) [Field K] := MvPolynomial (Fin 3) K
abbrev A (K : Type) [Field K] := homogeneousSubmodule (Fin 3) K
local instance gr : GradedAlgebra (A K) := MvPolynomial.gradedAlgebra
abbrev P (K : Type) [Field K] := ProjectiveSpectrum (A K)

lemma ft : Algebra.FiniteType (A K 0) (R K) := by
  have : IsScalarTower K (A K 0) (R K) := ⟨fun x y z => smul_mul_assoc x y.val z⟩
  exact Algebra.FiniteType.of_restrictScalars_finiteType K _ _
omit [IsAlgClosed K] in
lemma ft0 : Function.Surjective (algebraMap K (A K 0)) := by
  rintro ⟨x,hx⟩
  change x ∈ homogeneousSubmodule (Fin 3) K 0 at hx
  rw [homogeneousSubmodule_zero] at hx
  rw [Submodule.one_eq_range] at hx
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, Subtype.ext ha⟩
omit [IsAlgClosed K] in
lemma coord (p : P K) : ∃ i, X i ∉ p.asHomogeneousIdeal := by
  by_contra! h
  apply p.not_irrelevant_le
  intro g hg
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hg
  change (MvPolynomial.decomposition.decompose' g 0 : R K) = 0 at hg
  rw [MvPolynomial.decomposition.decompose'_apply] at hg
  rw [homogeneousComponent_zero, C_eq_zero] at hg
  have aux : ∀ q : R K, q - C (coeff 0 q) ∈ p.asHomogeneousIdeal.toIdeal := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [coeff_add, map_add, add_sub_add_comm]; exact add_mem ha hb
    | mul_X a i =>
      rw [← constantCoeff_eq, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (h i)
  simpa [hg] using aux g

omit [IsAlgClosed K] in
lemma scale {g : R K} {n : ℕ} (hg : g.IsHomogeneous n) (x : Fin 3 → K) (c : K) :
    eval (c • x) g = c^n * eval x g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [eval_monomial, eval_monomial, ← hg (mem_support_iff.mp hd)]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  ring

def pt (x : Fin 3 → K) (hx : x ≠ 0) : P K where
  asHomogeneousIdeal := (RingHom.ker (eval x)).homogeneousCore (A K)
  isPrime := Ideal.IsPrime.homogeneousCore (RingHom.ker_isPrime _)
  not_irrelevant_le h := hx (by
    funext i
    have e := Ideal.toIdeal_homogeneousCore_le (A K) (RingHom.ker (eval x))
      (h (HomogeneousIdeal.mem_irrelevant_of_mem (A K) Nat.zero_lt_one (isHomogeneous_X K i)))
    simpa [RingHom.mem_ker] using e)
omit [IsAlgClosed K] in
lemma pm {x : Fin 3 → K} {hx : x ≠ 0} {g : R K} {n : ℕ} (hg : g.IsHomogeneous n) :
    g ∈ (pt x hx).asHomogeneousIdeal ↔ eval x g = 0 :=
  ⟨fun h => Ideal.toIdeal_homogeneousCore_le (A K) (RingHom.ker (eval x)) h,
   fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n,hg⟩ h⟩

lemma hit (p : P K) (g : R K) (hg : g ∉ p.asHomogeneousIdeal) :
    ∃ x : Fin 3 → K, eval x g ≠ 0 ∧ ∀ q ∈ p.asHomogeneousIdeal, eval x q = 0 := by
  by_contra! h
  apply hg
  change g ∈ p.asHomogeneousIdeal.toIdeal
  rw [← p.isPrime.isRadical.radical, ← @MvPolynomial.vanishingIdeal_zeroLocus_eq_radical K K _ _ _ _ _ _ p.asHomogeneousIdeal.toIdeal,
    mem_vanishingIdeal_iff]
  intro x hx
  rw [aeval_eq_eval]
  by_contra hn
  obtain ⟨q,hq,hne⟩ := h x hn
  exact hne (by simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hx q hq)
lemma maximal (p : P K) (x : Fin 3 → K) (hx : x ≠ 0)
    (h : ∀ (g : R K) (n : ℕ), g.IsHomogeneous n → eval x g = 0 → g ∈ p.asHomogeneousIdeal) :
    p = pt x hx := by
  obtain ⟨i,hi⟩ := coord p
  obtain ⟨y,hy,hy'⟩ := hit p _ hi
  rw [eval_X] at hy
  have xi : x i ≠ 0 := fun e => hi (h _ 1 (isHomogeneous_X K i) (by rwa [eval_X]))
  have ey : y = (y i / x i) • x := by
    funext j
    have e := hy' _ (h (C (x i) * X j - C (x j) * X i) 1
      (((isHomogeneous_C _ _).mul (isHomogeneous_X K j)).sub
        ((isHomogeneous_C _ _).mul (isHomogeneous_X K i))) (by simp [mul_comm]))
    simp at e
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  ext g
  rw [Ideal.IsHomogeneous.mem_iff _ p.asHomogeneousIdeal.isHomogeneous,
    Ideal.IsHomogeneous.mem_iff _ (pt x hx).asHomogeneousIdeal.isHomogeneous]
  apply forall_congr'
  intro n
  let z := DirectSum.decompose (A K) g n
  have hz : (z.val).IsHomogeneous n := z.property
  change z.val ∈ p.asHomogeneousIdeal ↔ z.val ∈ (pt x hx).asHomogeneousIdeal
  rw [pm hz]
  refine ⟨fun hz' => ?_, h _ _ hz⟩
  have e := hy' _ hz'
  rw [ey, scale hz] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (div_ne_zero hy xi))

lemma cover {f l : R K} (S : Finset (Fin 3 → K)) (hn : ∀ x ∈ S, x ≠ 0)
    (hs : ∀ y : Fin 3 → K, y ≠ 0 → eval y f = 0 → eval y l = 0 →
      ∃ x ∈ S, ∃ c : K, y = c • x) (p : P K)
    (hf : f ∈ p.asHomogeneousIdeal) (hl : l ∈ p.asHomogeneousIdeal) :
    ∃ x : ↥S, p = pt x.val (hn _ x.property) := by
  classical
  by_contra! h
  have hh (x : ↥S) : ∃ g : R K, ∃ n : ℕ, g.IsHomogeneous n ∧ eval x.val g = 0 ∧
      g ∉ p.asHomogeneousIdeal := by
    by_contra! hh
    exact h x (maximal p _ _ hh)
  choose g n hg he hm using hh
  obtain ⟨i,hi⟩ := coord p
  have hp : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  obtain ⟨y,hy,H⟩ := hit p (X i * ∏ x, g x)
    (fun e => (Ideal.IsPrime.prod_mem_iff.mp ((hp.mem_or_mem e).resolve_left hi)).elim
      fun x hx => hm x hx.2)
  rw [map_mul,eval_X] at hy
  obtain ⟨x,hx,c,rfl⟩ := hs y (fun e => hy (by simp [e])) (H _ hf) (H _ hl)
  apply hy
  rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ (⟨x,hx⟩ : ↥S)), mul_zero]
  rw [scale (hg _), he ⟨x,hx⟩, mul_zero]


set_option maxHeartbeats 1800000 in
lemma geom {f l : R K} (S : Finset (Fin 3 → K)) (hn : ∀ x ∈ S, x ≠ 0)
    (hs : ∀ y : Fin 3 → K, y ≠ 0 → eval y f = 0 → eval y l = 0 →
      ∃ x ∈ S, ∃ c : K, y = c • x)
    (u v : P K) (hne : u ≠ v) (hu : f ∈ u.asHomogeneousIdeal ∧ l ∈ u.asHomogeneousIdeal)
    (hv : f ∈ v.asHomogeneousIdeal ∧ l ∈ v.asHomogeneousIdeal)
    (hr : rigid (n := 2) {f,l}) : False := by
  classical
  let Z : TopologicalSpace.Closeds (Proj (A K)) :=
    ⟨ProjectiveSpectrum.zeroLocus (A K) {f,l}, ProjectiveSpectrum.isClosed_zeroLocus _ _⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let Y := I.subscheme
  let q : Y → P K := fun y => y.val
  have mq (p : P K) : p ∈ I.support ↔ f ∈ p.asHomogeneousIdeal ∧ l ∈ p.asHomogeneousIdeal := by
    change ({f,l} : Set (R K)) ⊆ p.asHomogeneousIdeal ↔ _
    exact ⟨fun h => ⟨h (Set.mem_insert _ _),h (Set.mem_insert_of_mem _ rfl)⟩,
      fun h => Set.insert_subset h.1 (Set.singleton_subset_iff.mpr h.2)⟩
  have : Nontrivial Y := ⟨⟨⟨u,(mq _).mpr hu⟩,⟨v,(mq _).mpr hv⟩,
    fun e => hne (congrArg q e)⟩⟩
  have cp (y : Y) := cover S hn hs (q y) ((mq _).mp y.property).1 ((mq _).mp y.property).2
  choose r hr' using cp
  have : Finite Y := Finite.of_injective r (fun x y e => Subtype.ext
    ((hr' x).trans (by rw [e, ← hr'])))
  have : T1Space Y := by
    constructor
    intro x
    have hc := (ProjectiveSpectrum.isClosed_zeroLocus (A K)
      ((q x).asHomogeneousIdeal : Set (R K))).preimage I.subschemeι.continuous
    suffices I.subschemeι ⁻¹' (ProjectiveSpectrum.zeroLocus (A K)
        ((q x).asHomogeneousIdeal : Set (R K))) = {x} by rwa [this] at hc
    ext y
    change (↑(q x).asHomogeneousIdeal : Set (R K)) ⊆ (q y).asHomogeneousIdeal ↔ y = x
    rw [hr' x]
    constructor
    · intro h
      apply Subtype.ext
      change q y = q x
      rw [hr' x]
      exact maximal _ _ _ (fun g n hg e => h ((pm hg).mpr e))
    · rintro rfl
      rw [← hr']
  have : DiscreteTopology Y := by infer_instance
  have : AlgebraicGeometry.IsReduced Y := red Z
  have : Algebra.FiniteType (A K 0) (R K) := ft
  let b := Spec.map (CommRingCat.ofHom (algebraMap K (A K 0)))
  have : IsClosedImmersion b := IsClosedImmersion.spec_of_surjective _ ft0
  exact swap (I.subschemeι ≫ Proj.toSpecZero (A K) ≫ b) hr


variable [CharZero K]

def Q (a b : K) : Polynomial K :=
  (Polynomial.C a * Polynomial.X + Polynomial.C b)^4 + Polynomial.X^4 + 1

omit [IsAlgClosed K] [CharZero K] in
lemma qeval (a b t : K) : (Q a b).eval t = (a*t+b)^4 + t^4 + 1 := by
  simp [Q]

omit [IsAlgClosed K] [CharZero K] in
lemma qder (a b t : K) : (Q a b).derivative.eval t =
    4 * (a*t+b)^3 * a + 4*t^3 := by
  norm_num [Q, Polynomial.derivative_pow, Polynomial.derivative_mul]

omit [IsAlgClosed K] [CharZero K] in
lemma qcoeff (a b : K) :
    (Q a b).coeff 4 = a^4 + 1 ∧ (Q a b).coeff 3 = 4*a^3*b := by
  have H : Q a b =
      Polynomial.C (a^4+1) * Polynomial.X^4 +
      Polynomial.C (4*a^3*b) * Polynomial.X^3 +
      Polynomial.C (6*a^2*b^2) * Polynomial.X^2 +
      Polynomial.C (4*a*b^3) * Polynomial.X^1 + Polynomial.C (b^4+1) := by
    simp [Q, map_ofNat]
    ring
  rw [H]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  norm_num

omit [IsAlgClosed K] in
lemma qne (a b : K) : Q a b ≠ 0 := by
  intro h
  obtain ⟨h4,h3⟩ := qcoeff a b
  rw [h,Polynomial.coeff_zero] at h4 h3
  have ha : a ≠ 0 := by rintro rfl; norm_num at h4
  have hb : b = 0 := by simpa [ha] using h3.symm
  have := qeval a b 0
  rw [h,hb] at this
  norm_num at this

omit [IsAlgClosed K] in
lemma qdeg (a b : K) (h : a^4 + 1 = 0 → b ≠ 0) : 1 < (Q a b).natDegree := by
  by_contra! hle
  obtain ⟨h4,h3⟩ := qcoeff a b
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q a b).natDegree < 4)] at h4
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q a b).natDegree < 3)] at h3
  have ha : a ≠ 0 := by rintro rfl; norm_num at h4
  exact h h4.symm (by simpa [ha] using h3.symm)

omit [CharZero K] in
lemma twoRoots (p : Polynomial K) (hd : 1 < p.natDegree)
    (hs : ∀ t, p.eval t = 0 → p.derivative.eval t ≠ 0) :
    ∃ t u, t ≠ u ∧ p.eval t = 0 ∧ p.eval u = 0 := by
  have root (q : Polynomial K) (h : 0 < q.natDegree) : ∃ t, q.eval t = 0 := by
    apply IsAlgClosed.exists_root
    intro e
    rw [Polynomial.natDegree, e] at h
    simp at h
  obtain ⟨t,ht⟩ := root p (by omega)
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show p.IsRoot t from ht)
  have hn := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C t) (q := q)
  rw [← hq,Polynomial.natDegree_X_sub_C] at hn
  obtain ⟨u,hu⟩ := root q (by omega)
  refine ⟨t,u,?_,ht,by simp [hq,hu]⟩
  rintro rfl
  apply hs _ ht
  simp [hq,Polynomial.derivative_mul,hu]


def F : R K := ∑ i : Fin 3, X i ^ 4

omit [IsAlgClosed K] [CharZero K] in
lemma Fh : (F : R K).IsHomogeneous 4 := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X K i).pow 4

omit [IsAlgClosed K] [CharZero K] in
lemma Fd (x : Fin 3 → K) (i : Fin 3) : eval x (pderiv i F) = 4 * (x i)^3 := by
  simp [F, map_sum, pderiv_X, Pi.single_apply]

lemma Fn : nonsingular (n := 2) (F : R K) := by
  intro x hx _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  exact ⟨i, by rw [Fd]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hi)⟩

lemma Fne : (F : R K) ≠ 0 := by
  intro h
  have := Fd (K := K) (fun _ => 1) 0
  rw [h] at this
  norm_num at this

omit [IsAlgClosed K] [CharZero K] in
lemma linear {l : R K} (hl : l.IsHomogeneous 1) (hl0 : l ≠ 0) :
    ∃ (d : Fin 3 → K) (i : Fin 3), d i ≠ 0 ∧
      (∀ x, eval x l = ∑ z, d z * x z) ∧
      (∀ x z, eval x (pderiv z l) = d z) := by
  change l ∈ homogeneousSubmodule (Fin 3) K 1 at hl
  rw [homogeneousSubmodule_one_eq_span_X] at hl
  obtain ⟨d,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hl
  have h : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hl0 (by simp [h])
  obtain ⟨i,hi⟩ := h
  refine ⟨d,i,hi,?_,?_⟩
  · intro x
    simp [map_sum, smul_eq_C_mul]
  · intro x z
    simp [map_sum, smul_eq_C_mul, pderiv_X, Pi.single_apply]

omit [IsAlgClosed K] [CharZero K] in
lemma indices (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ z : Fin 3, z = i ∨ z = j ∨ z = k) ∧
      (∀ g : Fin 3 → K, ∑ z, g z = g i + g j + g k) := by
  fin_cases i
  · refine ⟨1,2,by decide,by decide,by decide,by decide,?_⟩
    intro g; simp [Fin.sum_univ_succ]; ring
  · refine ⟨0,2,by decide,by decide,by decide,by decide,?_⟩
    intro g; simp [Fin.sum_univ_succ]; ring
  · refine ⟨0,1,by decide,by decide,by decide,by decide,?_⟩
    intro g; simp [Fin.sum_univ_succ]; ring


lemma good (a b : K)
    (bad : ∀ s t : K, (s ≠ 0 ∨ t ≠ 0) →
      (a*s+b*t)^4 + s^4 + t^4 = 0 →
      4*(a*s+b*t)^3*a + 4*s^3 = 0 →
      4*(a*s+b*t)^3*b + 4*t^3 = 0 → False) :
    ∃ r u, r ≠ u ∧ (Q a b).eval r = 0 ∧ (Q a b).eval u = 0 := by
  apply twoRoots
  · apply qdeg
    intro ha hb
    apply bad 1 0 (Or.inl one_ne_zero)
    · simpa using ha
    · simp only [mul_one,mul_zero,add_zero,one_pow]
      linear_combination 4 * ha
    · simp [hb]
  intro s hs hd
  rw [qeval] at hs
  rw [qder] at hd
  apply bad s 1 (Or.inr one_ne_zero)
  · simpa using hs
  · simpa using hd
  · rw [mul_one,one_pow]
    linear_combination 4 * hs - s * hd

lemma chart (a b : K) (j k : Fin 3)
    (x : K → K → Fin 3 → K) (xj : ∀ s t, x s t j = s)
    (xk : ∀ s t, x s t k = t)
    (l : R K) (hl : l.IsHomogeneous 1)
    (xl : ∀ s t, eval (x s t) l = 0)
    (xf : ∀ s t, eval (x s t) F = (a*s+b*t)^4 + s^4 + t^4)
    (smooth : smoothSection (n := 2) F l)
    (grad : ∀ s t : K,
      4*(a*s+b*t)^3*a + 4*s^3 = 0 →
      4*(a*s+b*t)^3*b + 4*t^3 = 0 →
      ∃ c : K, ∀ z, eval (x s t) (pderiv z F) = c * eval (x s t) (pderiv z l)) :
    ∃ r u, r ≠ u ∧ (Q a b).eval r = 0 ∧ (Q a b).eval u = 0 := by
  rcases smooth with h|h
  · obtain ⟨g,hg⟩ := h
    exfalso
    apply qne a b
    apply Polynomial.funext
    intro s
    have H := xf s 1
    rw [hg,map_mul,xl,zero_mul,mul_one,one_pow] at H
    rw [qeval,Polynomial.eval_zero,H]
  apply good
  intro s t hn he hj hk
  have hn' : x s t ≠ 0 := by
    intro e
    rcases hn with hs|ht
    · exact hs ((xj s t).symm.trans (congrFun e j))
    · exact ht ((xk s t).symm.trans (congrFun e k))
  obtain ⟨c,hc⟩ := grad s t hj hk
  obtain ⟨z,hz⟩ := h (x s t) hn' ((xf s t).trans he) (xl s t) c
  exact hz (hc z)


set_option maxHeartbeats 1500000 in
lemma finishChart (a b : K) (j k : Fin 3)
    (x : K → K → Fin 3 → K) (xj : ∀ s t, x s t j = s)
    (xk : ∀ s t, x s t k = t)
    (l : R K) (hl : l.IsHomogeneous 1)
    (xl : ∀ s t, eval (x s t) l = 0)
    (xf : ∀ s t, eval (x s t) F = (a*s+b*t)^4 + s^4 + t^4)
    (param : ∀ y, eval y l = 0 → y = x (y j) (y k))
    (mulx : ∀ s t (c : K), c • x s t = x (c*s) (c*t))
    (roots : ∃ r u, r ≠ u ∧ (Q a b).eval r = 0 ∧ (Q a b).eval u = 0)
    (hr : rigid (n := 2) {F,l}) : False := by
  classical
  have xn (s : K) : x s 1 ≠ 0 :=
    fun e => one_ne_zero ((xk s 1).symm.trans (congrFun e k))
  have infn : x 1 0 ≠ 0 :=
    fun e => one_ne_zero ((xj 1 0).symm.trans (congrFun e j))
  have eqF (s : K) : eval (x s 1) F = (Q a b).eval s := by
    rw [xf,qeval,mul_one,one_pow]
  let S := insert (x 1 0) ((Q a b).roots.toFinset.image (fun s => x s 1))
  have hn : ∀ y ∈ S, y ≠ 0 := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact infn
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    exact xn _
  have hs : ∀ y : Fin 3 → K, y ≠ 0 → eval y F = 0 → eval y l = 0 →
      ∃ z ∈ S, ∃ c : K, y = c • z := by
    intro y _ hy he
    by_cases h : y k = 0
    · refine ⟨x 1 0, Finset.mem_insert_self _ _, y j, ?_⟩
      rw [mulx,mul_one,mul_zero]
      exact (param y he).trans (by rw [h])
    have e : y = y k • x (y j / y k) 1 := by
      rw [mulx,mul_one,mul_div_cancel₀ _ h]
      exact param y he
    refine ⟨x (y j / y k) 1, Finset.mem_insert_of_mem ?_, y k,e⟩
    apply Finset.mem_image_of_mem
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (qne a b),Polynomial.IsRoot.def]
    rw [e,scale Fh,eqF] at hy
    exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ h)
  obtain ⟨r,u,hru,hr',hu⟩ := roots
  have mem (s : K) (h : (Q a b).eval s = 0) :
      F ∈ (pt (x s 1) (xn s)).asHomogeneousIdeal ∧
      l ∈ (pt (x s 1) (xn s)).asHomogeneousIdeal :=
    ⟨(pm Fh).mpr ((eqF s).trans h), (pm hl).mpr (xl s 1)⟩
  refine geom S hn hs _ _ ?_ (mem r hr') (mem u hu) hr
  intro e
  have hg : (X j - C r * X k : R K).IsHomogeneous 1 :=
    (isHomogeneous_X K j).sub ((isHomogeneous_C _ _).mul (isHomogeneous_X K k))
  have H := (pm (hx := xn r) hg).mpr (by simp [xj,xk])
  rw [e,pm hg] at H
  exact hru (by simpa [xj,xk,sub_eq_zero,eq_comm] using H)


set_option maxHeartbeats 1500000 in
lemma noLine (l : R K) (hn : l ≠ 0) (hl : l.IsHomogeneous 1)
    (hs : smoothSection (n := 2) F l) (hr : rigid (n := 2) {F,l}) : False := by
  obtain ⟨d,i,hi,ev,der⟩ := linear hl hn
  obtain ⟨j,k,hij,hik,hjk,allz,sumz⟩ := indices (K := K) i
  let a := -(d j) / d i
  let b := -(d k) / d i
  have ha : d i * a = -d j := mul_div_cancel₀ _ hi
  have hb : d i * b = -d k := mul_div_cancel₀ _ hi
  let x (s t : K) (z : Fin 3) := if z = i then a*s + b*t else if z = j then s else t
  have xi (s t : K) : x s t i = a*s+b*t := by simp [x]
  have xj (s t : K) : x s t j = s := by simp [x,hij.symm]
  have xk (s t : K) : x s t k = t := by simp [x,hik.symm,hjk.symm]
  have xl (s t : K) : eval (x s t) l = 0 := by
    rw [ev,sumz,xi,xj,xk,mul_add,← mul_assoc,ha,← mul_assoc,hb]
    ring
  have xf (s t : K) : eval (x s t) F = (a*s+b*t)^4 + s^4 + t^4 := by
    simp only [F,map_sum,map_pow,eval_X]
    rw [sumz,xi,xj,xk]
  refine finishChart a b j k x xj xk l hl xl xf ?_ ?_ ?_ hr
  · intro y hy
    funext z
    rcases allz z with rfl|rfl|rfl
    · rw [ev,sumz] at hy
      rw [xi]
      apply mul_left_cancel₀ hi
      rw [mul_add,← mul_assoc,ha,← mul_assoc,hb]
      linear_combination hy
    · rw [xj]
    · rw [xk]
  · intro s t c
    funext z
    rw [Pi.smul_apply,smul_eq_mul]
    rcases allz z with rfl|rfl|rfl
    · rw [xi,xi]; ring
    · rw [xj,xj]
    · rw [xk,xk]
  apply chart a b j k x xj xk l hl xl xf hs
  intro s t hj hk
  refine ⟨4*(a*s+b*t)^3 / d i,?_⟩
  intro z
  rw [Fd,der]
  rcases allz z with rfl|rfl|rfl
  · rw [xi,div_mul_cancel₀ _ hi]
  · rw [xj,show d z = -(d i * a) by rw [ha,neg_neg],mul_neg,← mul_assoc,div_mul_cancel₀ _ hi]
    linear_combination hj
  · rw [xk,show d z = -(d i * b) by rw [hb,neg_neg],mul_neg,← mul_assoc,div_mul_cancel₀ _ hi]
    linear_combination hk

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347823.main) := by
  intro h
  obtain ⟨l,hn,hl,hs,hr⟩ := h ℂ 2 4 (by decide) (by decide) (by decide) (by decide)
    F Fne Fh Fn (Or.inr ⟨inferInstance, by decide⟩)
  exact noLine l hn hl hs hr
