import OMAStatements.S_mo_322533
import Mathlib

open OMA.S_mo_322533
open CategoryTheory Module

noncomputable section

namespace OMA.Mo322533

private abbrev Chains (G : Type) (n : ℕ) := (Fin n → G) →₀ ℚ

private abbrev differential (G : Type) [Group G] (n : ℕ) :
    Chains G (n + 1) →ₗ[ℚ] Chains G n :=
  (groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) n).hom

private def bar {G : Type} {n : ℕ} (x : Fin n → G) : Chains G n := Finsupp.single x 1

private lemma d₂ {G : Type} [Group G] (g h : G) :
    differential G 1 (bar ![g, h]) = bar ![g] + bar ![h] - bar ![g * h] := by
  change groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) 1 (Finsupp.single _ 1) = _
  rw [groupHomology.inhomogeneousChains.d_single]
  have h0 : Fin.contractNth 0 (· * ·) ![g, h] = ![g * h] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.contractNth 1 (· * ·) ![g, h] = ![g] := by
    funext j
    fin_cases j
    rfl
  have ht : (fun j : Fin 1 => ![g, h] j.succ) = ![h] := by
    funext j
    fin_cases j
    rfl
  rw [ht]
  simp [Fin.sum_univ_succ, h0, h1, bar, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

private lemma d₃ {G : Type} [Group G] (g h i : G) :
    differential G 2 (bar ![g, h, i]) =
      bar ![h, i] - bar ![g * h, i] + bar ![g, h * i] - bar ![g, h] := by
  change groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) 2 (Finsupp.single _ 1) = _
  rw [groupHomology.inhomogeneousChains.d_single]
  have h0 : Fin.contractNth 0 (· * ·) ![g, h, i] = ![g * h, i] := by
    funext j
    fin_cases j <;> rfl
  have h1 : Fin.contractNth 1 (· * ·) ![g, h, i] = ![g, h * i] := by
    funext j
    fin_cases j <;> rfl
  have h2 : Fin.contractNth 2 (· * ·) ![g, h, i] = ![g, h] := by
    funext j
    fin_cases j <;> rfl
  have ht : (fun j : Fin 2 => ![g, h, i] j.succ) = ![h, i] := by
    funext j
    fin_cases j <;> rfl
  norm_num [Fin.sum_univ_succ, h0, h1, h2, ht, bar, sub_eq_add_neg]
  abel

private lemma chain_comp (G : Type) [Group G] :
    (differential G 1).comp (differential G 2) = 0 :=
  congrArg ModuleCat.Hom.hom (groupHomology.inhomogeneousChains.d_comp_d
    (Rep.trivial ℚ G ℚ) 1)

private abbrev Boundaries (G : Type) [Group G] := LinearMap.range (differential G 2)
private abbrev BarQuot (G : Type) [Group G] := Chains G 2 ⧸ Boundaries G

private def boundary (G : Type) [Group G] : BarQuot G →ₗ[ℚ] Chains G 1 :=
  (Boundaries G).liftQ (differential G 1) (LinearMap.range_le_ker_iff.2 (chain_comp G))

private def raw {G : Type} [Group G] (g h : G) : BarQuot G :=
  (Boundaries G).mkQ (bar ![g, h])

private def cocycle {G : Type} [Group G] (g h : G) : BarQuot G := raw g h - raw 1 1

private lemma raw_assoc {G : Type} [Group G] (g h i : G) :
    raw g h + raw (g * h) i = raw h i + raw g (h * i) := by
  have hz : (Boundaries G).mkQ (differential G 2 (bar ![g, h, i])) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  rw [d₃, map_sub, map_add, map_sub] at hz
  change raw h i - raw (g * h) i + raw g (h * i) - raw g h = 0 at hz
  linear_combination (norm := abel) -hz

private lemma cocycle_one_left {G : Type} [Group G] (g : G) : cocycle 1 g = 0 := by
  have h := raw_assoc (1 : G) 1 g
  simp only [one_mul, add_right_cancel_iff] at h
  exact sub_eq_zero.2 h.symm

private lemma cocycle_one_right {G : Type} [Group G] (g : G) : cocycle g 1 = 0 := by
  have h := raw_assoc g (1 : G) 1
  simp only [mul_one] at h
  unfold cocycle
  linear_combination (norm := abel) h

private lemma cocycle_assoc {G : Type} [Group G] (g h i : G) :
    cocycle g h + cocycle (g * h) i = cocycle h i + cocycle g (h * i) := by
  unfold cocycle
  linear_combination (norm := abel) raw_assoc g h i

private lemma boundary_raw {G : Type} [Group G] (g h : G) :
    boundary G (raw g h) = bar ![g] + bar ![h] - bar ![g * h] :=
  d₂ g h

private lemma boundary_cocycle {G : Type} [Group G] (g h : G) :
    boundary G (cocycle g h) = bar ![g] + bar ![h] - bar ![g * h] - bar ![(1 : G)] := by
  simp [cocycle, boundary_raw]


/-- The normalized bar cocycle defines a central extension by two-chains modulo boundaries. -/
private structure Extension (G : Type) [Group G] where
  base : G
  coeff : BarQuot G

namespace Extension

variable {G : Type} [Group G]

private lemma ext {x y : Extension G} (hbase : x.base = y.base)
    (hcoeff : x.coeff = y.coeff) : x = y := by
  cases x
  cases y
  cases hbase
  cases hcoeff
  rfl

private instance : Group (Extension G) := by
  letI : Mul (Extension G) := ⟨fun x y =>
    ⟨x.base * y.base, x.coeff + y.coeff + cocycle x.base y.base⟩⟩
  letI : One (Extension G) := ⟨⟨1, 0⟩⟩
  letI : Inv (Extension G) := ⟨fun x =>
    ⟨x.base⁻¹, -x.coeff - cocycle x.base⁻¹ x.base⟩⟩
  apply Group.ofLeftAxioms
  · intro x y z
    apply Extension.ext
    · exact mul_assoc _ _ _
    · change (x.coeff + y.coeff + cocycle x.base y.base) + z.coeff +
          cocycle (x.base * y.base) z.base =
        x.coeff + (y.coeff + z.coeff + cocycle y.base z.base) +
          cocycle x.base (y.base * z.base)
      linear_combination (norm := abel) cocycle_assoc x.base y.base z.base
  · rintro ⟨g, a⟩
    change Extension.mk (1 * g) (0 + a + cocycle 1 g) = _
    simp [cocycle_one_left]
  · intro x
    change Extension.mk (x.base⁻¹ * x.base)
      (-x.coeff - cocycle x.base⁻¹ x.base + x.coeff + cocycle x.base⁻¹ x.base) = _
    rw [inv_mul_cancel]
    congr 1
    abel

@[simp] private lemma mul_base (x y : Extension G) : (x * y).base = x.base * y.base := rfl
@[simp] private lemma one_base : (1 : Extension G).base = 1 := rfl
@[simp] private lemma one_coeff : (1 : Extension G).coeff = 0 := rfl
private lemma mul_coeff (x y : Extension G) :
    (x * y).coeff = x.coeff + y.coeff + cocycle x.base y.base := rfl

private def projection : Extension G →* G where
  toFun := Extension.base
  map_one' := rfl
  map_mul' _ _ := rfl

private def central : Multiplicative (BarQuot G) →* Extension G where
  toFun a := ⟨1, Multiplicative.toAdd a⟩
  map_one' := rfl
  map_mul' a b := by
    change Extension.mk 1 (Multiplicative.toAdd a + Multiplicative.toAdd b) =
      Extension.mk (1 * 1) (_ + _ + cocycle (1 : G) 1)
    simp [cocycle_one_left]

private lemma central_commutes (x : Extension G) (a : Multiplicative (BarQuot G)) :
    x * central a = central a * x := by
  change Extension.mk (x.base * 1) (x.coeff + Multiplicative.toAdd a + cocycle x.base 1) =
    Extension.mk (1 * x.base) (Multiplicative.toAdd a + x.coeff + cocycle 1 x.base)
  simp [cocycle_one_right, cocycle_one_left, add_comm]

private def toChains : Extension G →* Multiplicative (Chains G 1) where
  toFun x := Multiplicative.ofAdd (boundary G x.coeff + (bar ![x.base] - bar ![1]))
  map_one' := by
    change boundary G 0 + (bar ![(1 : G)] - bar ![1]) = 0
    simp
  map_mul' x y := by
    change boundary G (x * y).coeff + (bar ![(x * y).base] - bar ![1]) =
      (boundary G x.coeff + (bar ![x.base] - bar ![1])) +
      (boundary G y.coeff + (bar ![y.base] - bar ![1]))
    rw [mul_coeff, mul_base, map_add, map_add, boundary_cocycle]
    abel

end Extension

variable {n s : ℕ} (r : Fin s → F n)

private abbrev Presented := PresentedGroup (Set.range r)
private abbrev presentation : F n →* Presented r := PresentedGroup.mk (Set.range r)
private abbrev RelatorQuot := (Fin s → ℚ) ⧸ identitySpan r
private abbrev Relators := (presentation r).ker

private lemma presentation_relator (i : Fin s) : presentation r (r i) = 1 :=
  PresentedGroup.one_of_mem (Set.mem_range_self i)

private lemma evaluate_range : (evaluate r).range = Relators r := by
  change (evaluate r).range = (presentation r).ker
  have he : (presentation r).comp (evaluate r) = 1 := by
    apply FreeGroup.ext_hom
    rintro ⟨g, i⟩
    simp [evaluate, presentation_relator]
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    exact DFunLike.congr_fun he w
  · intro g hg
    apply (Subgroup.closure_le _).2 ?_ (PresentedGroup.mk_eq_one_iff.1 hg)
    intro x hx
    rcases Group.mem_conjugatesOfSet_iff.1 hx with ⟨_, ⟨i, rfl⟩, hi⟩
    rcases isConj_iff.1 hi with ⟨a, ha⟩
    exact ⟨FreeGroup.of (a, i), by simpa [evaluate] using ha⟩

private def evaluateRelators : ConjugateWords n s →* Relators r :=
  (evaluate r).codRestrict _ (fun w => evaluate_range r ▸ (show evaluate r w ∈ (evaluate r).range from ⟨w, rfl⟩))

private lemma evaluateRelators_surjective : Function.Surjective (evaluateRelators r) := by
  intro x
  have hx : x.val ∈ (evaluate r).range := (evaluate_range r).symm ▸ x.property
  obtain ⟨w, hw⟩ := hx
  exact ⟨w, Subtype.ext hw⟩

private def quotientExponents : ConjugateWords n s →* Multiplicative (RelatorQuot r) :=
  ((identitySpan r).mkQ.toAddMonoidHom.toMultiplicative).comp (exponents n s)

private lemma quotientExponents_eq {x y : ConjugateWords n s}
    (h : evaluate r x = evaluate r y) : quotientExponents r x = quotientExponents r y := by
  have hz : quotientExponents r (x * y⁻¹) = 1 := by
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span ⟨x * y⁻¹, by simp [h], rfl⟩)
  simpa [mul_inv_eq_one] using hz

/-- Modulo identities among conjugates, the exponent vector depends only on the evaluated word. -/
private def relatorClass : Relators r →* Multiplicative (RelatorQuot r) where
  toFun x := quotientExponents r ((evaluateRelators_surjective r x).choose)
  map_one' := by
    rw [← map_one (quotientExponents r)]
    apply quotientExponents_eq
    exact congrArg Subtype.val ((evaluateRelators_surjective r 1).choose_spec)
  map_mul' x y := by
    rw [← map_mul]
    apply quotientExponents_eq
    change (↑(evaluateRelators r ((evaluateRelators_surjective r (x * y)).choose)) : F n) =
      ↑(evaluateRelators r (((evaluateRelators_surjective r x).choose) *
        ((evaluateRelators_surjective r y).choose)))
    rw [(evaluateRelators_surjective r (x * y)).choose_spec, map_mul,
      (evaluateRelators_surjective r x).choose_spec, (evaluateRelators_surjective r y).choose_spec]

private lemma relatorClass_evaluate (w : ConjugateWords n s) :
    relatorClass r (evaluateRelators r w) = quotientExponents r w := by
  apply quotientExponents_eq
  exact congrArg Subtype.val ((evaluateRelators_surjective r (evaluateRelators r w)).choose_spec)

private def conjugation (g : F n) : Relators r →* Relators r :=
  ((MulAut.conj g).toMonoidHom.comp (Relators r).subtype).codRestrict _ fun x =>
    (MonoidHom.normal_ker (presentation r)).conj_mem _ x.property g

private lemma relatorClass_conjugation (g : F n) (x : Relators r) :
    relatorClass r (conjugation r g x) = relatorClass r x := by
  obtain ⟨w, rfl⟩ := evaluateRelators_surjective r x
  let shift : ConjugateWords n s →* ConjugateWords n s :=
    FreeGroup.lift fun gi => FreeGroup.of (g * gi.1, gi.2)
  have he : (conjugation r g).comp (evaluateRelators r) = (evaluateRelators r).comp shift := by
    apply FreeGroup.ext_hom
    rintro ⟨a, i⟩
    apply Subtype.ext
    change g * evaluate r (FreeGroup.of (a, i)) * g⁻¹ =
      evaluate r (FreeGroup.of (g * a, i))
    simp [evaluate, mul_assoc]
  have hq : (quotientExponents r).comp shift = quotientExponents r := by
    apply FreeGroup.ext_hom
    rintro ⟨a, i⟩
    simp [shift, quotientExponents, exponents]
  change relatorClass r (((conjugation r g).comp (evaluateRelators r)) w) = _
  rw [he, MonoidHom.comp_apply, relatorClass_evaluate, relatorClass_evaluate]
  exact DFunLike.congr_fun hq w


private abbrev Cycles (G : Type) [Group G] := LinearMap.ker (boundary G)

private def liftPresentation : F n →* Extension (Presented r) :=
  FreeGroup.lift fun i => ⟨presentation r (FreeGroup.of i), 0⟩

private lemma liftPresentation_base (x : F n) :
    (liftPresentation r x).base = presentation r x := by
  have he : Extension.projection.comp (liftPresentation r) = presentation r := by
    apply FreeGroup.ext_hom
    intro i
    change (liftPresentation r (FreeGroup.of i)).base = _
    exact congrArg Extension.base (FreeGroup.lift_apply_of (f :=
      fun i : Fin n => (⟨presentation r (FreeGroup.of i), 0⟩ : Extension (Presented r))) (x := i))
  exact DFunLike.congr_fun he x

private lemma liftPresentation_relator_cycle
    (hr : ∀ i, r i ∈ commutator (F n)) (i : Fin s) :
    boundary (Presented r) (liftPresentation r (r i)).coeff = 0 := by
  have hz := Abelianization.commutator_subset_ker
    (Extension.toChains.comp (liftPresentation r)) (hr i)
  change boundary (Presented r) (liftPresentation r (r i)).coeff +
    (bar ![(liftPresentation r (r i)).base] - bar ![1]) = 0 at hz
  simpa [liftPresentation_base, presentation_relator] using hz

private def relatorBasisMap : (Fin s → ℚ) →ₗ[ℚ] BarQuot (Presented r) :=
  (Pi.basisFun ℚ (Fin s)).constr ℚ fun i => (liftPresentation r (r i)).coeff

private lemma relatorBasisMap_apply (i : Fin s) :
    relatorBasisMap r (fun j => if j = i then 1 else 0) = (liftPresentation r (r i)).coeff := by
  rw [← show Pi.basisFun ℚ (Fin s) i = (fun j => if j = i then 1 else 0) by
    ext j
    simp [Pi.basisFun_apply, Pi.single_apply]]
  exact Basis.constr_basis _ _ _ _

private lemma relatorBasisMap_exponents (w : ConjugateWords n s) :
    Extension.central (Multiplicative.ofAdd
      (relatorBasisMap r (Multiplicative.toAdd (exponents n s w)))) =
      liftPresentation r (evaluate r w) := by
  have h : Extension.central.comp
      ((relatorBasisMap r).toAddMonoidHom.toMultiplicative.comp (exponents n s)) =
      (liftPresentation r).comp (evaluate r) := by
    apply FreeGroup.ext_hom
    rintro ⟨g, i⟩
    change Extension.central (Multiplicative.ofAdd (relatorBasisMap r
      (Multiplicative.toAdd (exponents n s (FreeGroup.of (g, i)))))) =
      liftPresentation r (evaluate r (FreeGroup.of (g, i)))
    simp only [exponents, evaluate, FreeGroup.lift_apply_of, toAdd_ofAdd,
      relatorBasisMap_apply, map_mul, map_inv]
    have hc : Extension.central (Multiplicative.ofAdd (liftPresentation r (r i)).coeff) =
        liftPresentation r (r i) := by
      apply Extension.ext
      · exact (liftPresentation_base r (r i)).trans (presentation_relator r i) |>.symm
      · rfl
    calc
      Extension.central (Multiplicative.ofAdd (liftPresentation r (r i)).coeff) =
          liftPresentation r g * Extension.central (Multiplicative.ofAdd
              (liftPresentation r (r i)).coeff) * (liftPresentation r g)⁻¹ := by
        rw [Extension.central_commutes, mul_assoc, mul_inv_cancel, mul_one]
      _ = _ := by rw [hc]
  exact DFunLike.congr_fun h w

/-- Lifting relators to the central extension sends every identity among conjugates to zero. -/
private def fromRelators : RelatorQuot r →ₗ[ℚ] BarQuot (Presented r) :=
  (identitySpan r).liftQ (relatorBasisMap r) (by
    apply Submodule.span_le.2
    rintro _ ⟨w, hw, rfl⟩
    have hh := relatorBasisMap_exponents r w
    rw [hw, map_one] at hh
    exact congrArg Extension.coeff hh)

private lemma fromRelators_cycle (hr : ∀ i, r i ∈ commutator (F n)) :
    (boundary (Presented r)).comp (fromRelators r) = 0 := by
  have he : (boundary (Presented r)).comp (relatorBasisMap r) = 0 := by
    apply (Pi.basisFun ℚ (Fin s)).ext
    intro i
    change boundary (Presented r) (relatorBasisMap r (Pi.basisFun ℚ (Fin s) i)) = 0
    rw [show (Pi.basisFun ℚ (Fin s) i) = (fun j => if j = i then 1 else 0) by
        ext j
        simp [Pi.basisFun_apply, Pi.single_apply], relatorBasisMap_apply]
    exact liftPresentation_relator_cycle r hr i
  apply LinearMap.ext
  intro q
  obtain ⟨v, rfl⟩ := (identitySpan r).mkQ_surjective q
  exact LinearMap.congr_fun he v

private lemma fromRelators_class (x : Relators r) :
    fromRelators r (Multiplicative.toAdd (relatorClass r x)) =
      (liftPresentation r x.val).coeff := by
  obtain ⟨w, rfl⟩ := evaluateRelators_surjective r x
  rw [relatorClass_evaluate]
  exact congrArg Extension.coeff (relatorBasisMap_exponents r w)

/-- A section of a presentation gives a factor set with values in the relator quotient. -/
private def sectionLift (g : Presented r) : F n := by
  classical
  exact if g = 1 then 1 else (PresentedGroup.mk_surjective (Set.range r) g).choose

private lemma sectionLift_base (g : Presented r) :
    presentation r (sectionLift r g) = g := by
  classical
  by_cases hg : g = 1
  · simp [sectionLift, hg]
  · simpa [sectionLift, hg] using (PresentedGroup.mk_surjective (Set.range r) g).choose_spec

private lemma sectionLift_one : sectionLift r 1 = 1 := by
  simp [sectionLift]

private def defect (g h : Presented r) : Relators r :=
  ⟨sectionLift r g * sectionLift r h * (sectionLift r (g * h))⁻¹,
    by simp [MonoidHom.mem_ker, sectionLift_base]⟩

private def factor (g h : Presented r) : RelatorQuot r :=
  Multiplicative.toAdd (relatorClass r (defect r g h))

private lemma factor_one_left (g : Presented r) : factor r 1 g = 0 := by
  have he : defect r 1 g = 1 := Subtype.ext (by simp [defect, sectionLift_one])
  simp [factor, he]

private lemma factor_assoc (g h k : Presented r) :
    factor r g h + factor r (g * h) k = factor r h k + factor r g (h * k) := by
  have he : defect r g h * defect r (g * h) k =
      conjugation r (sectionLift r g) (defect r h k) * defect r g (h * k) := by
    apply Subtype.ext
    change (_ * _ * _) * (_ * _ * _) =
      (sectionLift r g * (sectionLift r h * sectionLift r k * (sectionLift r (h * k))⁻¹) *
        (sectionLift r g)⁻¹) * (_ * _ * _)
    simp only [mul_assoc]
    group
  have he' := congrArg (fun x => Multiplicative.toAdd (relatorClass r x)) he
  simpa only [map_mul, relatorClass_conjugation, toAdd_mul, factor] using he'

private def relative (x : F n) : Relators r :=
  ⟨x * (sectionLift r (presentation r x))⁻¹, by simp [MonoidHom.mem_ker, sectionLift_base]⟩

private def relativeClass (x : F n) : RelatorQuot r :=
  Multiplicative.toAdd (relatorClass r (relative r x))

private lemma relativeClass_one : relativeClass r 1 = 0 := by
  have he : relative r 1 = 1 := Subtype.ext (by simp [relative, sectionLift_one])
  simp [relativeClass, he]

private lemma relativeClass_mul (x y : F n) :
    relativeClass r (x * y) = relativeClass r x + relativeClass r y +
      factor r (presentation r x) (presentation r y) := by
  have he : relative r (x * y) =
      relative r x * conjugation r (sectionLift r (presentation r x)) (relative r y) *
        defect r (presentation r x) (presentation r y) := by
    apply Subtype.ext
    change x * y * (sectionLift r (presentation r (x * y)))⁻¹ =
      (x * (sectionLift r (presentation r x))⁻¹) *
        (sectionLift r (presentation r x) * (y * (sectionLift r (presentation r y))⁻¹) *
          (sectionLift r (presentation r x))⁻¹) *
        (sectionLift r (presentation r x) * sectionLift r (presentation r y) *
          (sectionLift r (presentation r x * presentation r y))⁻¹)
    rw [map_mul]
    group
  have he' := congrArg (fun x => Multiplicative.toAdd (relatorClass r x)) he
  simpa only [map_mul, relatorClass_conjugation, toAdd_mul, relativeClass, factor]
    using he'


private def onBars {G : Type} {k : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : (Fin k → G) → V) : Chains G k →ₗ[ℚ] V :=
  (Finsupp.basisSingleOne : Basis (Fin k → G) ℚ (Chains G k)).constr ℚ f

private lemma onBars_apply {G : Type} {k : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : (Fin k → G) → V) (w : Fin k → G) : onBars f (bar w) = f w :=
  (Finsupp.basisSingleOne : Basis (Fin k → G) ℚ (Chains G k)).constr_basis ℚ f w

private lemma bar_ext {G : Type} {k : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    {f g : Chains G k →ₗ[ℚ] V} (h : ∀ w, f (bar w) = g (bar w)) : f = g :=
  (Finsupp.basisSingleOne : Basis (Fin k → G) ℚ (Chains G k)).ext h

private def factorMap : Chains (Presented r) 2 →ₗ[ℚ] RelatorQuot r :=
  onBars fun w => factor r (w 0) (w 1)

private lemma factorMap_boundary : (factorMap r).comp (differential (Presented r) 2) = 0 := by
  apply bar_ext
  intro w
  have hw : w = ![w 0, w 1, w 2] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d₃, map_add, map_sub,
    factorMap, onBars_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (norm := abel) -(factor_assoc r (w 0) (w 1) (w 2))

private def toRelators : BarQuot (Presented r) →ₗ[ℚ] RelatorQuot r :=
  (Boundaries (Presented r)).liftQ (factorMap r)
    (LinearMap.range_le_ker_iff.2 (factorMap_boundary r))

private lemma toRelators_raw (g h : Presented r) : toRelators r (raw g h) = factor r g h := by
  change factorMap r (bar ![g, h]) = _
  rw [factorMap, onBars_apply]
  rfl

private lemma toRelators_cocycle (g h : Presented r) :
    toRelators r (cocycle g h) = factor r g h := by
  rw [cocycle, map_sub, toRelators_raw, toRelators_raw, factor_one_left, sub_zero]

/-- The two lifts of a group element differ by a homomorphism to the relator quotient. -/
private def liftDifference : F n →* Multiplicative (RelatorQuot r) where
  toFun x := Multiplicative.ofAdd
    (toRelators r (liftPresentation r x).coeff - relativeClass r x)
  map_one' := by
    change toRelators r (liftPresentation r 1).coeff - relativeClass r 1 = 0
    simp [relativeClass_one]
  map_mul' x y := by
    change toRelators r (liftPresentation r (x * y)).coeff - relativeClass r (x * y) =
      (toRelators r (liftPresentation r x).coeff - relativeClass r x) +
        (toRelators r (liftPresentation r y).coeff - relativeClass r y)
    rw [map_mul, Extension.mul_coeff, map_add, map_add, toRelators_cocycle,
      liftPresentation_base, liftPresentation_base, relativeClass_mul]
    abel

private lemma toRelators_fromRelators (hr : ∀ i, r i ∈ commutator (F n)) :
    (toRelators r).comp (fromRelators r) = LinearMap.id := by
  have he : (toRelators r).comp (relatorBasisMap r) = (identitySpan r).mkQ := by
    apply (Pi.basisFun ℚ (Fin s)).ext
    intro i
    have hc := Abelianization.commutator_subset_ker (liftDifference r) (hr i)
    change toRelators r (liftPresentation r (r i)).coeff - relativeClass r (r i) = 0 at hc
    have hword : relative r (r i) = evaluateRelators r (FreeGroup.of (1, i)) := by
      apply Subtype.ext
      change r i * (sectionLift r (presentation r (r i)))⁻¹ = evaluate r (FreeGroup.of (1, i))
      simp [sectionLift_one, presentation_relator, evaluate]
    have hb : Pi.basisFun ℚ (Fin s) i = (fun j => if j = i then 1 else 0) := by
      ext j
      simp [Pi.basisFun_apply, Pi.single_apply]
    change toRelators r (relatorBasisMap r (Pi.basisFun ℚ (Fin s) i)) =
      (identitySpan r).mkQ (Pi.basisFun ℚ (Fin s) i)
    rw [hb, relatorBasisMap_apply, sub_eq_zero.1 hc]
    simp only [relativeClass, hword, relatorClass_evaluate, quotientExponents, exponents,
      MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rfl
  apply LinearMap.ext
  intro q
  obtain ⟨v, rfl⟩ := (identitySpan r).mkQ_surjective q
  exact LinearMap.congr_fun he v

private def correction : Chains (Presented r) 1 →ₗ[ℚ] BarQuot (Presented r) :=
  onBars fun w => raw 1 1 - (liftPresentation r (sectionLift r (w 0))).coeff

private lemma factor_comparison (g h : Presented r) :
    fromRelators r (factor r g h) =
      (liftPresentation r (sectionLift r g)).coeff +
      (liftPresentation r (sectionLift r h)).coeff + cocycle g h -
      (liftPresentation r (sectionLift r (g * h))).coeff := by
  have he : (defect r g h).val * sectionLift r (g * h) = sectionLift r g * sectionLift r h := by
    change sectionLift r g * sectionLift r h * (sectionLift r (g * h))⁻¹ *
      sectionLift r (g * h) = _
    group
  have hc := congrArg (fun x => (liftPresentation r x).coeff) he
  have hbase : presentation r (defect r g h).val = 1 := (defect r g h).property
  simp only [map_mul, Extension.mul_coeff, liftPresentation_base, sectionLift_base,
    hbase, cocycle_one_left, add_zero] at hc
  change fromRelators r (Multiplicative.toAdd (relatorClass r (defect r g h))) = _
  rw [fromRelators_class]
  linear_combination (norm := abel) hc

/-- The factor set and the bar cocycle agree up to the coboundary of the lifted section. -/
private lemma fromRelators_toRelators :
    (fromRelators r).comp (toRelators r) + (correction r).comp (boundary (Presented r)) =
      LinearMap.id := by
  let q := (Boundaries (Presented r)).mkQ
  have he : ((fromRelators r).comp (toRelators r) +
        (correction r).comp (boundary (Presented r))).comp q = LinearMap.id.comp q := by
    apply bar_ext
    intro w
    have hw : w = ![w 0, w 1] := by
      funext j
      fin_cases j <;> rfl
    rw [hw]
    change fromRelators r (toRelators r (raw (w 0) (w 1))) +
      correction r (boundary (Presented r) (raw (w 0) (w 1))) = raw (w 0) (w 1)
    rw [toRelators_raw, factor_comparison, boundary_raw, map_sub, map_add]
    simp only [correction, onBars_apply, Matrix.cons_val_zero, cocycle]
    abel
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (Boundaries (Presented r)).mkQ_surjective x
  exact LinearMap.congr_fun he v

private def relatorEquiv (hr : ∀ i, r i ∈ commutator (F n)) :
    Cycles (Presented r) ≃ₗ[ℚ] RelatorQuot r := by
  let i := (fromRelators r).codRestrict (Cycles (Presented r)) fun x =>
    LinearMap.congr_fun (fromRelators_cycle r hr) x
  let f := (toRelators r).comp (Cycles (Presented r)).subtype
  exact LinearEquiv.ofLinearMap f i (by
    exact toRelators_fromRelators r hr) (by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have h := LinearMap.congr_fun (fromRelators_toRelators r) x.val
    change fromRelators r (toRelators r x.val) + correction r (boundary (Presented r) x.val) =
      x.val at h
    change fromRelators r (toRelators r x.val) = x.val
    rwa [LinearMap.mem_ker.1 x.property, map_zero, add_zero] at h)


/-- The kernel of the induced boundary on two-chains modulo boundaries is second homology. -/
private def homologyEquiv (G : Type) [Group G] :
    groupHomology (Rep.trivial ℚ G ℚ) 2 ≃ₗ[ℚ] Cycles G := by
  let A := Rep.trivial ℚ G ℚ
  let C := groupHomology.inhomogeneousChains A
  let S := C.sc' 3 2 1
  let e := (C.homologyIsoSc' 3 2 1 (by simp) (by simp) ≪≫ S.moduleCatHomologyIso).toLinearEquiv
  have hf : S.f = groupHomology.inhomogeneousChains.d A 2 :=
    groupHomology.inhomogeneousChains.d_def A 2
  have hg : S.g = groupHomology.inhomogeneousChains.d A 1 :=
    groupHomology.inhomogeneousChains.d_def A 1
  have hf' : S.f.hom = differential G 2 := congrArg ModuleCat.Hom.hom hf
  have hg' : S.g.hom = differential G 1 := congrArg ModuleCat.Hom.hom hg
  let f : LinearMap.ker S.g.hom →ₗ[ℚ] Cycles G :=
    ((Boundaries G).mkQ.comp (LinearMap.ker S.g.hom).subtype).codRestrict _ (by
      intro x
      change differential G 1 x.val = 0
      exact (LinearMap.congr_fun hg' x.val).symm.trans x.property)
  have hker : LinearMap.range S.moduleCatToCycles = LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      apply LinearMap.mem_ker.2
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero _).2
        ⟨y, (LinearMap.congr_fun hf' y).symm.trans (congrArg Subtype.val hy)⟩
    · intro hx
      have hx' : (Boundaries G).mkQ x.val = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.1 hx)
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx'
      exact ⟨y, Subtype.ext ((LinearMap.congr_fun hf' y).trans hy)⟩
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨v, hv⟩ := (Boundaries G).mkQ_surjective x.val
    have hz : S.g.hom v = 0 := by
      exact (LinearMap.congr_fun hg' v).trans
        ((congrArg (boundary G) hv).trans x.property)
    exact ⟨⟨v, hz⟩, Subtype.ext hv⟩
  exact e.trans ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj))

end OMA.Mo322533

open OMA.Mo322533 in
theorem OMA.solution : type_of% @OMA.S_mo_322533.main := by
  intro n s r hr
  exact ⟨(homologyEquiv (Presented r)).trans (relatorEquiv r hr)⟩
