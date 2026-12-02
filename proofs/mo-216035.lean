import OMAStatements.S_mo_216035

/-!
The counterexample glues the three closed points of a semilocal normalization over
`𝔽₃`. Along the divisor `Y = 0`, the base ring also identifies `X` and `-X`.
Frobenius powers preserve the residues at the three points and make elements invariant
under `X ↦ -X` to arbitrarily high order at `X = 0` on that divisor.
-/

namespace UnibranchCounterexample

open Polynomial
open scoped nonZeroDivisors

noncomputable section

open Ideal IsLocalization in
set_option maxHeartbeats 800000 in
/-- The maximal ideals of the normalization at `P` correspond to the maximal ideals of
the normal integral extension lying over `P`. -/
private lemma normalization_local_iff
    {C N K : Type*} [CommRing C] [IsDomain C] [CommRing N] [IsDomain N]
    [IsIntegrallyClosed N] [Field K] [Algebra C N] [Algebra C K] [Algebra N K]
    [IsScalarTower C N K] [IsFractionRing C K] [IsFractionRing N K]
    [Algebra.IsIntegral C N] (P : Ideal C) [P.IsMaximal] :
    IsLocalRing (integralClosure (Localization.AtPrime P) (FractionRing (Localization.AtPrime P))) ↔
      ∀ Q Q' : Ideal N, Q.IsMaximal → Q'.IsMaximal → Q.under C = P → Q'.under C = P → Q = Q' := by
  let M := Algebra.algebraMapSubmonoid N P.primeCompl
  let L := Localization.AtPrime P
  let D := Localization M
  let originalAlgebra : Algebra L (FractionRing L) := inferInstance
  let fractionAlgebra : Algebra L (FractionRing L) := OreLocalization.instAlgebra
  have halg : originalAlgebra = fractionAlgebra := by
    apply Algebra.algebra_ext
    intro a
    let f := @algebraMap L (FractionRing L) _ _ originalAlgebra
    let g := @algebraMap L (FractionRing L) _ _ fractionAlgebra
    change f a = g a
    have hcomp : f.comp (algebraMap C L) = g.comp (algebraMap C L) := by
      change (IsLocalization.lift (M := P.primeCompl) (S := L)
        (g := algebraMap C (FractionRing L)) _).comp (algebraMap C L) = _
      rw [IsLocalization.lift_comp]
      rfl
    exact RingHom.congr_fun (IsLocalization.ringHom_ext P.primeCompl hcomp) a
  have hCN : Function.Injective (algebraMap C N) := by
    intro a b h
    apply IsFractionRing.injective C K
    simp only [IsScalarTower.algebraMap_eq C N K, RingHom.comp_apply, h]
  have hM : M ≤ N⁰ := by
    rintro _ ⟨b, hb, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff _ hCN).mpr fun h => hb (h ▸ P.zero_mem)
  have : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D hM
  have : IsIntegrallyClosed D := isIntegrallyClosed_of_isLocalization D M hM
  let : Algebra L K :=
    localizationAlgebraOfSubmonoidLe L K P.primeCompl C⁰ P.primeCompl_le_nonZeroDivisors
  let : Algebra D K := localizationAlgebraOfSubmonoidLe D K M N⁰ hM
  have : IsScalarTower C L K :=
    localization_isScalarTower_of_submonoid_le L K P.primeCompl C⁰ P.primeCompl_le_nonZeroDivisors
  have : IsScalarTower N D K := localization_isScalarTower_of_submonoid_le D K M N⁰ hM
  have : IsFractionRing L K := IsFractionRing.isFractionRing_of_isLocalization P.primeCompl L K
    P.primeCompl_le_nonZeroDivisors
  have : IsFractionRing D K := IsFractionRing.isFractionRing_of_isLocalization M D K hM
  have : IsScalarTower L D K := IsScalarTower.of_algebraMap_eq' (R := L) (S := D) (A := K) (by
    apply IsLocalization.ringHom_ext P.primeCompl
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq C L D,
      IsScalarTower.algebraMap_eq C N D, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq N D K, ← IsScalarTower.algebraMap_eq C N K,
      ← IsScalarTower.algebraMap_eq C L K])
  have : Algebra.IsIntegral L D := ⟨isIntegral_localization (M := P.primeCompl)⟩
  let : Algebra L (FractionRing L) := fractionAlgebra
  have : IsFractionRing L (FractionRing L) := Localization.isLocalization
  let e : integralClosure L (FractionRing L) ≃+* D :=
    ((FractionRing.algEquiv (A := L) K).mapIntegralClosure.trans
        (IsIntegralClosure.equiv L (integralClosure L K) K D)).toRingEquiv
  have he : IsLocalRing (integralClosure L (FractionRing L)) ↔ IsLocalRing D :=
    ⟨fun _ => e.isLocalRing, fun _ => e.symm.isLocalRing⟩
  change IsLocalRing ↥(@integralClosure L (FractionRing L) _ _ originalAlgebra) ↔ _
  rw [halg, he]
  have contracted (J : Ideal D) (hJ : J.IsMaximal) :
      (J.under N).IsMaximal ∧ (J.under N).under C = P := by
    have := hJ
    have hl : J.under L = IsLocalRing.maximalIdeal L :=
      IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under L J)
    have hp : (J.under N).under C = P := by
      rw [Ideal.under_under, ← Ideal.under_under (B := L), hl,
        IsLocalization.AtPrime.under_maximalIdeal L P]
    refine ⟨Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := C) _ ?_, hp⟩
    rw [← Ideal.under_def, hp]
    infer_instance
  have extended (Q : Ideal N) (hQ : Q.IsMaximal) (hp : Q.under C = P) :
      (Q.map (algebraMap N D)).IsMaximal ∧ (Q.map (algebraMap N D)).under N = Q := by
    have := hQ
    have : Q.LiesOver P := ⟨hp.symm⟩
    have hq := IsLocalization.AtPrime.under_map_of_isMaximal N P D Q
    have : ((Q.map (algebraMap N D)).under N).IsMaximal := hq.symm ▸ hQ
    exact ⟨Ideal.IsMaximal.of_isLocalization_of_disjoint M, hq⟩
  constructor
  · intro h Q Q' hQ hQ' hp hp'
    have := h
    obtain ⟨h₁, h₂⟩ := extended Q hQ hp
    obtain ⟨h₁', h₂'⟩ := extended Q' hQ' hp'
    have heq : Q.map (algebraMap N D) = Q'.map (algebraMap N D) :=
      (IsLocalRing.eq_maximalIdeal h₁).trans (IsLocalRing.eq_maximalIdeal h₁').symm
    exact h₂.symm.trans ((congrArg (Ideal.under N) heq).trans h₂')
  · intro h
    obtain ⟨J, hJ⟩ := Ideal.exists_maximal D
    apply IsLocalRing.of_unique_max_ideal
    refine ⟨J, hJ, fun I hI => ?_⟩
    obtain ⟨hi, hi'⟩ := contracted I hI
    obtain ⟨hj, hj'⟩ := contracted J hJ
    exact (IsLocalization.orderEmbedding M D).injective (h _ _ hi hj hi' hj')

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev k := ZMod 3

private def denominators : Submonoid k[X] where
  carrier := {p | ∀ c : k, p.eval c ≠ 0}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    change ∀ c : k, (p * q).eval c ≠ 0
    intro c
    rw [eval_mul]
    exact mul_ne_zero (hp c) (hq c)

private abbrev B := Localization denominators

private lemma denominators_le : denominators ≤ k[X]⁰ := by
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero]
  rintro rfl
  exact hp 0 (by simp)

local instance : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B denominators_le

local instance : IsPrincipalIdealRing B where
  principal J := by
    rw [← IsLocalization.map_under denominators B J]
    exact (inferInstance : (J.under k[X]).IsPrincipal).map_ringHom (algebraMap k[X] B)

private def evalB (c : k) : B →+* k :=
  IsLocalization.lift (M := denominators) (g := Polynomial.evalRingHom c)
    (fun s => isUnit_iff_ne_zero.mpr (s.property c))

@[simp] private lemma evalB_alg (c : k) (p : k[X]) :
    evalB c (algebraMap k[X] B p) = p.eval c := IsLocalization.lift_eq _ p

private lemma isUnit_B (a : B) : IsUnit a ↔ ∀ c : k, evalB c a ≠ 0 := by
  refine ⟨fun h c => isUnit_iff_ne_zero.mp (h.map (evalB c)), fun h => ?_⟩
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj denominators a
  have hp : p ∈ denominators := by
    intro c
    rw [← evalB_alg, ← hpq, map_mul, evalB_alg]
    exact mul_ne_zero (h c) (q.property c)
  exact isUnit_of_mul_isUnit_left (hpq.symm ▸ IsLocalization.map_units B ⟨p, hp⟩)

private def negateX : k[X] →+* k[X] := Polynomial.compRingHom (-Polynomial.X)

private lemma negateX_mem {p : k[X]} (hp : p ∈ denominators) : negateX p ∈ denominators := by
  intro c
  simpa [negateX, Polynomial.eval_comp] using hp (-c)

private def sigma : B →+* B :=
  IsLocalization.map (M := denominators) (T := denominators) B negateX
    (fun _ hp => negateX_mem hp)

@[simp] private lemma sigma_alg (p : k[X]) :
    sigma (algebraMap k[X] B p) = algebraMap k[X] B (negateX p) :=
  IsLocalization.map_eq _ p

private lemma sigma_involutive (a : B) : sigma (sigma a) = a := by
  have h : sigma.comp sigma = RingHom.id B := by
    apply IsLocalization.ringHom_ext denominators
    apply RingHom.ext
    intro p
    change sigma (sigma (algebraMap k[X] B p)) = algebraMap k[X] B p
    simp [negateX, Polynomial.comp_assoc]
  exact RingHom.congr_fun h a

private lemma evalB_sigma (c : k) (a : B) : evalB c (sigma a) = evalB (-c) a := by
  have h : (evalB c).comp sigma = evalB (-c) := by
    apply IsLocalization.ringHom_ext denominators
    apply RingHom.ext
    intro p
    change evalB c (sigma (algebraMap k[X] B p)) = evalB (-c) (algebraMap k[X] B p)
    simp [negateX, Polynomial.eval_comp]
  exact RingHom.congr_fun h a

private abbrev A := PowerSeries B
private abbrev constantY : A →+* B := PowerSeries.constantCoeff

private def evalA (c : k) : A →+* k := (evalB c).comp constantY

private def constants (c : k) : A := PowerSeries.C (algebraMap k[X] B (Polynomial.C c))

@[simp] private lemma evalA_constants (c d : k) : evalA c (constants d) = d := by
  simp [evalA, constants]

@[simp] private lemma constantY_constants (d : k) :
    constantY (constants d) = algebraMap k[X] B (Polynomial.C d) := by
  simp [constants]

private lemma isUnit_A (a : A) : IsUnit a ↔ ∀ c : k, evalA c a ≠ 0 :=
  PowerSeries.isUnit_iff_constantCoeff.trans (isUnit_B _)

private def base : Subring A where
  carrier := {a | sigma (constantY a) = constantY a ∧ ∀ c : k, evalA c a = evalA 0 a}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    exact ⟨by simp [ha, hb], fun c => by simp [ha' c, hb' c]⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    exact ⟨by simp [ha, hb], fun c => by simp [ha' c, hb' c]⟩
  neg_mem' {a} ha := by
    obtain ⟨ha, ha'⟩ := ha
    exact ⟨by simp [ha], fun c => by simp [ha' c]⟩

private abbrev R := ↥base

private lemma base_mem (a : A) : a ∈ base ↔
    sigma (constantY a) = constantY a ∧ ∀ c : k, evalA c a = evalA 0 a := Iff.rfl

private lemma constants_mem (c : k) : constants c ∈ base := by
  rw [base_mem]
  simp [negateX]

private lemma map_inv_eq {D : Type*} [CommRing D] (f g : A →+* D) (u : Aˣ)
    (h : f (u : A) = g (u : A)) : f (↑u⁻¹ : A) = g (↑u⁻¹ : A) := by
  have hh : Units.map f.toMonoidHom u = Units.map g.toMonoidHom u := Units.ext h
  exact congrArg (fun v : Dˣ => ((v⁻¹ : Dˣ) : D)) hh

private lemma base_isUnit (a : R) (h : evalA 0 a ≠ 0) : IsUnit a := by
  have ha := (base_mem (a : A)).mp a.property
  obtain ⟨u, hu⟩ := (isUnit_A a).mpr (fun c => ha.2 c ▸ h)
  have huv : (↑u⁻¹ : A) ∈ base := (base_mem _).mpr ⟨
    map_inv_eq (sigma.comp constantY) constantY u (by simpa [hu] using ha.1),
    fun c => map_inv_eq (evalA c) (evalA 0) u (by simpa [hu] using ha.2 c)⟩
  refine isUnit_iff_exists_inv.mpr ⟨⟨↑u⁻¹, huv⟩, Subtype.ext ?_⟩
  change (a : A) * (↑u⁻¹ : A) = 1
  rw [← hu, Units.mul_inv]

local instance : IsLocalRing R := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases h : evalA 0 a = 0
  · right
    apply base_isUnit
    change evalA 0 (1 - (a : A)) ≠ 0
    simp [h]
  · exact Or.inl (base_isUnit a h)

private def y : A := PowerSeries.X

private lemma y_mul_mem (a : A) : y * a ∈ base := by
  simp [base_mem, y, evalA]

private lemma y_ne_zero : y ≠ 0 := PowerSeries.X_ne_zero

private lemma evalA_ker_maximal (c : k) : (RingHom.ker (evalA c)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun d => ⟨constants d, evalA_constants c d⟩)

private lemma evalA_all_maximal (I : Ideal A) (hI : I.IsMaximal) :
    ∃ c : k, I = RingHom.ker (evalA c) := by
  classical
  have hsub : (I : Set A) ⊆ ⋃ c ∈ (Finset.univ : Finset k), ↑(RingHom.ker (evalA c)) := by
    intro a ha
    have hu : ¬ IsUnit a := fun h => hI.ne_top (I.eq_top_of_isUnit_mem ha h)
    have he : ∃ c : k, evalA c a = 0 := by
      simpa only [isUnit_A, not_forall, not_not] using hu
    obtain ⟨c, hc⟩ := he
    exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_univ _, hc⟩
  obtain ⟨c, -, hle⟩ := (Ideal.subset_union_prime (0 : k) 0
    (fun i _ _ _ => (evalA_ker_maximal i).isPrime)).mp hsub
  exact ⟨c, hI.eq_of_le (evalA_ker_maximal c).ne_top hle⟩

private def x : B := algebraMap k[X] B Polynomial.X

@[simp] private lemma evalB_x (c : k) : evalB c x = c := by simp [x]

private lemma evalA_ker_injective : Function.Injective (fun c : k => RingHom.ker (evalA c)) := by
  intro c d h
  change RingHom.ker (evalA c) = RingHom.ker (evalA d) at h
  have hm : PowerSeries.C x - constants c ∈ RingHom.ker (evalA c) := by
    simp [RingHom.mem_ker, evalA, constants]
  rw [h] at hm
  exact (sub_eq_zero.mp (by simpa [RingHom.mem_ker, evalA, constants] using hm)).symm

local instance : Algebra R A := base.subtype.toAlgebra

private lemma base_to_A (r : R) : algebraMap R A r = (r : A) := rfl

local instance : Algebra.IsIntegral R A := by
  constructor
  intro a
  -- The symmetric functions of `a³ - a` and its reflected lift have zero residues.
  let b := PowerSeries.C (sigma (constantY a))
  let u := a ^ 3 - a
  let v := b ^ 3 - b
  have hv : constantY v = sigma (constantY u) := by simp [u, v, b]
  have hσv : sigma (constantY v) = constantY u := by rw [hv, sigma_involutive]
  have hev (c : k) (t : A) : evalA c (t ^ 3 - t) = 0 := by
    simp only [map_sub, map_pow, ZMod.pow_card, sub_self]
  let s : R := ⟨u + v, (base_mem _).mpr ⟨by
    simp only [map_add, hσv, ← hv, add_comm], fun c => by simp [u, v, hev]⟩⟩
  let p : R := ⟨u * v, (base_mem _).mpr ⟨by
    simp only [map_mul, hσv, ← hv, mul_comm], fun c => by simp [u, v, hev]⟩⟩
  have hu : IsIntegral R u := by
    refine ⟨(X - C s) * X + C p, ?_, ?_⟩
    · apply ((monic_X_sub_C s).mul monic_X).add_of_left
      exact lt_of_le_of_lt degree_C_le (by rw [degree_mul, degree_X_sub_C, degree_X]; decide)
    · simp [base_to_A, s, p]
      ring
  have hmonic : (X ^ 3 - X : R[X]).Monic :=
    (monic_X_pow 3).sub_of_left (by rw [degree_X, degree_X_pow]; decide)
  apply IsIntegral.of_aeval_monic hmonic
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simp : (X : R[X]).natDegree <
        (X ^ 3 : R[X]).natDegree), natDegree_X_pow]
    decide
  · simpa only [map_sub, map_pow, aeval_X] using hu

local instance : FaithfulSMul R A :=
  (faithfulSMul_iff_algebraMap_injective R A).mpr Subtype.val_injective

local instance : IsFractionRing R (FractionRing A) := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
  refine ⟨⟨y * a, y_mul_mem a⟩, ⟨y * b, y_mul_mem b⟩, ?_⟩
  rw [IsScalarTower.algebraMap_apply R A, IsScalarTower.algebraMap_apply R A]
  change _ = algebraMap A (FractionRing A) (y * a) / algebraMap A (FractionRing A) (y * b)
  simp only [map_mul, mul_div_mul_left _ _ ((map_ne_zero_iff _ (IsFractionRing.injective A
    (FractionRing A))).mpr y_ne_zero)]

private def normMap : A →ₐ[R] FractionRing R :=
  (IsLocalization.algEquiv R⁰ (FractionRing A) (FractionRing R)).toAlgHom.comp
    (IsScalarTower.toAlgHom R A (FractionRing A))

private lemma normMap_injective : Function.Injective normMap :=
  (IsLocalization.algEquiv R⁰ (FractionRing A) (FractionRing R)).injective.comp
    (IsFractionRing.injective A (FractionRing A))

private lemma normMap_range : normMap.range = integralClosure R (FractionRing R) := by
  have h : (IsScalarTower.toAlgHom R A (FractionRing A)).range =
      integralClosure R (FractionRing A) := by
    ext z
    change (∃ a : A, algebraMap A (FractionRing A) a = z) ↔ IsIntegral R z
    constructor
    · rintro ⟨a, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (R := R) a).map
        (IsScalarTower.toAlgHom R A (FractionRing A))
    · intro hz
      exact IsIntegrallyClosed.isIntegral_iff.mp (hz.tower_top (A := A))
  unfold normMap
  rw [AlgHom.range_comp, h, integralClosure_map_algEquiv]

private def originIdeal : Ideal B := Ideal.span {x}

private lemma originIdeal_ne_top : originIdeal ≠ ⊤ := by
  have h : originIdeal ≤ RingHom.ker (evalB 0) := by
    rw [originIdeal, Ideal.span_le, Set.singleton_subset_iff]
    change evalB 0 x = 0
    exact evalB_x 0
  exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) h

private lemma mem_originIdeal (b : B) (hb : evalB 0 b = 0) : b ∈ originIdeal := by
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj denominators b
  have hp : p.eval 0 = 0 := by
    rw [← evalB_alg, ← hpq, map_mul, hb, zero_mul]
  have hxp : Polynomial.X ∣ p :=
    Polynomial.X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  have h : b * algebraMap k[X] B q ∈ originIdeal := by
    rw [hpq, originIdeal, Ideal.mem_span_singleton]
    exact map_dvd (algebraMap k[X] B) hxp
  obtain ⟨q', hq'⟩ := (IsLocalization.map_units B q).exists_right_inv
  have hh := originIdeal.mul_mem_right q' h
  rwa [mul_assoc, hq', mul_one] at hh

private lemma sigma_sub_mem (b : B) : sigma b - b ∈ originIdeal := by
  apply mem_originIdeal
  simp [evalB_sigma]

local instance : CharP B 3 :=
  CharP.of_ringHom_of_ne_zero ((algebraMap k[X] B).comp Polynomial.C) 3 (by decide)

private def congruenceSubalgebra (n : ℕ) : Subalgebra R A :=
  let q := Ideal.Quotient.mk (originIdeal ^ (3 ^ n))
  { (q.comp (sigma.comp constantY)).eqLocus (q.comp constantY) with
    algebraMap_mem' := fun r => congrArg q ((base_mem (r : A)).mp r.property).1 }

private lemma mem_congruenceSubalgebra (n : ℕ) (a : A) :
    a ∈ congruenceSubalgebra n ↔ sigma (constantY a) - constantY a ∈ originIdeal ^ (3 ^ n) :=
  Ideal.Quotient.eq

private lemma pow_mem_congruenceSubalgebra (n : ℕ) (a : A) :
    a ^ (3 ^ n) ∈ congruenceSubalgebra n := by
  rw [mem_congruenceSubalgebra, map_pow, map_pow,
    ← sub_pow_char_pow (p := 3) (sigma (constantY a)) (constantY a)]
  exact Ideal.pow_mem_pow (sigma_sub_mem _) _

private lemma invariant_of_mem_congruence (a : A)
    (ha : ∀ n : ℕ, a ∈ congruenceSubalgebra n) :
    sigma (constantY a) = constantY a := by
  have h : sigma (constantY a) - constantY a ∈ ⨅ n : ℕ, originIdeal ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    exact Ideal.pow_le_pow_right (Nat.lt_pow_self (n := n) (by decide : 1 < 3)).le
      ((mem_congruenceSubalgebra n a).mp (ha n))
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ originIdeal_ne_top, Ideal.mem_bot] at h
  exact sub_eq_zero.mp h

private def separates (U : Subalgebra R A) : Prop :=
  ∀ c d : k, c ≠ d → ∃ a : A, a ∈ U ∧ evalA c a = 0 ∧ evalA d a ≠ 0

private lemma separates_inf (U : Subalgebra R A) (hU : separates U) (n : ℕ) :
    separates (U ⊓ congruenceSubalgebra n) := by
  intro c d hcd
  obtain ⟨a, ha, hc, hd⟩ := hU c d hcd
  exact ⟨a ^ (3 ^ n), ⟨U.pow_mem ha _, pow_mem_congruenceSubalgebra n a⟩,
    by simpa only [map_pow, ZMod.pow_card_pow] using hc,
    by simpa only [map_pow, ZMod.pow_card_pow] using hd⟩

private lemma fractionRing_tower
    {D E K : Type*} [CommRing D] [IsDomain D] [CommRing E] [Field K]
    [Algebra D E] [Algebra D K] [Algebra E K] [IsScalarTower D E K] [IsFractionRing D K]
    (h : Function.Injective (algebraMap E K)) : IsFractionRing E K := by
  have : FaithfulSMul E K := (faithfulSMul_iff_algebraMap_injective E K).mpr h
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective D z
  exact ⟨algebraMap D E a, algebraMap D E b, by
    simp only [← IsScalarTower.algebraMap_apply]⟩

open OMA.S_mo_216035 in
set_option maxHeartbeats 1000000 in
/-- Unibranchness of an intermediate ring is equivalent to separating the three branches. -/
private lemma unibranch_iff_separates (U : Subalgebra R A) :
    IsUnibranchAbove R (U.map normMap) ↔ separates U := by
  let S := U.map normMap
  let e : U ≃ₐ[R] S := U.equivMapOfInjective normMap normMap_injective
  let f : S →ₐ[R] A := U.val.comp e.symm.toAlgHom
  have hf (a : S) : normMap (f a) = (a : FractionRing R) := by
    change (↑(e (e.symm a)) : FractionRing R) = ↑a
    rw [e.apply_symm_apply]
  have hf_e (a : U) : f (e a) = (a : A) := by
    change (↑(e.symm (e a)) : A) = ↑a
    rw [e.symm_apply_apply]
  let : Algebra A (FractionRing R) := normMap.toRingHom.toAlgebra
  have : IsScalarTower R A (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq fun r => (normMap.commutes r).symm
  have : IsFractionRing A (FractionRing R) := fractionRing_tower (D := R) normMap_injective
  let : Algebra S A := f.toRingHom.toAlgebra
  have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have : Algebra.IsIntegral S A := Algebra.IsIntegral.tower_top R
  have : IsScalarTower S A (FractionRing R) := IsScalarTower.of_algebraMap_eq fun a => (hf a).symm
  have : IsFractionRing S (FractionRing R) := fractionRing_tower (D := R) Subtype.val_injective
  have hS : S ≤ integralClosure R (FractionRing R) := by
    rw [← normMap_range]
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have : Algebra.IsIntegral R S := le_integralClosure_iff_isIntegral.mp hS
  let P (c : k) : Ideal S := (RingHom.ker (evalA c)).under S
  have hP (c : k) : (P c).IsMaximal := by
    have := evalA_ker_maximal c
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
  have hmem (c : k) (t : S) : t ∈ P c ↔ evalA c (f t) = 0 := Iff.rfl
  constructor
  · intro h
    have hi : Function.Injective P := by
      intro c d hcd
      have := hP c
      have hR : (P c).comap (algebraMap R S) = IsLocalRing.maximalIdeal R :=
        IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under R (P c))
      have hQ := (normalization_local_iff (N := A) (K := FractionRing R) (P c)).mp
        (h.2 (P c) hR) _ _ (evalA_ker_maximal c) (evalA_ker_maximal d) rfl hcd.symm
      exact evalA_ker_injective hQ
    intro c d hcd
    have hle : ¬ P c ≤ P d := fun h =>
      hcd (hi ((hP c).eq_of_le (hP d).ne_top h))
    have hh : ∃ t : S, t ∈ P c ∧ t ∉ P d := by
      classical
      by_contra! h
      exact hle (fun t ht => h t ht)
    obtain ⟨t, hc, hd⟩ := hh
    exact ⟨f t, (e.symm t).property, (hmem c t).mp hc, (hmem d t).not.mp hd⟩
  · intro hsep
    refine ⟨hS, ?_⟩
    intro P' _ _
    apply (normalization_local_iff (N := A) (K := FractionRing R) P').mpr
    intro Q Q' hQ hQ' hq hq'
    obtain ⟨c, rfl⟩ := evalA_all_maximal Q hQ
    obtain ⟨d, rfl⟩ := evalA_all_maximal Q' hQ'
    have hcd : P c = P d := hq.trans hq'.symm
    suffices c = d by rw [this]
    by_contra hn
    obtain ⟨a, ha, hc, hd⟩ := hsep c d hn
    let t := e ⟨a, ha⟩
    have ht : t ∈ P c := (hmem c t).mpr (by simpa only [t, hf_e] using hc)
    exact hd (by simpa only [t, hf_e] using (hmem d t).mp (hcd ▸ ht))

open OMA.S_mo_216035 in
private theorem no_minimal : ¬ (type_of% @OMA.S_mo_216035.main) := by
  classical
  intro h
  obtain ⟨S, hS, hminimal⟩ := h R
  let U := S.comap normMap
  have hUS : U.map normMap = S := Subalgebra.map_comap_eq_self (normMap_range.symm ▸ hS.1)
  have hU : separates U := unibranch_iff_separates U |>.mp (hUS.symm ▸ hS)
  have hle (n : ℕ) : U ≤ congruenceSubalgebra n := by
    let V := U ⊓ congruenceSubalgebra n
    have hv : IsUnibranchAbove R (V.map normMap) :=
      (unibranch_iff_separates V).mpr (separates_inf U hU n)
    have hvS : V.map normMap ≤ S := hUS ▸ Subalgebra.map_mono inf_le_left
    have hVU : V = U :=
      Subalgebra.map_injective normMap_injective ((hminimal _ hv hvS).trans hUS.symm)
    exact hVU ▸ (inf_le_right : V ≤ congruenceSubalgebra n)
  obtain ⟨a, ha, hc, hd⟩ := hU 1 (-1) (by decide)
  have hinv := invariant_of_mem_congruence a (fun n => hle n ha)
  apply hd
  change evalB (-1) (constantY a) = 0
  rw [← evalB_sigma 1, hinv]
  exact hc

end
end UnibranchCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216035.main) := by
  exact UnibranchCounterexample.no_minimal
