import OMAStatements.S_mo_97704
import Mathlib

open Polynomial nonZeroDivisors

namespace OMA_Helpers

theorem lift_dom {D E Ω : Type} [CommRing D] [IsDomain D] [CommRing E] [IsDomain E] [Algebra D E]
    [Algebra.IsIntegral D E] [Field Ω] [IsAlgClosed Ω] [FaithfulSMul D E] [Algebra D Ω]
    [FaithfulSMul D Ω] : Nonempty (E →ₐ[D] Ω) := ⟨IsAlgClosed.lift⟩

theorem ext_hom {B A Ω : Type} [CommRing B] [CommRing A] [Algebra B A] [Algebra.IsIntegral B A]
    (hinj : Function.Injective (algebraMap B A)) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω) :
    ∃ y : A →+* Ω, y.comp (algebraMap B A) = φ := by
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hinj
  obtain ⟨⟨Q, hQ⟩, h⟩ := Algebra.IsIntegral.comap_surjective B A ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have h' : Q.comap (algebraMap B A) = RingHom.ker φ := congrArg PrimeSpectrum.asIdeal h
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : Q.LiesOver (RingHom.ker φ) := ⟨h'.symm⟩
  letI : Algebra (B ⧸ RingHom.ker φ) Ω := (RingHom.kerLift φ).toAlgebra
  have : FaithfulSMul (B ⧸ RingHom.ker φ) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective φ)
  have : Algebra.IsIntegral (B ⧸ RingHom.ker φ) (A ⧸ Q) := inferInstance
  have : FaithfulSMul (B ⧸ RingHom.ker φ) (A ⧸ Q) := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : Ideal.Quotient.mk Q (algebraMap B A b) = 0 := hb
    rw [Ideal.Quotient.eq_zero_iff_mem] at hb' ⊢
    rw [← h']
    exact hb'
  obtain ⟨f⟩ := lift_dom (D := B ⧸ RingHom.ker φ) (E := A ⧸ Q) (Ω := Ω)
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext b
  exact f.commutes (Ideal.Quotient.mk _ b)

theorem pseudo {R : Type} [CommRing R] (P : R[X]) (hP : 0 < P.natDegree) (N : ℕ) :
    ∀ q : R[X], q.natDegree < N → ∃ (m : ℕ) (s r : R[X]), C (P.leadingCoeff ^ m) * q = P * s + r ∧
      r.natDegree < P.natDegree := by
  induction N with
  | zero => intro q h; omega
  | succ N ih =>
    intro q hq
    by_cases h : q.natDegree < P.natDegree
    · exact ⟨0, 0, q, by simp, h⟩
    push Not at h
    obtain ⟨m, s, r, h1, h2⟩ := ih (C P.leadingCoeff * q - P * (C q.leadingCoeff * X ^ (q.natDegree - P.natDegree))) (by
      have h3 : (C P.leadingCoeff * q - P * (C q.leadingCoeff * X ^ (q.natDegree - P.natDegree))).natDegree ≤ q.natDegree := by
        refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
        refine natDegree_mul_le.trans ?_
        have := natDegree_C_mul_X_pow_le q.leadingCoeff (q.natDegree - P.natDegree)
        omega
      have h4 : (C P.leadingCoeff * q - P * (C q.leadingCoeff * X ^ (q.natDegree - P.natDegree))).coeff q.natDegree = 0 := by
        rw [coeff_sub, coeff_C_mul, ← mul_assoc, coeff_mul_X_pow', if_pos (by omega), coeff_mul_C,
          Nat.sub_sub_self h]
        simp
      have := natDegree_le_pred h3 h4
      omega)
    refine ⟨m + 1, s + C (P.leadingCoeff ^ m) * (C q.leadingCoeff * X ^ (q.natDegree - P.natDegree)), r, ?_, h2⟩
    rw [pow_succ, C_mul]
    linear_combination h1

theorem data (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [IsDomain A]
      [Algebra R A] (hinj : Function.Injective (algebraMap R A)) [Module.Finite R A] :
    ∃ (θ : A) (P U V : R[X]) (d : R), P.natDegree = Module.finrank R A ∧ 0 < P.natDegree ∧ aeval θ P = 0 ∧
      U * P + V * derivative P = C d ∧ d ≠ 0 ∧
      (∀ q : R[X], q ≠ 0 → aeval θ q = 0 → P.natDegree ≤ q.natDegree) ∧
      (∀ a : A, ∃ h : R, h ≠ 0 ∧ ∃ q : R[X], h • a = aeval θ q) := by
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  let K := FractionRing R
  let L := FractionRing A
  letI : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := inferInstance
  have hfin : Module.Finite K L := Module.Finite.of_isLocalization R A R⁰
  have hrank : Module.finrank K L = Module.finrank R A := IsFractionRing.finrank_eq R K A L
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hAL : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K L
  obtain ⟨θ, r, hr, hθ⟩ : ∃ θ : A, ∃ r : R, r ≠ 0 ∧ algebraMap A L θ = algebraMap R L r * β := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) β
    obtain ⟨c, d, hd, h⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R a (nonZeroDivisors.ne_zero hb)
    refine ⟨c, d, hd, ?_⟩
    have hb0 : algebraMap A L b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
    have h' := congrArg (algebraMap A L) h
    rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply] at h'
    rw [← mul_div_assoc, h', mul_div_cancel_left₀ _ hb0]
  have hr' : algebraMap R K r ≠ 0 := by simpa using hr
  have htop : IntermediateField.adjoin K {algebraMap A L θ} = ⊤ := by
    rw [eq_top_iff, ← hβ, IntermediateField.adjoin_simple_le_iff]
    have : β = algebraMap K L (algebraMap R K r)⁻¹ * algebraMap A L θ := by
      rw [hθ, ← mul_assoc, IsScalarTower.algebraMap_apply R K L, ← map_mul, inv_mul_cancel₀ hr', map_one, one_mul]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)
  have hint : IsIntegral K (algebraMap A L θ) := Algebra.IsIntegral.isIntegral _
  set p := minpoly K (algebraMap A L θ) with hp
  have hdeg : p.natDegree = Module.finrank R A := by
    rw [← hrank, hp, ← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hae : ∀ q : R[X], algebraMap A L (aeval θ q) = aeval (algebraMap A L θ) (q.map (algebraMap R K)) := by
    intro q
    rw [aeval_map_algebraMap, aeval_algebraMap_apply]
  obtain ⟨b, hb, hP⟩ := IsLocalization.integerNormalization_spec R⁰ p
  have hb0 : algebraMap R K b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  have hP' : (IsLocalization.integerNormalization R⁰ p).map (algebraMap R K) = C (algebraMap R K b) * p := by
    rw [hP, ← smul_eq_C_mul, algebraMap_smul]
  have hsep : ((IsLocalization.integerNormalization R⁰ p).map (algebraMap R K)).Separable := by
    rw [hP']
    exact (minpoly.irreducible hint).separable.unit_mul (isUnit_C.mpr hb0.isUnit)
  set P := IsLocalization.integerNormalization R⁰ p with hPdef
  have hPdeg : P.natDegree = p.natDegree := by
    rw [← natDegree_map_eq_of_injective hRK, hP', natDegree_C_mul hb0]
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨b1, hb1, hU⟩ := IsLocalization.integerNormalization_spec R⁰ u
  obtain ⟨b2, hb2, hV⟩ := IsLocalization.integerNormalization_spec R⁰ v
  refine ⟨θ, P, C b2 * IsLocalization.integerNormalization R⁰ u, C b1 * IsLocalization.integerNormalization R⁰ v,
    b1 * b2, hPdeg.trans hdeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPdeg]; exact minpoly.natDegree_pos hint
  · apply hAL
    rw [hae, hP', map_mul, hp, minpoly.aeval, mul_zero, map_zero]
  · apply Polynomial.map_injective _ hRK
    simp only [Polynomial.map_add, Polynomial.map_mul, hU, hV, map_C, ← derivative_map]
    rw [← algebraMap_smul K b1 u, ← algebraMap_smul K b2 v, smul_eq_C_mul, smul_eq_C_mul, map_mul, C_mul]
    linear_combination (C (algebraMap R K b1) * C (algebraMap R K b2)) * huv
  · exact mul_ne_zero (nonZeroDivisors.ne_zero hb1) (nonZeroDivisors.ne_zero hb2)
  · intro q hq h
    rw [hPdeg, ← natDegree_map_eq_of_injective hRK q]
    apply natDegree_le_natDegree
    apply minpoly.degree_le_of_ne_zero
    · rwa [Ne, Polynomial.map_eq_zero_iff hRK]
    · rw [← hae, h, map_zero]
  · intro a
    have ha : algebraMap A L a ∈ IntermediateField.adjoin K {algebraMap A L θ} := by rw [htop]; trivial
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, hq⟩ := ha
    change aeval (algebraMap A L θ) q = algebraMap A L a at hq
    obtain ⟨h, hh, hQ⟩ := IsLocalization.integerNormalization_spec R⁰ q
    refine ⟨h, nonZeroDivisors.ne_zero hh, IsLocalization.integerNormalization R⁰ q, ?_⟩
    apply hAL
    rw [hae, hQ, ← algebraMap_smul K h q, smul_eq_C_mul, map_mul, hq, aeval_C, Algebra.smul_def,
      map_mul, ← IsScalarTower.algebraMap_apply R A L, ← IsScalarTower.algebraMap_apply R K L]

theorem data' (R A : Type) [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
      [Algebra R A] [Module.Finite R A] (θ : A)
      (H : ∀ a : A, ∃ h : R, h ≠ 0 ∧ ∃ q : R[X], h • a = aeval θ q) :
      ∃ h : R, h ≠ 0 ∧ ∀ a : A, ∃ q : R[X], h • a = aeval θ q := by
  let S : Submodule R A := Subalgebra.toSubmodule (aeval (R := R) θ).range
  have hT : Module.IsTorsion R (A ⧸ S) := by
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨h, h0, q, hq⟩ := H a
    refine ⟨⟨h, mem_nonZeroDivisors_of_ne_zero h0⟩, ?_⟩
    change h • (Submodule.Quotient.mk a : A ⧸ S) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hq]
    exact ⟨q, rfl⟩
  obtain ⟨h, h1, h2⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hT
  refine ⟨h, nonZeroDivisors.ne_zero h2, fun a => ?_⟩
  have := Submodule.mem_annihilator.mp h1 (Submodule.Quotient.mk a : A ⧸ S) trivial
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  obtain ⟨q, hq⟩ := this
  exact ⟨q, hq.symm⟩

theorem hom_eval {R A Ω : Type} [CommRing R] [CommRing A] [Algebra R A] [Field Ω]
    (x : R →+* Ω) (y : A →+* Ω) (hy : y.comp (algebraMap R A) = x) (θ : A) (q : R[X]) :
    y (aeval θ q) = q.eval₂ x (y θ) := by
  rw [aeval_def, hom_eval₂, hy]

theorem part2 (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [IsDomain A]
      [Algebra R A] (hinj : Function.Injective (algebraMap R A)) [Module.Finite R A] :
      ∃ g : R, g ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : R →+* Ω),
        Finite (OMA.S_mo_97704.Fibre A x) ∧ Nonempty (OMA.S_mo_97704.Fibre A x) ∧
          (x g ≠ 0 → Nat.card (OMA.S_mo_97704.Fibre A x) = Module.finrank R A) := by
  obtain ⟨θ, P, U, V, d, h1, h2, h3, h4, h5, h6, h7⟩ := data R A hinj
  obtain ⟨h, h8, h9⟩ := data' R A θ h7
  have hP0 : P ≠ 0 := by rintro rfl; simp at h2
  refine ⟨P.leadingCoeff * d * h, mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP0) h5) h8, ?_⟩
  intro Ω _ _ x
  refine ⟨?_, ?_, ?_⟩
  · letI := x.toAlgebra
    refine Finite.of_injective (β := A →ₐ[R] Ω)
      (fun y => { y.1 with commutes' := fun r => RingHom.congr_fun y.2 r }) ?_
    intro y z hyz
    apply Subtype.ext
    ext a
    exact AlgHom.congr_fun hyz a
  · obtain ⟨y, hy⟩ := ext_hom hinj x
    exact ⟨⟨y, hy⟩⟩
  · intro hg
    simp only [map_mul, mul_ne_zero_iff] at hg
    obtain ⟨⟨hc, hd⟩, hh⟩ := hg
    have hsep : (P.map x).Separable := by
      refine ⟨C (x d)⁻¹ * U.map x, C (x d)⁻¹ * V.map x, ?_⟩
      have := congrArg (Polynomial.map x) h4
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map] at this
      have e : C (x d)⁻¹ * C (x d) = (1 : Polynomial Ω) := by rw [← C_mul, inv_mul_cancel₀ hd, C_1]
      linear_combination C (x d)⁻¹ * this + e
    have hdeg : (P.map x).natDegree = P.natDegree := natDegree_map_of_leadingCoeff_ne_zero x hc
    have hne : P.map x ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg; omega
    have hcard : Fintype.card ((P.map x).rootSet Ω) = P.natDegree := by
      rw [← hdeg]
      exact card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
    rw [← h1, ← hcard, ← Nat.card_eq_fintype_card]
    have hroot : ∀ ρ : Ω, ρ ∈ (P.map x).rootSet Ω ↔ P.eval₂ x ρ = 0 := by
      intro ρ
      rw [mem_rootSet, coe_aeval_eq_eval, eval_map]
      exact and_iff_right hne
    refine Nat.card_congr (Equiv.ofBijective (fun y => ⟨y.1 θ, (hroot _).mpr ?_⟩) ⟨?_, ?_⟩)
    · rw [← hom_eval x y.1 y.2, h3, map_zero]
    · intro y z hyz
      have hyz' : y.1 θ = z.1 θ := congrArg Subtype.val hyz
      apply Subtype.ext
      ext a
      obtain ⟨q, hq⟩ := h9 a
      have e1 := congrArg y.1 hq
      have e2 := congrArg z.1 hq
      rw [hom_eval x y.1 y.2, Algebra.smul_def, map_mul, ← RingHom.comp_apply, y.2] at e1
      rw [hom_eval x z.1 z.2, Algebra.smul_def, map_mul, ← RingHom.comp_apply, z.2, ← hyz', ← e1] at e2
      exact (mul_left_cancel₀ hh e2).symm
    · rintro ⟨ρ, hρ⟩
      rw [hroot] at hρ
      have hker : ∀ q : R[X], aeval θ q = 0 → q.eval₂ x ρ = 0 := by
        intro q hq
        obtain ⟨m, s, r, e, hr⟩ := pseudo P h2 _ q (Nat.lt_succ_self _)
        have hr0 : r = 0 := by
          by_contra hr0
          have : aeval θ r = 0 := by
            have := congrArg (aeval θ) e
            rw [map_mul, map_add, map_mul, hq, h3] at this
            simpa using this.symm
          exact absurd (h6 r hr0 this) (by omega)
        have := congrArg (eval₂ x ρ) e
        rw [hr0, add_zero, eval₂_mul, eval₂_mul, hρ, zero_mul, eval₂_C, map_pow] at this
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hc)
      let B := (aeval (R := R) θ).range
      let f : R[X] →+* B := (aeval (R := R) θ).rangeRestrict.toRingHom
      have hf : Function.Surjective f := (aeval (R := R) θ).rangeRestrict_surjective
      let φ : B →+* Ω := RingHom.liftOfSurjective f hf ⟨eval₂RingHom x ρ, by
        intro q hq
        exact hker q (congrArg Subtype.val hq)⟩
      have hφ : ∀ q, φ (f q) = q.eval₂ x ρ := fun q =>
        RingHom.liftOfRightInverse_comp_apply f _ _ ⟨eval₂RingHom x ρ, _⟩ q
      have : Algebra.IsIntegral B A := Algebra.IsIntegral.tower_top R
      obtain ⟨y, hy⟩ := ext_hom (B := B) (A := A) Subtype.val_injective φ
      have hy' : ∀ q : R[X], y (aeval θ q) = q.eval₂ x ρ := fun q => by
        rw [← hφ, ← hy]; rfl
      refine ⟨⟨y, ?_⟩, ?_⟩
      · ext r
        have := hy' (C r)
        rwa [aeval_C, eval₂_C] at this
      · apply Subtype.ext
        have := hy' X
        rwa [aeval_X, eval₂_X] at this

theorem part1 (R A : Type) [CommRing R] [IsReduced R] [CommRing A] [Algebra R A] :
      (Function.Injective (algebraMap R A) ∧ Module.Finite R A) ↔
        (Algebra.FiniteType R A ∧
          Function.Surjective (PrimeSpectrum.comap (algebraMap R A)) ∧
          IsClosedMap (PrimeSpectrum.comap (mapRingHom (algebraMap R A)))) := by
  constructor
  · rintro ⟨hinj, hfin⟩
    have hi : (algebraMap R A).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
    refine ⟨inferInstance, hi.comap_surjective hinj, ?_⟩
    apply PrimeSpectrum.isClosedMap_comap_of_isIntegral
    letI := Polynomial.algebra R A
    exact algebraMap_isIntegral_iff.mpr (inferInstanceAs (Algebra.IsIntegral R[X] A[X]))
  · rintro ⟨hft, hs, hc⟩
    have hi := PrimeSpectrum.isIntegral_of_isClosedMap_comap_mapRingHom _ hc
    have : Algebra.IsIntegral R A := algebraMap_isIntegral_iff.mp hi
    refine ⟨?_, Algebra.IsIntegral.finite⟩
    rw [injective_iff_map_eq_zero]
    intro r hr
    apply IsNilpotent.eq_zero
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    obtain ⟨q, hq⟩ := hs ⟨p, hp⟩
    have : p = q.asIdeal.comap (algebraMap R A) := (congrArg PrimeSpectrum.asIdeal hq).symm
    rw [this, Ideal.mem_comap, hr]
    exact zero_mem _

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_97704.main := by
  refine ⟨?_, ?_⟩
  · intro R A _ _ _ _
    exact OMA_Helpers.part1 R A
  · intro R A _ _ _ _ _ _ hinj hfin
    exact OMA_Helpers.part2 R A hinj
