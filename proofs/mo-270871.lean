import OMAStatements.S_mo_270871
import Mathlib

open MvPolynomial OMA.S_mo_270871

/-- In characteristic zero a field element killed by all derivations is algebraic over the base. -/
lemma sm_exists_derivation {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
    [Algebra.EssFiniteType K E] (x : E) (hx : Transcendental K x) : ∃ D : Derivation K E E, D x = 1 := by
  letI a1 : Algebra (Polynomial K) E := (Polynomial.aeval x).toRingHom.toAlgebra
  have h1 : ∀ p : Polynomial K, algebraMap (Polynomial K) E p = Polynomial.aeval x p := fun _ => rfl
  haveI t1 : IsScalarTower K (Polynomial K) E := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [h1]; simp)
  have hinj : Function.Injective (algebraMap (Polynomial K) E) :=
    transcendental_iff_injective.mp hx
  haveI : FaithfulSMul (Polynomial K) E := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  let F := FractionRing (Polynomial K)
  letI a2 : Algebra F E := FractionRing.liftAlgebra (Polynomial K) E
  haveI t2 : IsScalarTower (Polynomial K) F E := inferInstance
  haveI : CharZero F := charZero_of_injective_algebraMap (R := K)
    ((algebraMap K F).injective)
  haveI t3 : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq (fun r => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) E, IsScalarTower.algebraMap_apply K (Polynomial K) F,
      ← IsScalarTower.algebraMap_apply (Polynomial K) F E])
  haveI e1 : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp K F E
  haveI s1 : Algebra.FormallySmooth F E := Algebra.FormallySmooth.of_perfectField
  haveI s2 : Algebra.FormallySmooth (Polynomial K) F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors (Polynomial K))
  haveI s3 : Algebra.FormallySmooth (Polynomial K) E := Algebra.FormallySmooth.comp _ F _
  let ψ : Polynomial K →ₐ[K] (DualNumber E) := Polynomial.aeval (TrivSqZeroExt.inl x + DualNumber.eps)
  letI a3 : Algebra (Polynomial K) (DualNumber E) := ψ.toRingHom.toAlgebra
  have h3 : ∀ p : Polynomial K, algebraMap (Polynomial K) (DualNumber E) p = ψ p := fun _ => rfl
  have hfst : ∀ p : Polynomial K, TrivSqZeroExt.fst (ψ p) = Polynomial.aeval x p := by
    intro p
    have : ((TrivSqZeroExt.fstHom K E E).comp ψ) = Polynomial.aeval x := by
      apply Polynomial.algHom_ext
      simp [ψ]
    exact DFunLike.congr_fun this p
  let g : (DualNumber E) →ₐ[Polynomial K] E :=
    { (TrivSqZeroExt.fstHom K E E).toRingHom with
      commutes' := fun p => by
        rw [h3, h1]; exact hfst p }
  have hg : ∀ z, g z = TrivSqZeroExt.fst z := fun _ => rfl
  have hgs : Function.Surjective g := fun e => ⟨TrivSqZeroExt.inl e, by simp [hg]⟩
  have hnil : IsNilpotent (RingHom.ker (g : (DualNumber E) →+* E)) := by
    refine ⟨2, ?_⟩
    change _ = ⊥
    rw [pow_two (RingHom.ker (g : (DualNumber E) →+* E)), eq_bot_iff, Ideal.mul_le]
    intro r hr s hs
    have hr' : TrivSqZeroExt.fst r = 0 := hr
    have hs' : TrivSqZeroExt.fst s = 0 := hs
    rw [Ideal.mem_bot]
    ext <;> simp [hr', hs']
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (Polynomial K) E) g hgs hnil
  have hL : ∀ e, TrivSqZeroExt.fst (L e) = e := fun e => by
    have := Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (Polynomial K) E) g hgs hnil e
    simpa [hg] using this
  have hLK : ∀ k : K, L (algebraMap K E k) = algebraMap K (DualNumber E) k := by
    intro k
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) E, AlgHom.commutes, h3]
    exact ψ.commutes k
  have hLx : L x = TrivSqZeroExt.inl x + DualNumber.eps := by
    have : x = algebraMap (Polynomial K) E Polynomial.X := by rw [h1]; simp
    conv_lhs => rw [this]
    rw [AlgHom.commutes, h3]; simp [ψ]
  let D0 : E →ₗ[K] E :=
    { toFun := fun e => TrivSqZeroExt.snd (L e)
      map_add' := fun a b => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun k a => by
        rw [Algebra.smul_def, map_mul, hLK, ← Algebra.smul_def, TrivSqZeroExt.snd_smul]; rfl }
  refine ⟨Derivation.mk' D0 ?_, ?_⟩
  · intro a b
    change TrivSqZeroExt.snd (L (a * b)) = a • TrivSqZeroExt.snd (L b) + b • TrivSqZeroExt.snd (L a)
    rw [map_mul, TrivSqZeroExt.snd_mul, hL, hL]
    simp [mul_comm]
  · change TrivSqZeroExt.snd (L x) = 1
    rw [hLx]; simp

lemma sm_derivation_aeval {n : ℕ} {E : Type} [Field E] [Algebra ℂ E] (D : Derivation ℂ E E)
    (x : Fin n → E) (p : MvPolynomial (Fin n) ℂ) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, add_mul,
      Finset.sum_add_distrib, pderiv_X, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb.symm]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

/-- An element algebraic over an algebraically closed field inside a domain is a constant. -/
lemma sm_const_of_algebraic {E : Type} [CommRing E] [IsDomain E] [Algebra ℂ E] (x : E)
    (hx : IsAlgebraic ℂ x) : ∃ c : ℂ, algebraMap ℂ E c = x := by
  have hi := hx.isIntegral
  have h : (minpoly ℂ x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
  have h0 := minpoly.aeval ℂ x
  have hq : (minpoly ℂ x).leadingCoeff = 1 := minpoly.monic hi
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at h0
  exact ⟨-(minpoly ℂ x).coeff 0, by rw [map_neg]; exact h0.symm⟩

/-- Algebraic Sard theorem: a polynomial has finitely many critical values. -/
lemma sm_critical_finite {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    {t : ℂ | ∃ x : Fin n → ℂ, eval x f = t ∧ ∀ i, eval x (pderiv i f) = 0}.Finite := by
  let J : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range fun i => pderiv i f)
  have key : ∀ P ∈ J.minimalPrimes, ∃ c : ℂ, f - C c ∈ P := by
    intro P hP
    haveI : P.IsPrime := hP.1.1
    let A := MvPolynomial (Fin n) ℂ ⧸ P
    let E := FractionRing A
    let q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] E := (Algebra.ofId A E |>.restrictScalars ℂ).comp (Ideal.Quotient.mkₐ ℂ P)
    have hq : ∀ p, q p = 0 ↔ p ∈ P := by
      intro p
      change algebraMap A E (Ideal.Quotient.mk P p) = 0 ↔ _
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact map_eq_zero_iff _ (IsFractionRing.injective A E)
    have hq' : q = aeval (fun i => q (X i)) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    have halg : IsAlgebraic ℂ (q f) := by
      by_contra htr
      obtain ⟨D, hD⟩ := sm_exists_derivation (q f) htr
      rw [hq', sm_derivation_aeval] at hD
      rw [← hq'] at hD
      have : ∀ i, q (pderiv i f) = 0 := fun i =>
        (hq _).2 (hP.1.2 (Ideal.subset_span ⟨i, rfl⟩))
      simp [this] at hD
    obtain ⟨c, this⟩ := sm_const_of_algebraic (q f) halg
    refine ⟨c, (hq _).1 ?_⟩
    rw [map_sub, ← this, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
  choose! c hc using key
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).image c).subset ?_
  rintro t ⟨x, rfl, hx⟩
  have hker : (RingHom.ker (eval x : MvPolynomial (Fin n) ℂ →+* ℂ)).IsPrime := RingHom.ker_isPrime _
  have hle : J ≤ RingHom.ker (eval x : MvPolynomial (Fin n) ℂ →+* ℂ) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hx i
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨P, hP, ?_⟩
  have := hPx (hc P hP)
  rw [RingHom.mem_ker] at this
  rw [map_sub, eval_C, sub_eq_zero] at this
  exact this.symm

lemma sm_taylor {n : ℕ} (F : MvPolynomial (Fin n) ℂ) (a : Fin n → MvPolynomial (Fin n) ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    aeval (fun i => X i - a i * F) p - (p - F * ∑ i, a i * pderiv i p) ∈ Ideal.span {F} ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  induction p using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    convert dvd_add hp hq using 1
    simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p j hp =>
    obtain ⟨u, hu⟩ := hp
    have h1 : ∑ i, a i * pderiv i (p * X j) = (∑ i, a i * pderiv i p) * X j + a j * p := by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, pderiv_X]
      rw [add_comm]; congr 1
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_apply, hb.symm]
        · simp
    refine ⟨u * (X j - a j * F) + (∑ i, a i * pderiv i p) * a j, ?_⟩
    rw [h1, map_mul, aeval_X]
    have h2 : aeval (fun i => X i - a i * F) p = p - F * ∑ i, a i * pderiv i p + F ^ 2 * u := by
      rw [← hu]; ring
    rw [h2]; ring

lemma sm_smooth_of_regular {n : ℕ} (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ x : Fin n → ℂ, eval x F = 0 → ∃ i, eval x (pderiv i F) ≠ 0) :
    Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) := by
  have htop : Ideal.span {F} ⊔ Ideal.span (Set.range fun i => pderiv i F) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).1 hm
    have hmem : ∀ p ∈ m, eval x p = 0 := by
      intro p hp; rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hp
      simpa [MvPolynomial.aeval_eq_eval] using hp
    obtain ⟨i, hi⟩ := h x (hmem _ (hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self F))))
    exact hi (hmem _ (hle (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hu
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hv
  let I := Ideal.span {F}
  let q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I := Ideal.Quotient.mkₐ ℂ I
  have hk : RingHom.ker q.toRingHom = I := Ideal.mk_ker
  let s0 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ RingHom.ker q.toRingHom ^ 2 :=
    (Ideal.Quotient.mkₐ ℂ _).comp (aeval fun i => X i - a i * F)
  have hs0 : ∀ p ∈ I, s0 p = 0 := by
    intro p hp
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hp
    rw [map_mul]
    have : s0 F = 0 := by
      change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hk]
      have h1 := sm_taylor F a F
      have h2 : F - F * ∑ i, a i * pderiv i F ∈ I ^ 2 := by
        have : F - F * ∑ i, a i * pderiv i F = F ^ 2 * b := by linear_combination (-F) * huv
        rw [this, Ideal.span_singleton_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      simpa using add_mem h1 h2
    rw [this, zero_mul]
  let g : (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ RingHom.ker q.toRingHom ^ 2 :=
    Ideal.Quotient.liftₐ I s0 hs0
  haveI : Algebra.FormallySmooth ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := by
    refine Algebra.FormallySmooth.of_split q g ?_
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change q (aeval _ (X i)) = q (X i)
    rw [aeval_X, map_sub, map_mul]
    have : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self F)
    rw [this]; simp
  haveI : Algebra.FinitePresentation ℂ (MvPolynomial (Fin n) ℂ ⧸ I) :=
    Algebra.FinitePresentation.quotient ⟨{F}, by simp [I]⟩
  exact ⟨inferInstance, inferInstance⟩

lemma sm_flat {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (hf : ∀ c : ℂ, f ≠ C c) :
    (Polynomial.aeval f : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.Flat := by
  letI := (Polynomial.aeval f : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.toAlgebra
  have hinj : Function.Injective (Polynomial.aeval f : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
    refine transcendental_iff_injective.mp fun halg => ?_
    obtain ⟨c, hc⟩ := sm_const_of_algebraic f halg
    exact hf c hc.symm
  haveI : FaithfulSMul (Polynomial ℂ) (MvPolynomial (Fin n) ℂ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : Module.IsTorsionFree (Polynomial ℂ) (MvPolynomial (Fin n) ℂ) := inferInstance
  exact (inferInstance : Module.Flat (Polynomial ℂ) (MvPolynomial (Fin n) ℂ))

theorem OMA.solution : type_of% @OMA.S_mo_270871.main := by
  intro n f hf
  have hfin : {t : ℂ | ¬ Algebra.Smooth ℂ (Fibre f t)}.Finite := by
    refine (sm_critical_finite f).subset ?_
    intro t ht
    by_contra hcon
    apply ht
    apply sm_smooth_of_regular
    intro x hx
    by_contra hall
    push Not at hall
    apply hcon
    refine ⟨x, ?_, ?_⟩
    · simpa [sub_eq_zero] using hx
    · intro i; simpa using hall i
  refine ⟨sm_flat f hf, hfin, ?_⟩
  have hcl : IsOpen ({t : ℂ | ¬ Algebra.Smooth ℂ (Fibre f t)} \ {0})ᶜ :=
    (hfin.subset Set.diff_subset).isClosed.isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl 0 (by simp)
  refine ⟨ε, hε, fun t ht0 ht => ?_⟩
  have := hb (by simpa using ht : t ∈ Metric.ball (0 : ℂ) ε)
  by_contra hns
  exact this ⟨hns, ht0⟩
