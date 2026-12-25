import OMAStatements.S_mo_474204
import Mathlib

namespace Aux474204

open OMA.S_mo_474204
open scoped TensorProduct

section measures

lemma full_of_fg (R S : Type) [CommRing R] [h : Algebra.FiniteType ℤ R] [TopologicalSpace S] :
    solidMeasures R S = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨⊤, h.out, fun _ => Algebra.mem_top⟩

lemma full_of_finite (R S : Type) [CommRing R] [TopologicalSpace S] [Finite S]
    [DiscreteTopology S] : solidMeasures R S = Set.univ := by
  classical
  haveI := Fintype.ofFinite S
  refine Set.eq_univ_of_forall fun μ => ?_
  let e : S → LocallyConstant S ℤ := fun s => ⟨fun t => if t = s then 1 else 0,
    IsLocallyConstant.of_discrete _⟩
  refine ⟨Algebra.adjoin ℤ (Set.range fun s => μ (e s)),
    Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, fun f => ?_⟩
  have h : f = ∑ s, f s • e s := by
    ext t
    have : (∑ s, f s • e s) t = ∑ s, (f s • e s) t := by
      change LocallyConstant.coeFnAddMonoidHom (∑ s, f s • e s) t = _
      rw [map_sum, Finset.sum_apply]
      rfl
    have h2 : ∀ s, (f s • e s) t = f s * (if t = s then 1 else 0) := fun s => rfl
    rw [this, Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_eq_single t]
    · rw [if_pos rfl, mul_one]
    · intro s _ hs
      rw [if_neg (Ne.symm hs), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h, map_sum]
  refine Subalgebra.sum_mem _ fun s _ => ?_
  rw [map_zsmul]
  exact Subalgebra.zsmul_mem _ (Algebra.subset_adjoin (Set.mem_range_self s)) _

lemma jacobson_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    have h1 := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 h1 with h2 | h2
    · have : x * x = 0 := by linarith
      exact mul_self_eq_zero.1 this
    · nlinarith [mul_self_nonneg x]
  · haveI := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma no_inverses {K : Type} [Field K] [CharZero K] (A : Subalgebra ℤ K) (hA : A.FG)
    (h : ∀ n : ℕ, ((n : K) + 1)⁻¹ ∈ A) : False := by
  haveI := jacobson_int
  haveI : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).1 hA
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℤ (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) (Ideal.Quotient.mkₐ_surjective ℤ m)
  haveI : Module.Finite ℤ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ m)
  have hinj : Function.Injective (algebraMap ℤ (A ⧸ m)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have ha' : ((a : ℤ) : A ⧸ m) = 0 := by rwa [eq_intCast] at ha
    obtain ⟨n, hn⟩ : ∃ n : ℕ, a = ((n + 1 : ℕ) : ℤ) ∨ a = -((n + 1 : ℕ) : ℤ) :=
      ⟨a.natAbs - 1, by have := Int.natAbs_pos.2 hne; omega⟩
    have h1 : ((n + 1 : ℕ) : A ⧸ m) = 0 := by
      rcases hn with hn | hn
      · rw [hn, Int.cast_natCast] at ha'; exact ha'
      · rw [hn, Int.cast_neg, neg_eq_zero, Int.cast_natCast] at ha'; exact ha'
    have h2 : ((n + 1 : ℕ) : A) * ⟨_, h n⟩ = 1 := by
      apply Subtype.ext
      have : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp [this]
    have h3 := congrArg (Ideal.Quotient.mk m) h2
    rw [map_mul, map_natCast, h1, zero_mul, map_one] at h3
    exact zero_ne_one h3
  exact Int.not_isField (isField_of_isIntegral_of_isField hinj (Field.toIsField _))

lemma not_full {K S : Type} [Field K] [CharZero K] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] [Infinite S] : solidMeasures K S ≠ Set.univ := by
  classical
  obtain ⟨U, hU, hUo, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint S
  choose x hx using fun n => (hU n).nonempty
  choose V hV hxV hVU using fun n => compact_exists_isClopen_in_isOpen (hUo n) (hx n)
  have hxne : ∀ i j, i ≠ j → x i ∉ V j := fun i j hij h =>
    Set.disjoint_left.1 (hd hij) (hx i) (hVU j h)
  let e : ℕ → LocallyConstant S ℚ := fun n => (LocallyConstant.charFn ℚ (hV n))
  have he : ∀ i j, e j (x i) = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [e, LocallyConstant.coe_charFn, hxV]
    · simp [e, LocallyConstant.coe_charFn, h, hxne i j h]
  let L : (ℕ →₀ ℚ) →ₗ[ℚ] LocallyConstant S ℚ := Finsupp.linearCombination ℚ e
  have hL : ∀ c i, L c (x i) = c i := by
    intro c i
    have h1 : L c (x i) = c.sum fun j r => r * e j (x i) := by
      change (LocallyConstant.evalₗ ℚ (x i)) (Finsupp.linearCombination ℚ e c) = _
      rw [Finsupp.linearCombination_apply, map_finsuppSum]
      rfl
    rw [h1]
    simp only [he]
    simp [Finsupp.sum_ite_eq]
    try exact fun h => h.symm
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    ext i
    rw [← hL c i, hc]
    rfl
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective hker
  letI : Module ℚ K := inferInstance
  let ψ : LocallyConstant S ℚ →ₗ[ℚ] K :=
    (Finsupp.linearCombination ℚ fun n : ℕ => ((n : K) + 1)⁻¹) ∘ₗ g
  have hψ : ∀ n, ψ (e n) = ((n : K) + 1)⁻¹ := by
    intro n
    have h1 : e n = L (Finsupp.single n 1) := by simp [L]
    have h2 : g (L (Finsupp.single n 1)) = Finsupp.single n 1 := LinearMap.congr_fun hg _
    change Finsupp.linearCombination ℚ _ (g (e n)) = _
    rw [h1, h2]
    simp
  let ι : LocallyConstant S ℤ →+ LocallyConstant S ℚ :=
    { toFun := fun f => f.map (fun z : ℤ => (z : ℚ))
      map_zero' := by ext; simp
      map_add' := fun f g => by ext; simp }
  have hι : ∀ n, ι (LocallyConstant.charFn ℤ (hV n)) = e n := by
    intro n
    ext t
    by_cases h : t ∈ V n
    · simp [ι, e, LocallyConstant.coe_charFn, h]
    · simp [ι, e, LocallyConstant.coe_charFn, h]
  intro hfull
  obtain ⟨A, hA, hμ⟩ : ψ.toAddMonoidHom.comp ι ∈ solidMeasures K S := by rw [hfull]; trivial
  refine no_inverses A hA fun n => ?_
  have := hμ (LocallyConstant.charFn ℤ (hV n))
  rw [AddMonoidHom.comp_apply, hι] at this
  rw [← hψ n]
  exact this

end measures

lemma descend (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] :
    ∃ (R₀ : Subalgebra ℤ R) (A₀ : Type) (_ : CommRing A₀) (_ : Algebra R₀ A₀),
        R₀.FG ∧ Algebra.FinitePresentation R₀ A₀ ∧ Nonempty (A ≃ₐ[R] R ⊗[R₀] A₀) := by
  let P := Algebra.Presentation.ofFinitePresentation R A
  let R₀ := Algebra.adjoin ℤ P.coeffs
  have : P.HasCoeffs R₀ := ⟨by simp [R₀]⟩
  exact ⟨R₀, (P.ModelOfHasCoeffs R₀ :), inferInstance, inferInstance,
    ⟨P.finite_coeffs.toFinset, by simp [R₀]⟩, inferInstance,
    ⟨(P.tensorModelOfHasCoeffsEquiv R₀).symm⟩⟩

section duality

variable {R : Type} [CommRing R]

lemma poly_monomial (n : ℕ) (c : R) :
    polyToLaurent R (Polynomial.monomial n c) = HahnSeries.single (-(n : ℤ)) c := by
  have h : algebraMap R (LaurentSeries R) c = HahnSeries.single 0 c := by
    exact HahnSeries.ofPowerSeries_C c
  rw [polyToLaurent, Polynomial.aeval_monomial, HahnSeries.single_pow, one_pow, h,
    HahnSeries.single_mul_single]
  simp

lemma res_eq (P : Polynomial R) (f : LaurentSeries R) :
    residue (polyToLaurent R P * f) = ∑ n ∈ P.support, P.coeff n * f.coeff (n + 1) := by
  conv_lhs => rw [P.as_sum_support, map_sum, Finset.sum_mul]
  rw [residue, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [poly_monomial, HahnSeries.coeff_single_mul]
  congr 2
  ring

lemma res_eq' (P : Polynomial R) (f : LaurentSeries R) (N : ℕ) (hN : ∀ n ≥ N, P.coeff n = 0) :
    residue (polyToLaurent R P * f) = ∑ n ∈ Finset.range N, P.coeff n * f.coeff (n + 1) := by
  rw [res_eq]
  refine Finset.sum_subset (fun n hn => ?_) fun n _ hn => ?_
  · rw [Finset.mem_range]
    by_contra h
    exact Polynomial.mem_support_iff.1 hn (hN n (not_lt.1 h))
  · rw [Polynomial.notMem_support_iff.1 hn, zero_mul]

lemma poly_coeff_pos (P : Polynomial R) (n : ℤ) (hn : 0 < n) :
    (polyToLaurent R P).coeff n = 0 := by
  rw [P.as_sum_support, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [poly_monomial]
  exact HahnSeries.coeff_single_of_ne (by omega)

/-- The residue functional. -/
noncomputable def resL (P : Polynomial R) : LaurentSeries R →ₗ[R] R where
  toFun f := residue (polyToLaurent R P * f)
  map_add' f g := by simp [residue, mul_add]
  map_smul' c f := by simp [res_eq, Finset.mul_sum, mul_left_comm]

lemma resL_cont (P : Polynomial R) : IsContinuousFunctional (resL P) := by
  refine ⟨fun Q => ?_, P.natDegree + 2, fun f hf => ?_⟩
  · change residue (polyToLaurent R P * polyToLaurent R Q) = 0
    rw [← map_mul]
    exact poly_coeff_pos _ 1 one_pos
  · change residue (polyToLaurent R P * f) = 0
    rw [res_eq]
    refine Finset.sum_eq_zero fun n hn => ?_
    have := Polynomial.le_natDegree_of_mem_supp n hn
    rw [hf _ (by omega), mul_zero]

lemma vanish (φ : LaurentSeries R →ₗ[R] R) (h1 : ∀ n c, φ (HahnSeries.single n c) = 0) (N : ℤ)
    (h2 : ∀ f, (∀ n < N, f.coeff n = 0) → φ f = 0) (f : LaurentSeries R) : φ f = 0 := by
  have h3 : φ (f - ∑ n ∈ Finset.Ico f.order N, HahnSeries.single n (f.coeff n)) = 0 := by
    refine h2 _ fun n hn => ?_
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    by_cases ho : n < f.order
    · rw [HahnSeries.coeff_eq_zero_of_lt_order ho, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have := (Finset.mem_Ico.1 hk).1
      exact HahnSeries.coeff_single_of_ne (by omega)
    · rw [Finset.sum_eq_single n, HahnSeries.coeff_single_same, sub_self]
      · intro k _ hk
        exact HahnSeries.coeff_single_of_ne (Ne.symm hk)
      · intro h
        exact absurd (Finset.mem_Ico.2 ⟨not_lt.1 ho, hn⟩) h
  rw [map_sub, map_sum, Finset.sum_eq_zero fun n _ => h1 n _, sub_zero] at h3
  exact h3

lemma res_single (P : Polynomial R) (n : ℕ) (c : R) :
    residue (polyToLaurent R P * HahnSeries.single ((n : ℤ) + 1) c) = P.coeff n * c := by
  rw [res_eq, Finset.sum_eq_single n]
  · rw [HahnSeries.coeff_single_same]
  · intro k _ hk
    rw [HahnSeries.coeff_single_of_ne (by omega), mul_zero]
  · intro h
    rw [Polynomial.notMem_support_iff.1 h, zero_mul]

lemma dual (φ : LaurentSeries R →ₗ[R] R) (hφ : IsContinuousFunctional φ) :
    ∃! P : Polynomial R, ∀ f, φ f = residue (polyToLaurent R P * f) := by
  obtain ⟨h0, N, hN⟩ := hφ
  have hs : ∀ (n : ℤ) (c : R), φ (HahnSeries.single n c) = c * φ (HahnSeries.single n 1) := by
    intro n c
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext k
    simp [HahnSeries.coeff_single]
  let P : Polynomial R := ∑ n ∈ Finset.range N.toNat,
    Polynomial.monomial n (φ (HahnSeries.single ((n : ℤ) + 1) 1))
  have hP : ∀ n, P.coeff n = φ (HahnSeries.single ((n : ℤ) + 1) 1) := by
    intro n
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · refine (hN _ fun k hk => HahnSeries.coeff_single_of_ne ?_).symm
      rw [Finset.mem_range] at h
      omega
  refine ⟨P, fun f => ?_, fun Q hQ => ?_⟩
  · have key : (φ - resL P) f = 0 := by
      obtain ⟨-, N', hN'⟩ := resL_cont P
      refine vanish _ (fun n c => ?_) (max N N') (fun g hg => ?_) f
      · rw [LinearMap.sub_apply, sub_eq_zero]
        change _ = residue (polyToLaurent R P * _)
        rcases lt_or_ge 0 n with h | h
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
          rw [res_single, hP, hs, mul_comm]
        · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
          rw [← poly_monomial, h0]
          exact ((resL_cont P).1 _).symm
      · rw [LinearMap.sub_apply, hN g fun n hn => hg n (lt_max_of_lt_left hn),
          hN' g fun n hn => hg n (lt_max_of_lt_right hn), sub_zero]
    rw [LinearMap.sub_apply, sub_eq_zero] at key
    exact key
  · ext n
    rw [hP, hQ, res_single, mul_one]

end duality

end Aux474204

open OMA.S_mo_474204 Aux474204 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_474204.main := by
  refine ⟨fun R S _ _ _ => full_of_fg R S, fun K S _ _ _ _ _ _ => ⟨fun h => ?_, fun h => ?_⟩,
    fun R A _ _ _ h => descend R A, fun R A _ _ _ h => ?_, fun R _ => ⟨fun P => ?_, dual⟩⟩
  · by_contra hf
    haveI := not_finite_iff_infinite.1 hf
    exact not_full h
  · exact full_of_finite K S
  · obtain ⟨R₀, A₀, i1, i2, h1, h2, h3⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R A
    exact ⟨R₀, A₀, i1, i2, h1, h2, h3⟩
  · exact ⟨resL P, resL_cont P, fun _ => rfl⟩
