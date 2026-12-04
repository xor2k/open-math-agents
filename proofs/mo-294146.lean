import OMAStatements.S_mo_294146

open Algebra Set Filter Topology TensorProduct Algebra.TensorProduct
open scoped TensorProduct Polynomial Manifold ContDiff
noncomputable section

namespace OMA.Mo294146

/-- A transcendental element gives a regular tensor difference by flat base change
from the polynomial ring. -/
private lemma tensor_difference_regular {F K : Type} [Field F] [Field K] [Algebra F K]
    {x : K} (hx : Transcendental F x) (t : K ⊗[F] K)
    (ht : (x ⊗ₜ[F] (1 : K) - 1 ⊗ₜ[F] x) * t = 0) : t = 0 := by
  let ev : F[X] →ₐ[F] K := Polynomial.aeval x
  let : Algebra F[X] K := ev.toRingHom.toAlgebra
  let : IsScalarTower F F[X] K := IsScalarTower.of_algebraMap_eq' ev.comp_algebraMap.symm
  have he : Function.Injective ev := (transcendental_iff_injective.mp hx)
  let : Module.IsTorsionFree F[X] K := Module.IsTorsionFree.of_smul_eq_zero
    (fun p y hp => (mul_eq_zero.mp hp).imp (fun h => he (h.trans (map_zero ev).symm)) id)
  let : Module.Flat F[X] K := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  let d : F[X] ⊗[F] K := Polynomial.X ⊗ₜ[F] (1 : K) - 1 ⊗ₜ[F] x
  let e : (F[X] ⊗[F] K) ≃ₐ[F] K[X] := (Algebra.TensorProduct.comm F F[X] K).trans (polyEquivTensor F K).symm
  have hd : e d = Polynomial.X - Polynomial.C x := by
    change (Algebra.TensorProduct.comm F F[X] K).trans (polyEquivTensor F K).symm
      (Polynomial.X ⊗ₜ[F] (1 : K) - 1 ⊗ₜ[F] x) = _
    rw [map_sub]
    change (polyEquivTensor F K).symm ((1 : K) ⊗ₜ[F] Polynomial.X) -
      (polyEquivTensor F K).symm (x ⊗ₜ[F] 1) = _
    simp [Polynomial.smul_eq_C_mul]
  have hd' : e d ≠ 0 := by
    rw [hd]
    intro h
    have := congrArg (fun p : K[X] => p.coeff 1) h
    simp at this
  let L : (F[X] ⊗[F] K) →ₗ[F[X]] (F[X] ⊗[F] K) := LinearMap.mulLeft F[X] d
  have hL : Function.Injective L := by
    intro a b hab
    apply e.injective
    apply mul_left_cancel₀ hd'
    change d * a = d * b at hab
    simpa only [map_mul] using congrArg e hab
  let c := Algebra.TensorProduct.cancelBaseChange F F[X] F[X] K K
  have hc : c ((1 : K) ⊗ₜ[F[X]] d) = x ⊗ₜ[F] (1 : K) - 1 ⊗ₜ[F] x := by
    dsimp only [c, d]
    simp only [tmul_sub, map_sub, cancelBaseChange_tmul]
    have hX : (Polynomial.X : F[X]) • (1 : K) = x := by
      change ev Polynomial.X * 1 = x
      simp [ev]
    rw [hX, one_smul]
  have hlt (u : K ⊗[F[X]] (F[X] ⊗[F] K)) :
      c (L.lTensor K u) = (x ⊗ₜ[F] (1 : K) - 1 ⊗ₜ[F] x) * c u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, ← hc, ← map_mul]
      simp [L]
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
  have hz : L.lTensor K (c.symm t) = 0 := by
    apply c.injective
    rw [hlt, AlgEquiv.apply_symm_apply, ht, map_zero]
  apply c.symm.injective
  apply Module.Flat.lTensor_preserves_injective_linearMap L hL
  simpa only [map_zero] using hz

private lemma exists_transcendental_image
    {A K ι : Type} [CommRing A] [Field K] [Algebra ℝ A] [Algebra ℝ K]
    (q : A →ₐ[ℝ] K) [Infinite ι] (v : ι → A)
    (hv : AlgebraicIndependent ℝ (q ∘ v)) (s : Finset K) :
    ∃ a : A, Transcendental (IntermediateField.adjoin ℝ (s : Set K)) (q a) := by
  classical
  let F := IntermediateField.adjoin ℝ (s : Set K)
  by_contra! h
  let L := IntermediateField.adjoin F (range (q ∘ v))
  let : Algebra.IsAlgebraic F L := IntermediateField.isAlgebraic_adjoin
    (by rintro _ ⟨i, rfl⟩; exact (show IsAlgebraic F (q (v i)) from not_not.mp (h (v i))).isIntegral)
  let : Algebra.EssFiniteType ℝ F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite s.finite_toSet)
  let : FinTrdeg ℝ L := FinTrdeg.trans ℝ F L
  let w : ι → L := fun i => ⟨q (v i), IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have hw : AlgebraicIndependent ℝ w :=
    hv.of_comp (L.val.restrictScalars ℝ)
  have : Finite ι := finite_of_algebraicIndependent hw
  exact _root_.not_finite ι

section

variable {A K : Type} [CommRing A] [Field K] [Algebra ℝ A] [Algebra ℝ K]

private def tensorMap (q : A →ₐ[ℝ] K) (F : IntermediateField ℝ K) :
    A ⊗[ℝ] A →ₐ[ℝ] K ⊗[F] K :=
  (Algebra.TensorProduct.mapOfCompatibleSMul F ℝ ℝ K K).comp (Algebra.TensorProduct.map q q)

private lemma tensorMap_tmul (q : A →ₐ[ℝ] K) (F : IntermediateField ℝ K) (a b : A) :
    tensorMap q F (a ⊗ₜ[ℝ] b) = q a ⊗ₜ[F] q b := rfl

private lemma tensorMap_diag (q : A →ₐ[ℝ] K) (F : IntermediateField ℝ K) (t : A ⊗[ℝ] A) :
    lmul' F (tensorMap q F t) = q (lmul' ℝ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorMap_tmul]
  | add a b ha hb => simp [ha, hb]

private lemma exists_tensor_support (q : A →ₐ[ℝ] K) (t : A ⊗[ℝ] A) :
    ∃ s : Finset K, ∀ F : IntermediateField ℝ K, (s : Set K) ⊆ F →
      tensorMap q F t = q (lmul' ℝ t) ⊗ₜ[F] (1 : K) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ => by simp⟩
  | tmul a b =>
    refine ⟨{q b}, fun F hF => ?_⟩
    let b' : F := ⟨q b, hF (by simp)⟩
    have h : b' • (1 : K) = q b := by simp [Algebra.smul_def, b']
    rw [tensorMap_tmul, ← h, tmul_smul, smul_tmul', lmul'_apply_tmul, map_mul]
    simp [Algebra.smul_def, b', mul_comm]
  | add a b ha hb =>
    obtain ⟨sa, ha⟩ := ha
    obtain ⟨sb, hb⟩ := hb
    refine ⟨sa ∪ sb, fun F hF => ?_⟩
    simp only [map_add, add_tmul]
    rw [ha F (fun _ hx => hF (Finset.mem_union_left _ hx)),
      hb F (fun _ hx => hF (Finset.mem_union_right _ hx))]

end

set_option maxHeartbeats 1000000 in
/-- A finitely generated localized diagonal ideal forces every algebraically independent
family in a field image that inverts the localization denominators to be finite. -/
private lemma not_loday_smooth
    {A K ι : Type} [CommRing A] [Field K] [Algebra ℝ A] [Algebra ℝ K]
    (m : Ideal A) [m.IsMaximal] (q : A →ₐ[ℝ] K) (hq : ∀ a ∉ m, q a ≠ 0)
    [Infinite ι] (v : ι → A) (hv : AlgebraicIndependent ℝ (q ∘ v)) :
    ¬ OMA.S_mo_294146.IsLodaySmooth ℝ A := by
  classical
  intro hsmooth
  let μ := (lmul' ℝ (S := A)).toRingHom
  let P := Ideal.comap μ m
  let R := Localization P.primeCompl
  have hμ : P.primeCompl ≤ Submonoid.comap μ m.primeCompl := fun a ha => ha
  let μloc : R →+* Localization m.primeCompl := IsLocalization.map (Localization m.primeCompl) μ hμ
  obtain ⟨rs, -, hrs⟩ := hsmooth m
  change Ideal.ofList rs = RingHom.ker μloc at hrs
  choose num den hfrac using fun r : R => IsLocalization.exists_mk'_eq P.primeCompl r
  choose support hsupport using fun r : R => exists_tensor_support q (num r)
  let s : Finset K := rs.toFinset.biUnion support
  let F := IntermediateField.adjoin ℝ (s : Set K)
  obtain ⟨a, ha⟩ := exists_transcendental_image q v hv s
  let φ := tensorMap q F
  let ν := (lmul' F (S := K)).toRingHom
  let Q := RingHom.ker ν
  have : Q.IsPrime := RingHom.ker_isPrime ν
  let T := Localization Q.primeCompl
  have hν (b : A ⊗[ℝ] A) : ν (φ b) = q (μ b) := tensorMap_diag q F b
  have hφ : P.primeCompl ≤ Submonoid.comap φ.toRingHom Q.primeCompl := by
    intro b hb
    change ν (φ b) ≠ 0
    rw [hν]
    exact hq _ hb
  let φloc : R →+* T := IsLocalization.map T φ.toRingHom hφ
  have hle : Ideal.ofList rs ≤ RingHom.ker φloc := by
    apply Ideal.span_le.mpr
    intro r hr
    change r ∈ rs at hr
    have hrμ : μloc r = 0 := by
      change r ∈ RingHom.ker μloc
      rw [← hrs]
      exact Ideal.subset_span hr
    rw [← hfrac r, IsLocalization.map_mk'] at hrμ
    obtain ⟨c, hc⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp hrμ
    have hn : q (μ (num r)) = 0 := by
      have hh := congrArg q hc
      rw [map_mul, map_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (hq _ c.property)
    have hsupport' : (support r : Set K) ⊆ F := by
      intro b hb
      change b ∈ support r at hb
      have hb' : b ∈ s := Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, hb⟩
      exact IntermediateField.subset_adjoin ℝ (s : Set K) hb'
    have hnφ : φ (num r) = 0 := by
      change tensorMap q F (num r) = 0
      change q (lmul' ℝ (num r)) = 0 at hn
      rw [hsupport r F hsupport', hn, zero_tmul]
    change φloc r = 0
    rw [← hfrac r, IsLocalization.map_mk']
    exact (IsLocalization.mk'_eq_zero_iff _ _).mpr
      ⟨1, by
        change (1 : K ⊗[F] K) * φ (num r) = 0
        rw [hnφ, mul_zero]⟩
  let δ : A ⊗[ℝ] A := a ⊗ₜ[ℝ] (1 : A) - 1 ⊗ₜ[ℝ] a
  have hδμ : algebraMap (A ⊗[ℝ] A) R δ ∈ RingHom.ker μloc := by
    change μloc (algebraMap (A ⊗[ℝ] A) R δ) = 0
    change (μloc.comp (algebraMap (A ⊗[ℝ] A) R)) δ = 0
    rw [IsLocalization.map_comp]
    simp [δ, μ]
  have hδ : algebraMap (K ⊗[F] K) T (φ δ) = 0 := by
    have hh := hle (hrs.symm ▸ hδμ)
    change (φloc.comp (algebraMap (A ⊗[ℝ] A) R)) δ = 0 at hh
    rwa [IsLocalization.map_comp] at hh
  obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl T _).mp hδ
  have hzero : (b : K ⊗[F] K) = 0 := by
    apply tensor_difference_regular ha
    rw [mul_comm] at hb
    simpa [φ, δ, tensorMap_tmul] using hb
  exact b.property (show ν (b : K ⊗[F] K) = 0 by rw [hzero, map_zero])

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev Interval := Icc (0 : ℝ) 1
private abbrev A := C^∞⟮𝓡∂ 1, Interval; ℝ⟯

private def sample (n : ℕ) : Interval :=
  ⟨((n : ℝ) + 1)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private def origin : Interval := ⟨0, le_rfl, zero_le_one⟩

private lemma tendsto_sample : Tendsto (fun n => (sample n : ℝ)) (hyperfilter ℕ) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => ?_⟩
  · apply Tendsto.mono_left _ Nat.hyperfilter_le_atTop
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  · change ((n : ℝ) + 1)⁻¹ ≠ 0
    positivity

local instance : Algebra ℝ Hyperreal := Hyperreal.coeRingHom.toRingHom.toAlgebra

private def sampleHom : A →ₐ[ℝ] Hyperreal where
  toFun f := Hyperreal.ofSeq (fun n => f (sample n))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private lemma sampleHom_ne_zero (f : A) (hf : f origin ≠ 0) : sampleHom f ≠ 0 := by
  intro h
  have he : ∀ᶠ n in hyperfilter ℕ, f (sample n) = 0 := Germ.coe_eq.mp h
  have ht : Tendsto sample (hyperfilter ℕ) (𝓝 origin) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_sample.mono_right nhdsWithin_le_nhds
  have hn := (f.2.continuous.continuousAt.tendsto.comp ht).eventually (isOpen_ne.mem_nhds hf)
  exact (he.and hn).exists.elim (fun _ hx => hx.2 hx.1)

private def expFun (a : ℝ) : A :=
  ⟨fun z => Real.exp (a * z), (contMDiff_iff_contDiff.mpr
    (show ContDiff ℝ ∞ (fun x : ℝ => Real.exp (a * x)) by fun_prop)).comp
      contMDiff_subtypeVal_Icc⟩

private def expChar (a : ℝ) : Multiplicative ℝ →* ℝ where
  toFun x := Real.exp (a * x.toAdd)
  map_one' := by simp
  map_mul' x y := by change Real.exp (a * (x.toAdd + y.toAdd)) = _; rw [mul_add, Real.exp_add]

private lemma expChar_injective : Function.Injective expChar := by
  intro a b h
  simpa [expChar] using Real.exp_injective (DFunLike.congr_fun h (Multiplicative.ofAdd 1))

private def slope {ι : Type} (b : ι → ℝ) (d : ι →₀ ℕ) : ℝ :=
  Finsupp.linearCombination ℚ b (d.mapRange (fun n : ℕ => (n : ℚ)) (by simp))

private lemma slope_injective {ι : Type} {b : ι → ℝ} (hb : LinearIndependent ℚ b) :
    Function.Injective (slope b) :=
  hb.finsuppLinearCombination_injective.comp
    (Finsupp.mapRange_injective _ _ Nat.cast_injective)

private lemma exp_monomial {ι : Type} (b : ι → ℝ) (d : ι →₀ ℕ) (x : ℝ) :
    (∏ i ∈ d.support, Real.exp (b i * x) ^ d i) = Real.exp (slope b d * x) := by
  rw [slope, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (fun i => zero_smul ℚ (b i))]
  simp only [Finsupp.sum, Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Real.exp_nat_mul, ← Rat.cast_smul_eq_qsmul ℝ]
  simp only [smul_eq_mul, Rat.cast_natCast, mul_assoc]

/-- Rationally independent slopes give distinct exponential characters for distinct monomials. -/
private lemma exponential_independent {ι : Type} (b : ι → ℝ) (hb : LinearIndependent ℚ b) :
    AlgebraicIndependent ℝ (fun i => sampleHom (expFun (b i))) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  let g : ℝ → ℝ := fun x => ∑ d ∈ p.support, p.coeff d * Real.exp (slope b d * x)
  have heval (x : ℝ) :
      MvPolynomial.eval₂ (RingHom.id ℝ) (fun i => Real.exp (b i * x)) p = g x := by
    simp only [MvPolynomial.eval₂_eq, RingHom.id_apply, g, exp_monomial]
  have hseq : Hyperreal.ofSeq (fun n => g (sample n)) = 0 := by
    have hcomp (n : ℕ) :
        (ContMDiffMap.evalRingHom (sample n)) (MvPolynomial.aeval (fun i => expFun (b i)) p)
          = g (sample n) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
      exact heval _
    rw [← MvPolynomial.comp_aeval _ sampleHom] at hp
    change Hyperreal.ofSeq (fun n => (MvPolynomial.aeval (fun i => expFun (b i)) p)
      (sample n)) = 0 at hp
    rw [show (fun n => g (sample n)) =
      (fun n => (MvPolynomial.aeval (fun i => expFun (b i)) p) (sample n)) from
        funext fun n => (hcomp n).symm]
    exact hp
  have hz : ∃ᶠ x in 𝓝[≠] (0 : ℝ), g x = (0 : ℝ → ℝ) x := by
    change ¬ (∀ᶠ x in 𝓝[≠] (0 : ℝ), g x ≠ 0)
    intro h
    exact ((Germ.coe_eq.mp hseq).and (tendsto_sample.eventually h)).exists.elim
      (fun _ hx => hx.2 hx.1)
  have hg : AnalyticOnNhd ℝ g univ := by
    intro x hx
    dsimp [g]
    fun_prop
  have hzero := hg.eq_of_frequently_eq (analyticOnNhd_const (v := (0 : ℝ))) hz
  have hi := (linearIndependent_monoidHom (Multiplicative ℝ) ℝ).comp
    (expChar ∘ slope b) (expChar_injective.comp (slope_injective hb))
  have hcoeff := (linearIndependent_iff.mp hi) (AddMonoidAlgebra.coeff p) (by
    ext x
    have h := congrFun hzero x.toAdd
    simpa [Finsupp.linearCombination_apply, MvPolynomial.sum_def, g, expChar, smul_eq_mul]
      using h)
  ext d
  exact congrArg (fun c : (ι →₀ ℕ) →₀ ℝ => c d) hcoeff

private lemma interval_not_loday_smooth : ¬ OMA.S_mo_294146.IsLodaySmooth ℝ A := by
  let eval : A →+* ℝ := ContMDiffMap.evalRingHom origin
  let m := RingHom.ker eval
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective eval
    (fun r => ⟨algebraMap ℝ A r, rfl⟩)
  let b := Module.Free.chooseBasis ℚ ℝ
  have hcard : Cardinal.mk (Module.Free.ChooseBasisIndex ℚ ℝ) = Cardinal.continuum := by
    simpa [Real.rank_rat_real] using b.mk_eq_rank
  have : Infinite (Module.Free.ChooseBasisIndex ℚ ℝ) :=
    Cardinal.aleph0_le_mk_iff.mp (hcard ▸ Cardinal.aleph0_lt_continuum.le)
  exact not_loday_smooth m sampleHom (fun f hf => sampleHom_ne_zero f hf)
    (fun i => expFun (b i)) (exponential_independent b b.linearIndependent)

end OMA.Mo294146

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294146.main) := by
  intro h
  exact OMA.Mo294146.interval_not_loday_smooth (h (M := Set.Icc (0 : ℝ) 1) (𝓡∂ 1))
