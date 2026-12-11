import OMAStatements.S_mo_358386
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.RamificationInertia.Basic

open NumberField IsDedekindDomain OMA.S_mo_358386
open scoped NumberField.AdeleRing Classical NNReal

namespace HeckeProof

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_pos (x : 𝔸[K]ˣ) : 0 < ideleNorm K x := by
  have h := congrArg (ideleNorm K) (mul_inv_cancel x)
  rw [map_mul, map_one] at h
  have hn : ideleNorm K x ≠ 0 := (mul_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)).1
  apply lt_of_le_of_ne _ hn.symm
  change ‖adeleFst K x.val‖ * _ ≥ 0
  rw [InfiniteAdeleRing.norm_def]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
    (finprod_nonneg fun _ => norm_nonneg _)

private lemma norm_principal (a : Kˣ) : ideleNorm K (principalIdele K a) = 1 := by
  rw [show ideleNorm K (principalIdele K a) =
      (∏ w : InfinitePlace K, ‖((a : K) : w.Completion)‖ ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((a : K) : v.adicCompletion K)‖ from rfl]
  convert NumberField.prod_abs_eq_one a.ne_zero using 2
  · exact Finset.prod_congr rfl fun w _ => by rw [InfinitePlace.Completion.norm_coe]; rfl
  · rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finprod_congr fun v => by
      rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
      rfl

private noncomputable def normChar (K : Type*) [Field K] [NumberField K] :
    𝔸[K]ˣ →* ℂˣ where
  toFun x := Units.mk0 (Real.sqrt (ideleNorm K x) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos x)).ne')
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul, map_mul, ← Complex.ofReal_mul]
    rw [Real.sqrt_mul (norm_pos x).le])

private lemma normChar_principal (a : Kˣ) : normChar K (principalIdele K a) = 1 := by
  apply Units.ext
  change (Real.sqrt (ideleNorm K (principalIdele K a)) : ℂ) = 1
  simp [norm_principal]

private lemma local_fin_same (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    (localFinIdele K v u).val v = u.val := by
  change (if h : v = v then h ▸ u.val else 1) = _
  rw [dif_pos rfl]

private lemma local_fin_other (v w : HeightOneSpectrum (𝓞 K)) (h : w ≠ v)
    (u : (v.adicCompletion K)ˣ) : (localFinIdele K v u).val w = 1 := by
  change (if h : w = v then h ▸ u.val else 1) = _
  rw [dif_neg h]

private lemma norm_local (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    ideleNorm K (localIdele K v u) = ‖u.val‖ := by
  change ‖(1 : InfiniteAdeleRing K)‖ * (∏ᶠ w, ‖(localFinIdele K v u).val w‖) = _
  have h : ‖(1 : InfiniteAdeleRing K)‖ = 1 := by
    rw [InfiniteAdeleRing.norm_def]
    exact Finset.prod_eq_one fun w _ => by change ‖(1 : w.Completion)‖ ^ w.mult = 1; simp
  rw [h, one_mul, finprod_eq_single _ v, local_fin_same]
  intro w hw
  rw [local_fin_other v w hw, norm_one]

private lemma local_prime_val (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (pIdeal p)] :
    (localUnitsMap p v (ratLocalUnit p)).val = (p : v.adicCompletion K) :=
  map_natCast (localRingHom p v) p

private lemma finite_norm_cont : Continuous fun x : 𝔸ᶠ[K]ˣ =>
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖x.val v‖ := by
  have hval : Continuous (Units.val : 𝔸ᶠ[K]ˣ → 𝔸ᶠ[K]) := Units.continuous_val
  have heval (v : HeightOneSpectrum (𝓞 K)) : Continuous fun a : 𝔸ᶠ[K] => a v := by
    exact RestrictedProduct.continuous_eval v
  refine continuous_finprod (fun v => ((heval v).comp hval).norm) ?_
  intro x
  let S : Set (HeightOneSpectrum (𝓞 K)) := {v | Valued.v (x.val v) = 1}
  have hS : Filter.cofinite ≤ Filter.principal S :=
    Filter.le_principal_iff.mpr (FiniteAdeleRing.unitsEquiv_finite_valued_eq_one x)
  let U : Set 𝔸ᶠ[K] := {a | ∀ v ∈ S, a v ∈ v.adicCompletionIntegers K}
  let A (v : HeightOneSpectrum (𝓞 K)) : Set (v.adicCompletion K) := v.adicCompletionIntegers K
  have hU : IsOpen U := by
    have h := (RestrictedProduct.isOpenEmbedding_inclusion_principal
      (A := A) (fun v => Valued.isOpen_valuationSubring (v.adicCompletion K)) hS).isOpen_range
    rw [RestrictedProduct.range_inclusion] at h
    have hset : U = {a : 𝔸ᶠ[K] | ∀ᶠ v in Filter.principal S,
        a v ∈ v.adicCompletionIntegers K} := by
      ext a
      exact Filter.mem_principal.symm
    rw [hset]
    exact h
  let ev (v : HeightOneSpectrum (𝓞 K)) : 𝔸ᶠ[K] →+* v.adicCompletion K :=
    RestrictedProduct.evalRingHom _ v
  have invVal (a : 𝔸ᶠ[K]ˣ) (v : HeightOneSpectrum (𝓞 K)) :
      Valued.v (a⁻¹.val v) = (Valued.v (a.val v))⁻¹ := by
    change Valued.v ((Units.map (ev v).toMonoidHom a⁻¹).val) =
      (Valued.v ((Units.map (ev v).toMonoidHom a).val))⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀]
  refine ⟨{a | a.val ∈ U ∧ a⁻¹.val ∈ U}, ?_, ?_⟩
  · apply (hU.preimage Units.continuous_val |>.inter
      (hU.preimage Units.continuous_coe_inv)).mem_nhds
    constructor
    · exact fun v hv => le_of_eq hv
    · intro v hv
      change Valued.v (x⁻¹.val v) ≤ 1
      rw [invVal, show Valued.v (x.val v) = 1 from hv, inv_one]
  · refine (Filter.eventually_cofinite.mp
      (Filter.le_principal_iff.mp hS)).subset ?_
    intro v hv hvS
    obtain ⟨a, ha, han⟩ := hv
    have h₁ : Valued.v (a.val v) ≤ 1 := han.1 v hvS
    have h₂ : (Valued.v (a.val v))⁻¹ ≤ 1 := invVal a v ▸ han.2 v hvS
    have h₀ : Valued.v (a.val v) ≠ 0 := by
      exact (Valued.v.ne_zero_iff).mpr (Units.map (ev v).toMonoidHom a).ne_zero
    have h : Valued.v (a.val v) = 1 :=
      le_antisymm h₁ ((inv_le_one₀ (pos_iff_ne_zero.mpr h₀)).mp h₂)
    apply ha
    change ‖a.val v‖ = 1
    rw [FinitePlace.norm_def, h, map_one, NNReal.coe_one]

set_option maxHeartbeats 1600000 in
private lemma idele_norm_cont : Continuous (ideleNorm K) := by
  have hFst : Continuous fun x : 𝔸[K]ˣ => adeleFst K x.val :=
    continuous_fst.comp Units.continuous_val
  have hSnd : Continuous (Units.map (adeleSnd K).toMonoidHom : 𝔸[K]ˣ → 𝔸ᶠ[K]ˣ) :=
    Units.continuous_iff.mpr
      ⟨continuous_snd.comp Units.continuous_val, continuous_snd.comp Units.continuous_coe_inv⟩
  have hi : Continuous fun x : 𝔸[K]ˣ => ‖adeleFst K x.val‖ := by
    simp only [InfiniteAdeleRing.norm_def]
    exact continuous_finsetProd _ fun w _ =>
      ((continuous_apply w).comp hFst).norm.pow _
  have hf := (finite_norm_cont (K := K)).comp hSnd
  change Continuous (fun x : 𝔸[K]ˣ =>
    ‖adeleFst K x.val‖ * (∏ᶠ v, ‖adeleSnd K x.val v‖))
  exact hi.mul hf

private lemma normChar_cont : Continuous (normChar K) := by
  have h : Continuous fun x : 𝔸[K]ˣ => ((normChar K x).val : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp idele_norm_cont)
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simpa only [Function.comp_def, map_inv] using h.comp continuous_inv

variable [IsCMField K]

private lemma conj_int_symm : (conjIntEquiv K).symm = conjIntEquiv K := by
  ext z
  dsimp only [conjIntEquiv]
  rw [RingOfIntegers.mapRingEquiv_symm_apply, RingOfIntegers.mapRingEquiv_apply]
  change (IsCMField.complexConj K).symm (z : K) = IsCMField.complexConj K (z : K)
  rw [AlgEquiv.symm_apply_eq]
  exact (IsCMField.complexConj_apply_apply K (z : K)).symm

private lemma conj_ideal_map (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.map (conjIntEquiv K).toRingHom (conjHeightOne K v).asIdeal = v.asIdeal := by
  change Ideal.map (conjIntEquiv K).toRingHom
    (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom) = v.asIdeal
  rw [conj_int_symm]
  exact Ideal.map_comap_eq_self_of_equiv (conjIntEquiv K) v.asIdeal

private lemma conj_valuation (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (conjHeightOne K v).valuation K x = v.valuation K (conjRingEquiv K x) := by
  have hint (r : 𝓞 K) :
      (conjHeightOne K v).intValuation r = v.intValuation (conjIntEquiv K r) := by
    by_cases hr : r = 0
    · simp [hr]
    have hs : conjIntEquiv K r ≠ 0 := by simp [hr]
    rw [(conjHeightOne K v).intValuation_eq_exp_neg_multiplicity hr,
      v.intValuation_eq_exp_neg_multiplicity hs, WithZero.exp_inj, neg_inj, Int.natCast_inj]
    have hdvd (n : ℕ) :
        (conjHeightOne K v).asIdeal ^ n ∣ Ideal.span {r} ↔
          v.asIdeal ^ n ∣ Ideal.span {conjIntEquiv K r} := by
      rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_iff_mem, ← conj_ideal_map v, ← Ideal.map_pow]
      exact ⟨Ideal.mem_map_of_mem _, fun h => by
        obtain ⟨y, hy, he⟩ :=
          (Ideal.mem_map_iff_of_surjective _ (conjIntEquiv K).surjective).mp h
        exact (conjIntEquiv K).injective he ▸ hy⟩
    exact le_antisymm
      ((FiniteMultiplicity.of_prime_left v.prime
        (Submodule.span_singleton_eq_bot.mp.mt hs)).le_multiplicity_of_pow_dvd
          ((hdvd _).mp (pow_multiplicity_dvd _ _)))
      ((FiniteMultiplicity.of_prime_left (conjHeightOne K v).prime
        (Submodule.span_singleton_eq_bot.mp.mt hr)).le_multiplicity_of_pow_dvd
          ((hdvd _).mpr (pow_multiplicity_dvd _ _)))
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨a, b, _, rfl⟩
  rw [map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hint a, hint b]
  change _ = v.valuation K
    (algebraMap (𝓞 K) K (conjIntEquiv K a) / algebraMap (𝓞 K) K (conjIntEquiv K b))
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]

private lemma conj_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (conjHeightOne K v).asIdeal.absNorm = v.asIdeal.absNorm := by
  change Nat.card (𝓞 K ⧸ (conjHeightOne K v).asIdeal) = Nat.card (𝓞 K ⧸ v.asIdeal)
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (conjIntEquiv K) (conj_ideal_map v).symm).toEquiv

private lemma withVal_conj_cont (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (withValConj K v) := by
  let w := conjHeightOne K v
  refine continuous_of_continuousAt_zero (withValConj K v) ?_
  rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  let c := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hc : c ≠ 0 := by
    intro h
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
      (h.trans (map_zero _).symm))
  obtain ⟨a, ha⟩ := w.valuation_surjective K c
  let y := WithVal.toVal (w.valuation K) a
  have hy : Valued.v (R := WithVal (w.valuation K)) y = c := ha
  have hy0 : Valued.v.restrict y ≠ 0 :=
    (Valuation.restrict_pos_iff Valued.v y).mpr (pos_iff_ne_zero.mpr (hy.trans_ne hc)) |>.ne'
  refine ⟨Units.mk0 (Valued.v.restrict y) hy0, trivial, ?_⟩
  intro z hz
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hz ⊢
  rw [Valuation.restrict_lt_iff_lt_embedding, Valuation.embedding_restrict, hy] at hz
  rw [Valuation.restrict_lt_iff_lt_embedding]
  change v.valuation K (conjRingEquiv K z.ofVal) < c
  rw [← conj_valuation]
  exact hz

private lemma adic_conj_coe (v : HeightOneSpectrum (𝓞 K)) (a : K) :
    adicConj K v (a : (conjHeightOne K v).adicCompletion K) =
      (conjRingEquiv K a : v.adicCompletion K) := by
  apply HeightOneSpectrum.adicCompletion.ext
  change UniformSpace.Completion.map (withValConj K v)
    (WithVal.toVal ((conjHeightOne K v).valuation K) a) =
      (WithVal.toVal (v.valuation K) (conjRingEquiv K a) : (v.valuation K).Completion)
  rw [UniformSpace.Completion.map_coe
    (uniformContinuous_addMonoidHom_of_continuous (withVal_conj_cont v))]
  rfl

private lemma adic_conj_cont (v : HeightOneSpectrum (𝓞 K)) : Continuous (adicConj K v) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v).comp <|
    UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K (conjHeightOne K v))

private lemma adic_conj_norm (v : HeightOneSpectrum (𝓞 K))
    (x : (conjHeightOne K v).adicCompletion K) :
    ‖adicConj K v x‖ = ‖x‖ := by
  let w := conjHeightOne K v
  let f : (w.valuation K).Completion → w.adicCompletion K :=
    HeightOneSpectrum.adicCompletion.ofCompletion
  have hf : Continuous f := HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w
  change ‖adicConj K v (f x.toCompletion)‖ = ‖f x.toCompletion‖
  refine UniformSpace.Completion.induction_on x.toCompletion
    (isClosed_eq ((adic_conj_cont v).comp hf).norm hf.norm) ?_
  intro a
  change ‖adicConj K v (a.ofVal : w.adicCompletion K)‖ = ‖(a.ofVal : w.adicCompletion K)‖
  rw [adic_conj_coe]
  change ‖FinitePlace.embedding v (conjRingEquiv K a.ofVal)‖ =
    ‖FinitePlace.embedding w a.ofVal‖
  rw [FinitePlace.norm_embedding', FinitePlace.norm_embedding', conj_valuation]
  have hb : (v.asIdeal.absNorm : ℝ≥0) = w.asIdeal.absNorm := by rw [conj_absNorm]
  generalize v.valuation K (conjRingEquiv K a.ofVal) = z
  change (↑(if hz : z = 0 then (0 : ℝ≥0)
    else (v.asIdeal.absNorm : ℝ≥0) ^ (WithZero.unzero hz).toAdd) : ℝ) =
    ↑(if hz : z = 0 then (0 : ℝ≥0)
      else (w.asIdeal.absNorm : ℝ≥0) ^ (WithZero.unzero hz).toAdd)
  rw [hb]

private lemma inf_conj_norm (w : InfinitePlace K) (x : w.Completion) :
    ‖infPlaceConj K w x‖ = ‖x‖ := by
  let f : WithAbs w.1 →+* WithAbs w.1 :=
    WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom
  have hiso : Isometry f := AddMonoidHomClass.isometry_of_norm f fun x => by
    simp only [f, WithAbs.norm_eq_apply_ofAbs, WithAbs.map_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, conjRingEquiv, RingEquiv.coe_mk]
    exact IsCMField.infinitePlace_complexConj K w x.ofAbs
  let e := InfinitePlace.Completion.isometryEquivCompletion w
  change ‖e.symm (hiso.mapRingHom (e x))‖ = ‖x‖
  rw [e.symm.isometry.norm_map_of_map_zero (map_zero (InfinitePlace.Completion.equiv w).symm),
    hiso.isometry_mapRingHom.norm_map_of_map_zero (map_zero hiso.mapRingHom),
    e.isometry.norm_map_of_map_zero (map_zero (InfinitePlace.Completion.equiv w))]

private lemma norm_conj (x : 𝔸[K]ˣ) : ideleNorm K (ideleConj K x) = ideleNorm K x := by
  change ‖infAdeleConj K (adeleFst K x.val)‖ *
    (∏ᶠ v, ‖adicConj K v (adeleSnd K x.val (conjHeightOne K v))‖) = _
  change _ = ‖adeleFst K x.val‖ * (∏ᶠ v, ‖adeleSnd K x.val v‖)
  congr 1
  · simp only [InfiniteAdeleRing.norm_def]
    exact Finset.prod_congr rfl fun w _ => by
      change ‖infPlaceConj K w (adeleFst K x.val w)‖ ^ w.mult = _
      rw [inf_conj_norm]
  · simp_rw [adic_conj_norm]
    exact finprod_comp_equiv (conjHeightOne K) (f := fun v => ‖adeleSnd K x.val v‖)

private lemma normChar_self_dual : IsGloballySelfDual K (normChar K) := by
  intro x
  change (Real.sqrt (ideleNorm K (x * ideleConj K x)) : ℂ) = (ideleNorm K x : ℂ)
  rw [map_mul, norm_conj, Real.sqrt_mul_self (norm_pos x).le]

private lemma prime_norm (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)] (hm : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2) :
    ‖(p : v.adicCompletion K)‖ = (p : ℝ) ^ (-2 : ℤ) := by
  let e := v.asIdeal.ramificationIdx ℤ
  haveI : v.asIdeal.IsPrime := v.isPrime
  haveI : v.asIdeal.LiesOver (pSpec p).asIdeal := hv
  have hp0 : (pIdeal p) ≠ ⊥ := (pSpec p).ne_bot
  have hQ : (pSpec p).valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
    change (pSpec p).valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      (pSpec p).intValuation_eq_exp_neg_multiplicity (Int.natCast_ne_zero.mpr hp.out.ne_zero)]
    have he : multiplicity (pSpec p).asIdeal (Ideal.span {(p : ℤ)}) = 1 := multiplicity_self
    rw [he]
    rfl
  have hK := HeightOneSpectrum.valuation_liesOver K (pSpec p) v (p : ℚ)
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (pSpec p).asIdeal v.asIdeal hp0
  rw [hQ, map_natCast, he, ← WithZero.exp_nsmul, smul_neg, nsmul_one] at hK
  have hP : (pIdeal p).absNorm = p := by
    rw [pIdeal, Ideal.absNorm_span_natCast]
    simp
  have hN := Ideal.absNorm_pow_inertiaDeg (pIdeal p) v.asIdeal
  rw [hP] at hN
  rw [← map_natCast (FinitePlace.embedding (K := K) v) p, FinitePlace.norm_embedding', ← hK]
  have hz : WithZero.exp (-(e : ℤ)) ≠ 0 := WithZero.coe_ne_zero
  rw [WithZeroMulInt.toNNReal_neg_apply _ hz]
  change ((v.asIdeal.absNorm : ℝ≥0) ^ (-(e : ℤ)) : ℝ) = _
  push_cast
  rw [← hN, Nat.cast_pow, ← zpow_natCast, ← zpow_mul]
  congr 1
  have hm' : (v.asIdeal.ramificationIdx ℤ : ℤ) * (v.asIdeal.inertiaDeg ℤ : ℤ) = 2 := by
    exact_mod_cast hm
  change (v.asIdeal.inertiaDeg ℤ : ℤ) * -(v.asIdeal.ramificationIdx ℤ : ℤ) = -2
  rw [mul_neg, mul_comm, hm']

private lemma conj_fixed (hd : Module.finrank ℚ K = 2) (p : ℕ) [hp : Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)]
    (hm : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2) :
    conjHeightOne K v = v := by
  let w := conjHeightOne K v
  have hw : w.asIdeal.LiesOver (pIdeal p) := by
    constructor
    rw [hv.over]
    change v.asIdeal.comap (algebraMap ℤ (𝓞 K)) =
      (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom).comap (algebraMap ℤ (𝓞 K))
    rw [Ideal.comap_comap]
    congr 1
    ext z
    simp
  haveI : (pIdeal p).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let V : (pIdeal p).primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
  let W : (pIdeal p).primesOver (𝓞 K) := ⟨w.asIdeal, w.isPrime, hw⟩
  let weight (q : (pIdeal p).primesOver (𝓞 K)) : ℕ :=
    q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ
  have hsum : ∑ q, weight q = 2 := by
    rw [show (∑ q, weight q) = Module.finrank ℤ (𝓞 K) from
      Ideal.sum_ramification_inertia_eq_finrank (pIdeal p) (𝓞 K), RingOfIntegers.rank, hd]
  have hV : weight V = 2 := hm
  have hW : 0 < weight W := by
    haveI : w.asIdeal.IsPrime := w.isPrime
    haveI : w.asIdeal.LiesOver (pIdeal p) := hw
    exact Nat.mul_pos (Ideal.ramificationIdx_pos w.asIdeal ℤ) (Ideal.inertiaDeg_pos w.asIdeal ℤ)
  have hWV : W = V := by
    by_contra hn
    have hle : weight W ≤ ∑ q ∈ Finset.univ.erase V, weight q :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩)
    have hsplit := Finset.sum_erase_add (s := Finset.univ) weight (Finset.mem_univ V)
    omega
  exact HeightOneSpectrum.ext (congrArg Subtype.val hWV)

private lemma local_prime_fixed (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (pIdeal p)] (hfix : conjHeightOne K v = v) :
    ideleConj K (localIdele K v (localUnitsMap p v (ratLocalUnit p))) =
      localIdele K v (localUnitsMap p v (ratLocalUnit p)) := by
  let u := localUnitsMap p v (ratLocalUnit p)
  apply Units.ext
  apply Prod.ext
  · change infAdeleConj K 1 = 1
    exact map_one _
  · refine Subtype.ext (funext fun w => ?_)
    change adicConj K w ((localFinIdele K v u).val (conjHeightOne K w)) =
      (localFinIdele K v u).val w
    by_cases hw : w = v
    · subst w
      have hcast (w : HeightOneSpectrum (𝓞 K)) (h : w = v) :
          (localFinIdele K v u).val w = (p : w.adicCompletion K) := by
        subst w
        rw [local_fin_same, local_prime_val]
      rw [hcast _ hfix, hcast _ rfl, map_natCast]
    · have hcw : conjHeightOne K w ≠ v :=
        fun h => hw ((conjHeightOne K).injective (h.trans hfix.symm))
      rw [local_fin_other _ _ hcw, local_fin_other _ _ hw, map_one]

private lemma nonquadratic (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (pIdeal p)] (ω : (v.adicCompletion K)ˣ →* ℂˣ)
    (hs : ((ω (localUnitsMap p v (ratLocalUnit p))).val : ℂ) ^ 2 = (p : ℂ) ^ (-2 : ℤ)) :
    ¬ RestrictsToQuadraticChar p v ω := by
  rintro ⟨η, hη, he⟩
  have hval := congrArg Units.val (he (ratLocalUnit p))
  rw [hval] at hs
  have hh : (1 : ℂ) = (p : ℂ) ^ (-2 : ℤ) := by
    rcases hη (ratLocalUnit p) with h | h <;> simpa [h] using hs
  have hreal : (1 : ℝ) = (p : ℝ) ^ (-2 : ℤ) := by
    apply Complex.ofReal_injective
    push_cast
    exact hh
  have hpgt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [zpow_neg, zpow_ofNat] at hreal
  have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  exact (ne_of_lt ((inv_lt_one₀ (lt_trans zero_lt_one hp2)).mpr hp2)) hreal.symm

private lemma local_square (hd : Module.finrank ℚ K = 2) (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)]
    (hm : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2)
    (χ : 𝔸[K]ˣ →* ℂˣ) (hχ : IsGloballySelfDual K χ) :
    (localComp K χ v (localUnitsMap p v (ratLocalUnit p))).val ^ 2 = (p : ℂ) ^ (-2 : ℤ) := by
  let x := localIdele K v (localUnitsMap p v (ratLocalUnit p))
  have h := hχ x
  rw [local_prime_fixed p v (conj_fixed hd p v hm), map_mul, Units.val_mul,
    norm_local, local_prime_val, prime_norm p v hm] at h
  push_cast at h
  exact (pow_two _).trans h

end HeckeProof

open HeckeProof

theorem OMA.solution : type_of% @OMA.S_mo_358386.main := by
  constructor
  · let G := CyclotomicField 4 ℚ
    letI : IsCyclotomicExtension {4} ℚ G :=
      @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
    letI : IsCMField G :=
      IsCyclotomicExtension.Rat.isCMField G ⟨4, Set.mem_singleton 4, by norm_num⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ G := inferInstanceAs (IsCyclotomicExtension {4} ℚ G)
    let ζ := IsCyclotomicExtension.zeta 4 ℚ G
    have hζ : IsPrimitiveRoot ζ (2 ^ (1 + 1)) :=
      IsCyclotomicExtension.zeta_spec 4 ℚ G
    let v : HeightOneSpectrum (𝓞 G) :=
      ⟨Ideal.span {hζ.toInteger - 1},
        IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 1 hζ,
        IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot 2 1 hζ⟩
    have hv : v.asIdeal.LiesOver (pIdeal 2) :=
      IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one 2 1 hζ
    haveI : v.asIdeal.IsPrime := v.isPrime
    haveI : v.asIdeal.LiesOver (pIdeal 2) := hv
    have hram := IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one 2 1 hζ
    have hin := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow 2 1 G v.asIdeal
    have hm : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 := by
      change (Ideal.span {hζ.toInteger - 1}).ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2
      rw [hin, hram]
      decide
    refine ⟨v, hv, normChar G, normChar_cont, normChar_principal, normChar_self_dual, ?_, ?_⟩
    · change (Real.sqrt (ideleNorm G (localIdele G v (localUnitsMap 2 v (ratLocalUnit 2)))) : ℂ) = _
      rw [norm_local, local_prime_val, prime_norm 2 v hm]
      have h : (↑(2 : ℕ) : ℝ) ^ (-2 : ℤ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    · have hd : Module.finrank ℚ G = 2 := by
        calc
          Module.finrank ℚ G = Nat.totient 4 := IsCyclotomicExtension.Rat.finrank 4 G
          _ = 2 := by decide
      exact nonquadratic 2 v _ (local_square hd 2 v hm _ normChar_self_dual)
  · intro K _ _ _ hd p _ v _ hm χ hχ
    have hs := local_square hd p v hm χ hχ
    exact ⟨hs, nonquadratic p v _ hs⟩
