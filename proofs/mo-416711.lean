import OMAStatements.S_mo_416711
open OMA.S_mo_416711
open scoped RestrictedProduct WithZero
private lemma mo416711_not_compact
    {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P H : Subgroup G) (hPH : P ≤ H) (hH : IsOpen (H : Set G))
    (j : ℕ → G ⧸ H) (hj : Function.Injective j) :
    ¬ componentQuotientIsCompletion (G ⧸ P) := by
  intro hc
  change CompactSpace ((G ⧸ P) ⧸ Subgroup.connectedComponentOfOne (G ⧸ P)) ∧ _ at hc
  let := hc.1
  let : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  let f : G ⧸ P →* G ⧸ H := QuotientGroup.lift P (QuotientGroup.mk' H) (by
    intro x hx
    simpa only [QuotientGroup.ker_mk'] using hPH hx)
  have hf : Continuous f :=
    (QuotientGroup.isQuotientMap_mk P).continuous_iff.mpr QuotientGroup.continuous_mk
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
    exact ⟨QuotientGroup.mk x, rfl⟩
  let N := Subgroup.connectedComponentOfOne (G ⧸ P)
  have hN : N ≤ f.ker := by
    intro x hx
    change x ∈ connectedComponent (1 : G ⧸ P) at hx
    change f x = 1
    have hh := ((isPreconnected_connectedComponent (x := (1 : G ⧸ P))).image f hf.continuousOn).subsingleton
    exact (hh ⟨x, hx, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩).trans (map_one f)
  let g : (G ⧸ P) ⧸ N →* G ⧸ H := QuotientGroup.lift N f hN
  have hg : Continuous g := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hf
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hfs y
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hK : IsCompact (Set.univ : Set (G ⧸ H)) := by
    rw [← Set.range_eq_univ.mpr hgs]
    simpa only [Set.image_univ] using isCompact_univ.image hg
  let : CompactSpace (G ⧸ H) := ⟨hK⟩
  let : Finite (G ⧸ H) := finite_of_compact_of_discrete
  let : Finite ℕ := Finite.of_injective j hj
  exact not_finite ℕ

open IsDedekindDomain

private lemma mo416711_infty_surjective (F : Type) [Field F] [DecidableEq (RatFunc F)] :
    Function.Surjective (RatFunc.inftyValuation F) := by
  intro b
  by_cases hb : b = 0
  · exact ⟨0, (map_zero _).trans hb.symm⟩
  refine ⟨RatFunc.X ^ b.log, ?_⟩
  rw [map_zpow₀, RatFunc.inftyValuation.X, ← WithZero.exp_zsmul]
  simpa [zsmul_eq_mul] using WithZero.exp_log hb

private lemma mo416711_infty_X_gt (F : Type) [Field F] [DecidableEq (RatFunc F)] :
    1 < RatFunc.inftyValuation F RatFunc.X := by
  rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero (M := ℤ), WithZero.exp_lt_exp]
  exact Int.zero_lt_one

private lemma mo416711_polynomial_unit {F : Type} [Field F] {a b : Polynomial F}
    (ha : a ≠ 0) (hab : IsCoprime a b)
    (h : ∀ v : HeightOneSpectrum (Polynomial F), v.intValuation a = v.intValuation b) :
    IsUnit a := by
  by_contra hn
  obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hn ha
  let v : HeightOneSpectrum (Polynomial F) :=
    ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime,
      fun he => hp.ne_zero (Ideal.span_singleton_eq_bot.mp he)⟩
  have hva : a ∈ v.asIdeal := Ideal.mem_span_singleton.mpr hpa
  have hvb : b ∈ v.asIdeal := by
    by_contra hb
    exact (HeightOneSpectrum.intValuation_eq_one_iff.mp
      ((h v).trans (HeightOneSpectrum.intValuation_eq_one_iff.mpr hb))) hva
  have hvb' : p ∣ b := Ideal.mem_span_singleton.mp hvb
  obtain ⟨s, t, e⟩ := hab
  exact hp.not_isUnit (isUnit_of_dvd_one
    (e ▸ dvd_add (dvd_mul_of_dvd_right hpa s) (dvd_mul_of_dvd_right hvb' t)))

private lemma mo416711_infty_eq_one {F : Type} [Field F] [DecidableEq (RatFunc F)]
    {x : RatFunc F} (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum (Polynomial F), v.valuation (RatFunc F) x = 1) :
    RatFunc.inftyValuation F x = 1 := by
  have hnum := RatFunc.num_ne_zero hx
  have hden := RatFunc.denom_ne_zero x
  have he (v : HeightOneSpectrum (Polynomial F)) :
      v.intValuation x.num = v.intValuation x.denom := by
    have hh := h v
    rw [← RatFunc.num_div_denom x, map_div₀] at hh
    have hd0 : (algebraMap (Polynomial F) (RatFunc F)) x.denom ≠ 0 :=
      by simpa only [map_zero] using (IsFractionRing.injective (Polynomial F) (RatFunc F)).ne hden
    have h' := (div_eq_one_iff_eq ((map_ne_zero _).2 hd0)).mp hh
    simpa only [HeightOneSpectrum.valuation_of_algebraMap] using h'
  have hu := mo416711_polynomial_unit hnum (RatFunc.isCoprime_num_denom x) he
  have hv := mo416711_polynomial_unit hden (RatFunc.isCoprime_num_denom x).symm
    (fun v => (he v).symm)
  have hn : x.num.natDegree = 0 :=
    Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.isUnit_iff_degree_eq_zero.mp hu)
  have hd : x.denom.natDegree = 0 :=
    Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.isUnit_iff_degree_eq_zero.mp hv)
  rw [← RatFunc.num_div_denom x, map_div₀,
    RatFunc.inftyValuation_apply F, RatFunc.inftyValuation_apply F,
    RatFunc.inftyValuation.polynomial F hnum, RatFunc.inftyValuation.polynomial F hden,
    hn, hd]
  exact div_self WithZero.exp_ne_zero

private abbrev mo416711_locals {K : Type} [Field K] (v : Place K) :=
  v.val.Completionˣ

private noncomputable def mo416711_eval {K : Type} [Field K] (v : Place K) :
    Ideles K →* mo416711_locals v :=
  RestrictedProduct.evalMonoidHom (mo416711_locals (K := K)) (B := localUnits) v

private lemma mo416711_localMap_val {K : Type} [Field K] (v : Place K) (u : Kˣ) :
    Valued.v (↑(localMap v u) : v.val.Completion) = v.val (u : K) := by
  change Valued.v (↑((WithVal.equiv v.val).symm (u : K)) : v.val.Completion) = _
  rw [Valued.valuedCompletion_apply]
  rfl

private def mo416711_integral (K : Type) [Field K] : Subgroup (Ideles K) where
  carrier := {x | ∀ v : Place K, mo416711_eval v x ∈ localUnits v}
  one_mem' v := by rw [map_one]; exact (localUnits v).one_mem
  mul_mem' {x y} hx hy v := by
    rw [map_mul]
    exact (localUnits v).mul_mem (hx v) (hy v)
  inv_mem' {x} hx v := by
    change mo416711_eval v x⁻¹ ∈ localUnits v
    rw [map_inv]
    exact (localUnits v).inv_mem (hx v)

private lemma mo416711_integral_open (K : Type) [Field K] :
    IsOpen (mo416711_integral K : Set (Ideles K)) := by
  let R := mo416711_locals (K := K)
  let A (v : Place K) : Set (R v) := localUnits v
  have hopen : ∀ v, IsOpen (A v) := Fact.out
  let f : ((v : Place K) → A v) → Ideles K :=
    RestrictedProduct.structureMap R A Filter.cofinite
  have hf : IsOpen (Set.range f) :=
    (RestrictedProduct.isOpenEmbedding_structureMap (R := R) hopen).isOpen_range
  have he : (mo416711_integral K : Set (Ideles K)) = Set.range f := by
    ext x
    constructor
    · intro hx
      refine ⟨fun v => ⟨mo416711_eval v x, hx v⟩, ?_⟩
      exact RestrictedProduct.ext R A (fun v => rfl)
    · rintro ⟨y, rfl⟩ v
      exact (y v).property
  exact he.symm ▸ hf

private lemma mo416711_single {K : Type} [Field K] (p : Place K) (u : mo416711_locals p) :
    ∃ a : Ideles K, mo416711_eval p a = u ∧
      ∀ v : Place K, v ≠ p → mo416711_eval v a = 1 := by
  classical
  let f := Function.update (fun v : Place K => (1 : mo416711_locals v)) p u
  have hf : ∀ᶠ v in Filter.cofinite, f v ∈ localUnits v := by
    apply Filter.eventually_cofinite.mpr
    apply (Set.finite_singleton p).subset
    intro v hv
    by_contra hn
    have hn' : v ≠ p := hn
    apply hv
    rw [show f v = 1 from Function.update_of_ne hn' u _]
    exact (localUnits v).one_mem
  refine ⟨RestrictedProduct.mk f hf, ?_, ?_⟩
  · change f p = u
    exact Function.update_self p u _
  · intro v hv
    change f v = 1
    exact Function.update_of_ne hv u _

private lemma mo416711_rational (F : Type) [Field F] :
    ¬ componentQuotientIsCompletion (Ideles (RatFunc F) ⧸ principal (RatFunc F)) := by
  classical
  let p : Place (RatFunc F) := ⟨RatFunc.inftyValuation F, mo416711_infty_surjective F⟩
  let t : (RatFunc F)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  obtain ⟨a, ha, hoa⟩ := mo416711_single p (localMap p t)
  let U := mo416711_integral (RatFunc F)
  let H := U ⊔ principal (RatFunc F)
  have hH : IsOpen (H : Set (Ideles (RatFunc F))) := by
    apply H.isOpen_of_mem_nhds (g := 1)
    exact Filter.mem_of_superset ((mo416711_integral_open (RatFunc F)).mem_nhds U.one_mem)
      (show U ≤ H from le_sup_left)
  refine mo416711_not_compact (principal (RatFunc F)) H le_sup_right hH
    (fun n => QuotientGroup.mk (a ^ n)) ?_
  intro m n e
  have he : a ^ m / a ^ n ∈ H := QuotientGroup.eq_iff_div_mem.mp e
  obtain ⟨y, hy, z, hz, hprod⟩ := Subgroup.mem_sup.mp he
  change ∃ u : (RatFunc F)ˣ,
    (fun v : Place (RatFunc F) => localMap v u) = (fun v => mo416711_eval v z) at hz
  obtain ⟨u, hu⟩ := hz
  let V (v : Place (RatFunc F)) (b : Ideles (RatFunc F)) : ℤᵐ⁰ :=
    Valued.v (↑(mo416711_eval v b) : v.val.Completion)
  have hglobal (v : Place (RatFunc F)) : V v (a ^ m / a ^ n) = v.val (u : RatFunc F) := by
    have hzv : mo416711_eval v z = localMap v u := (congrFun hu v).symm
    have hyv : V v y = 1 := hy v
    dsimp only [V] at hyv ⊢
    rw [← hprod, map_mul, Units.val_mul, map_mul, hyv, one_mul, hzv, mo416711_localMap_val]
  have hcalc (v : Place (RatFunc F)) :
      V v (a ^ m / a ^ n) = (V v a) ^ m / (V v a) ^ n := by
    dsimp only [V]
    simp only [map_div, map_pow, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, map_div₀]
  have hfinite (w : HeightOneSpectrum (Polynomial F)) :
      w.valuation (RatFunc F) (u : RatFunc F) = 1 := by
    let v : Place (RatFunc F) := ⟨w.valuation _, w.valuation_surjective _⟩
    have hv : v ≠ p := by
      intro ee
      have ex : w.valuation (RatFunc F) RatFunc.X = RatFunc.inftyValuation F RatFunc.X :=
        congrArg (fun q : Place (RatFunc F) => q.val RatFunc.X) ee
      have hw := w.valuation_le_one (K := RatFunc F) (Polynomial.X : Polynomial F)
      change w.valuation (RatFunc F) ((algebraMap (Polynomial F) (RatFunc F)) Polynomial.X) ≤ 1 at hw
      rw [RatFunc.algebraMap_X, ex] at hw
      exact (not_le_of_gt (mo416711_infty_X_gt F)) hw
    change v.val (u : RatFunc F) = 1
    have hV : V v a = 1 := by simp [V, hoa v hv]
    rw [← hglobal v, hcalc v, hV, one_pow, one_pow, div_one]
  have hVu : V p a = RatFunc.inftyValuation F RatFunc.X := by
    dsimp only [V]
    rw [ha, mo416711_localMap_val]
    rfl
  have hv_ratio : V p (a ^ m / a ^ n) = 1 :=
    (hglobal p).trans (mo416711_infty_eq_one (Units.ne_zero u) hfinite)
  rw [hcalc p, hVu] at hv_ratio
  have hgt := mo416711_infty_X_gt F
  have hpos : 0 < RatFunc.inftyValuation F RatFunc.X := zero_lt_one.trans hgt
  exact pow_right_injective₀ hpos hgt.ne'
    ((div_eq_one_iff_eq (pow_ne_zero _ hpos.ne')).mp hv_ratio)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416711.main) := by
  intro h
  exact mo416711_rational (ZMod 2) (h.2 (ZMod 2) (RatFunc (ZMod 2)))
