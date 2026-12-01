import OMAStatements.S_mo_253019

namespace OMA.P_mo_253019

open Polynomial

abbrev Series := PowerSeries ℂ
abbrev Laurent := FractionRing Series

lemma binomial_power (s : ℂ) (n : ℕ) :
    PowerSeries.binomialSeries ℂ (n * s) = PowerSeries.binomialSeries ℂ s ^ n := by
  induction n with
  | zero => simp [PowerSeries.binomialSeries_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, PowerSeries.binomialSeries_add, ih, pow_succ]

lemma series_root (a b : ℂ) (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ x : Series, x ^ n = PowerSeries.C a + PowerSeries.C b * PowerSeries.X := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n : ℂ) * (n : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hnC
  have h := (binomial_power (n : ℂ)⁻¹ n).symm
  rw [he, ← Nat.cast_one, PowerSeries.binomialSeries_nat, pow_one] at h
  refine ⟨PowerSeries.C c * PowerSeries.rescale (b / a)
    (PowerSeries.binomialSeries ℂ (n : ℂ)⁻¹), ?_⟩
  rw [mul_pow, ← map_pow, hc, ← map_pow, h, map_add, map_one, PowerSeries.rescale_X, mul_add,
    mul_one, ← mul_assoc, ← map_mul]
  congr 2
  field_simp

lemma series_eisenstein {n : ℕ} (hn : 0 < n) {u : Series}
    (hu : PowerSeries.constantCoeff u ≠ 0) :
    Irreducible (X ^ n - C ((algebraMap Series Laurent) (PowerSeries.X * u))) := by
  let f : Polynomial Series := X ^ n - C (PowerSeries.X * u)
  have hm : f.Monic := monic_X_pow_sub_C _ hn.ne'
  suffices hi : Irreducible f by
    simpa [f, Polynomial.map_sub] using
      (hm.irreducible_iff_irreducible_map_fraction_map (K := Laurent)).mp hi
  have hdeg : f.degree = (n : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero]
    congr 1
    exact natDegree_X_pow_sub_C
  have hcoeff : f.coeff 0 = -(PowerSeries.X * u) := by
    simp only [f, coeff_sub, coeff_X_pow, Ne.symm hn.ne', if_false, coeff_C_zero, zero_sub]
  apply irreducible_of_eisenstein_criterion PowerSeries.span_X_isPrime
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact PowerSeries.X_prime.not_dvd_one
  · intro j hj
    have hjn : j < n := by
      exact_mod_cast (hdeg ▸ hj)
    rw [Ideal.mem_span_singleton]
    by_cases hj0 : j = 0
    · subst j
      rw [hcoeff, dvd_neg, PowerSeries.X_dvd_iff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    · simp only [f, coeff_sub, coeff_X_pow, ne_of_lt hjn, if_false, coeff_C, hj0, sub_zero, dvd_zero]
  · rw [hdeg]
    exact_mod_cast hn
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [hcoeff, dvd_neg, pow_two]
    intro h
    obtain ⟨v, hv⟩ := h
    apply hu
    apply PowerSeries.X_dvd_iff.mp
    refine ⟨v, mul_left_cancel₀ PowerSeries.X_ne_zero ?_⟩
    simpa only [mul_assoc] using hv
  · exact hm.isPrimitive

lemma adjoin_map_injective {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) (f : Polynomial R) (hf : f.Monic) :
    Function.Injective (AdjoinRoot.map φ f (f.map φ) (dvd_refl _)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    have hmap : AdjoinRoot.map φ f (f.map φ) (dvd_refl _) (AdjoinRoot.mk f g) =
        AdjoinRoot.mk (f.map φ) (g.map φ) := by
      have he : (AdjoinRoot.map φ f (f.map φ) (dvd_refl _)).comp (AdjoinRoot.mk f) =
          (AdjoinRoot.mk (f.map φ)).comp (Polynomial.mapRingHom φ) := by
        apply Polynomial.ringHom_ext
        · intro a
          simp
        · simp
      exact DFunLike.congr_fun he g
    rw [hmap, AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (hf.map φ),
      ← map_modByMonic φ hf, ← Polynomial.map_zero φ] at hx
    exact AdjoinRoot.mk_eq_zero.mpr ((modByMonic_eq_zero_iff_dvd hf).mp
      (Polynomial.map_injective φ hφ hx))

lemma adjoin_domain {R : Type} [CommRing R] {φ : R →+* Laurent}
    (hφ : Function.Injective φ) {f : Polynomial R} (hf : f.Monic)
    (hirr : Irreducible (f.map φ)) : IsDomain (AdjoinRoot f) := by
  letI : Fact (Irreducible (f.map φ)) := ⟨hirr⟩
  exact (adjoin_map_injective φ hφ f hf).isDomain _

noncomputable def seriesAt (a : ℂ) : Polynomial ℂ →+* Series :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorAlgHom a).toRingHom

lemma seriesAt_injective (a : ℂ) : Function.Injective (seriesAt a) :=
  (Polynomial.coe_injective ℂ).comp (Polynomial.taylor_injective a)

lemma seriesAt_affine (a b s : ℂ) :
    seriesAt s (C a + C b * X) =
      PowerSeries.C (a + b * s) + PowerSeries.C b * PowerSeries.X := by
  rw [map_add, map_mul]
  have hC (c : ℂ) : seriesAt s (C c) = PowerSeries.C c := by
    change ((Polynomial.taylor s (C c) : Polynomial ℂ) : Series) = _
    rw [Polynomial.taylor_C, Polynomial.coe_C]
  have hX : seriesAt s X = PowerSeries.X + PowerSeries.C s := by
    change ((Polynomial.taylor s X : Polynomial ℂ) : Series) = _
    rw [Polynomial.taylor_X, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  rw [hC, hC, hX, mul_add, ← map_mul, add_left_comm, ← map_add, add_comm]

lemma adjoin_root_pow {A : Type} [CommRing A] (c : A) (n : ℕ) :
    let f : Polynomial A := X ^ n - C c
    AdjoinRoot.root f ^ n = AdjoinRoot.of f c := by
  let f : Polynomial A := X ^ n - C c
  change AdjoinRoot.root f ^ n = AdjoinRoot.of f c
  have he := AdjoinRoot.eval₂_root f
  change (X ^ n - C c).eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 at he
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at he
  exact sub_eq_zero.mp he

structure Stage (r : ℕ) (a : ℕ → Polynomial ℂ) (m : ℕ) where
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  base : Polynomial ℂ →+* A
  integral : base.IsIntegral
  root : ℕ → A
  relation : ∀ i < m, root i ^ r = base (a i)
  lift : ∀ (B : Type) [CommRing B] (g : Polynomial ℂ →+* B) (x : ℕ → B),
    (∀ i < m, x i ^ r = g (a i)) →
      ∃ φ : A →+* B, φ.comp base = g ∧ ∀ i < m, φ (root i) = x i

instance {r a m} (T : Stage r a m) : CommRing T.A := T.ring
instance {r a m} (T : Stage r a m) : IsDomain T.A := T.domain

noncomputable def Stage.zero (r : ℕ) (a : ℕ → Polynomial ℂ) : Stage r a 0 where
  A := Polynomial ℂ
  base := RingHom.id _
  integral := RingHom.isIntegral_of_surjective _ Function.surjective_id
  root := fun _ => 0
  relation := fun i hi => (Nat.not_lt_zero i hi).elim
  lift := fun _ _ g _ _ => ⟨g, g.comp_id, fun i hi => (Nat.not_lt_zero i hi).elim⟩

noncomputable def Stage.step {r a m} (T : Stage r a m) (hr : 0 < r)
    (hD : IsDomain (AdjoinRoot (X ^ r - C (T.base (a m))))) : Stage r a (m + 1) := by
  classical
  let f : Polynomial T.A := X ^ r - C (T.base (a m))
  letI : IsDomain (AdjoinRoot f) := hD
  let roots (i : ℕ) : AdjoinRoot f :=
    if i = m then AdjoinRoot.root f else AdjoinRoot.of f (T.root i)
  refine {
    A := AdjoinRoot f
    base := (AdjoinRoot.of f).comp T.base
    integral := ?_
    root := roots
    relation := ?_
    lift := ?_ }
  · apply T.integral.trans
    have hm : f.Monic := monic_X_pow_sub_C _ hr.ne'
    letI : Module.Finite T.A (AdjoinRoot f) := hm.finite_adjoinRoot
    change ∀ x, IsIntegral T.A x
    exact Algebra.IsIntegral.isIntegral
  · intro i hi
    by_cases h : i = m
    · subst i
      simpa only [roots, if_pos rfl, RingHom.comp_apply] using adjoin_root_pow (T.base (a m)) r
    · simp only [roots, if_neg h, RingHom.comp_apply, ← map_pow,
        T.relation i (by omega : i < m)]
  · intro B _ g x hx
    obtain ⟨φ, hφ, hroot⟩ := T.lift B g x (fun i hi => hx i (by omega))
    have hh (p : Polynomial ℂ) : φ (T.base p) = g p := DFunLike.congr_fun hφ p
    have he : f.eval₂ φ (x m) = 0 := by
      simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, hh, hx m (Nat.lt_succ_self m),
        sub_self]
    refine ⟨AdjoinRoot.lift φ (x m) he, ?_, ?_⟩
    · apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, AdjoinRoot.lift_of, hh]
    · intro i hi
      by_cases h : i = m
      · subst i
        simp [roots]
      · simp only [roots, if_neg h, AdjoinRoot.lift_of, hroot i (by omega : i < m)]

lemma Stage.lift_injective {r a m} (T : Stage r a m) {B : Type} [CommRing B]
    {φ : T.A →+* B} (h : Function.Injective (φ.comp T.base)) :
    Function.Injective φ := by
  letI : Algebra (Polynomial ℂ) T.A := T.base.toAlgebra
  haveI : Algebra.IsIntegral (Polynomial ℂ) T.A := ⟨T.integral⟩
  apply (RingHom.injective_iff_ker_eq_bot φ).mpr
  apply Ideal.eq_bot_of_comap_eq_bot (R := Polynomial ℂ)
  change RingHom.ker (φ.comp T.base) = ⊥
  exact (RingHom.injective_iff_ker_eq_bot _).mp h

noncomputable def affine (v : ℕ → ℂ) (i : ℕ) : Polynomial ℂ :=
  C (1 - v i) + C (v i) * X

lemma seriesAt_affine_family (v : ℕ → ℂ) (i : ℕ) (s : ℂ) :
    seriesAt s (affine v i) =
      PowerSeries.C (1 - v i + v i * s) + PowerSeries.C (v i) * PowerSeries.X :=
  seriesAt_affine _ _ _

lemma Stage.specialize {r v m} (T : Stage r (affine v) m) (hr : 0 < r)
    (s : ℂ) (hs : ∀ i < m, 1 - v i + v i * s ≠ 0) :
    ∃ φ : T.A →+* Series, φ.comp T.base = seriesAt s := by
  classical
  have hex (i : ℕ) (hi : i < m) :
      ∃ x : Series, x ^ r = seriesAt s (affine v i) := by
    rw [seriesAt_affine_family]
    exact series_root _ _ (hs i hi) hr
  let x (i : ℕ) : Series := if hi : i < m then (hex i hi).choose else 0
  obtain ⟨φ, hφ, _⟩ := T.lift Series (seriesAt s) x (by
    intro i hi
    simpa only [x, dif_pos hi] using (hex i hi).choose_spec)
  exact ⟨φ, hφ⟩

lemma Stage.domain_at {r a m} (T : Stage r a m) {n : ℕ} (hn : 0 < n)
    (φ : T.A →+* Series) (s : ℂ) (hφ : φ.comp T.base = seriesAt s)
    (c : T.A) (u : Series) (hu : PowerSeries.constantCoeff u ≠ 0)
    (hc : φ c = PowerSeries.X * u) :
    IsDomain (AdjoinRoot (X ^ n - C c)) := by
  let ψ := (algebraMap Series Laurent).comp φ
  have hψ : Function.Injective ψ := (IsFractionRing.injective Series Laurent).comp
    (T.lift_injective (hφ.symm ▸ seriesAt_injective s))
  apply adjoin_domain hψ (monic_X_pow_sub_C c hn.ne')
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    RingHom.comp_apply, ψ, hc] using series_eisenstein hn hu

lemma affine_value_at_zero (v w : ℂ) :
    1 - v + v * (1 - w⁻¹) = 1 - v / w := by
  rw [div_eq_mul_inv]
  ring

lemma stage_exists (r : ℕ) (v : ℕ → ℂ) (hr : 0 < r) (m : ℕ)
    (hnz : ∀ i < m, v i ≠ 0)
    (hd : ∀ i < m, ∀ j < m, i ≠ j → v i ≠ v j) :
    Nonempty (Stage r (affine v) m) := by
  induction m with
  | zero => exact ⟨Stage.zero r (affine v)⟩
  | succ m ih =>
    obtain ⟨T⟩ := ih (fun i hi => hnz i (by omega))
      (fun i hi j hj => hd i (by omega) j (by omega))
    have hm := hnz m (Nat.lt_succ_self m)
    let s := 1 - (v m)⁻¹
    have hs (i : ℕ) (hi : i < m) : 1 - v i + v i * s ≠ 0 := by
      dsimp only [s]
      rw [affine_value_at_zero]
      intro h
      have hh := (div_eq_iff hm).mp (sub_eq_zero.mp h).symm
      exact hd i (by omega) m (Nat.lt_succ_self m) (by omega) (by simpa using hh)
    obtain ⟨φ, hφ⟩ := T.specialize hr s hs
    have he : φ (T.base (affine v m)) = PowerSeries.X * PowerSeries.C (v m) := by
      change (φ.comp T.base) (affine v m) = _
      rw [hφ, seriesAt_affine_family]
      dsimp only [s]
      rw [affine_value_at_zero]
      simp [hm, mul_comm]
    have hD := T.domain_at hr φ s hφ (T.base (affine v m)) (PowerSeries.C (v m))
      (by simpa using hm) he
    exact ⟨T.step hr hD⟩

noncomputable def Stage.last {r v m} (T : Stage r (affine v) m) (k : ℕ) (z : ℂ) : T.A :=
  T.base (C z⁻¹) * (∏ i ∈ Finset.Icc 1 k, T.root (i - 1)) * (1 - T.base X)

lemma Stage.last_domain {r v m} (T : Stage r (affine v) m) (hr : 0 < r)
    {k : ℕ} (hk : k ≤ m) {z : ℂ} (hz : z ≠ 0) :
    IsDomain (AdjoinRoot (X ^ (r + k) - C (T.last k z))) := by
  obtain ⟨φ, hφ⟩ := T.specialize hr 1 (by intro i hi; ring_nf; exact one_ne_zero)
  have he (f : Polynomial ℂ) : φ (T.base f) = seriesAt 1 f := DFunLike.congr_fun hφ f
  have hC : seriesAt 1 (C z⁻¹) = PowerSeries.C z⁻¹ := by
    change ((Polynomial.taylor 1 (C z⁻¹) : Polynomial ℂ) : Series) = _
    rw [Polynomial.taylor_C, Polynomial.coe_C]
  have hX : seriesAt 1 X = PowerSeries.X + 1 := by
    change ((Polynomial.taylor 1 X : Polynomial ℂ) : Series) = _
    rw [Polynomial.taylor_X, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, map_one]
  let u := -(PowerSeries.C z⁻¹ * ∏ i ∈ Finset.Icc 1 k, φ (T.root (i - 1)))
  have hu : PowerSeries.constantCoeff u ≠ 0 := by
    simp only [u, map_neg, map_mul, PowerSeries.constantCoeff_C, map_prod, neg_ne_zero]
    apply mul_ne_zero (inv_ne_zero hz)
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hh := Finset.mem_Icc.mp hi
    have hrel := congrArg (fun x => PowerSeries.constantCoeff (φ x))
      (T.relation (i - 1) (by omega))
    simp only [map_pow, he, seriesAt_affine_family, map_add, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, add_zero, mul_one] at hrel
    rw [sub_add_cancel] at hrel
    intro h
    rw [h, zero_pow hr.ne'] at hrel
    exact zero_ne_one hrel
  apply T.domain_at (by omega : 0 < r + k) φ 1 hφ (T.last k z) u hu
  simp only [Stage.last, map_mul, map_prod, he, map_sub, map_one, hC, hX, u]
  ring

lemma eq_of_unit_mul_sub_eq_zero {B : Type} [CommRing B] {u x y : B} (hu : IsUnit u) :
    u * (x - y) = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hu
    apply sub_eq_zero.mp
    calc
      x - y = (↑w⁻¹ : B) * (u * (x - y)) := by rw [← hw, ← mul_assoc]; simp
      _ = 0 := by rw [h, mul_zero]
  · intro h
    simp [h]

lemma ordinary_relation {B : Type} [CommRing B] (g : Polynomial ℂ →+* B)
    {z : ℂ} (hz : z ≠ 0) (v : ℕ → ℂ) (i : ℕ) (x : B) :
    g (C z) * x - g (C (z * v i)) * g X - g (C (z - z * v i)) = 0 ↔
      x = g (affine v i) := by
  have hu : IsUnit (g (C z)) := ((isUnit_iff_ne_zero.mpr hz).map C).map g
  have he : g (C z) * x - g (C (z * v i)) * g X - g (C (z - z * v i)) =
      g (C z) * (x - g (affine v i)) := by
    have h₁ : z * (1 - v i) = z - z * v i := by ring
    rw [← h₁]
    simp only [affine, map_add, map_mul]
    ring
  rw [he, eq_of_unit_mul_sub_eq_zero hu]

lemma exceptional_relation {B : Type} [CommRing B] (g : Polynomial ℂ →+* B)
    {z : ℂ} (hz : z ≠ 0) (x prod : B) :
    g (C z) * x - prod * (1 - g X) = 0 ↔
      x = g (C z⁻¹) * prod * (1 - g X) := by
  have hu : IsUnit (g (C z)) := ((isUnit_iff_ne_zero.mpr hz).map C).map g
  have hh : g (C z) * g (C z⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz, map_one, map_one]
  have he : g (C z) * (x - g (C z⁻¹) * prod * (1 - g X)) =
      g (C z) * x - prod * (1 - g X) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hh, one_mul]
  rw [← he, eq_of_unit_mul_sub_eq_zero hu]

open OMA.S_mo_253019

lemma xv_at {ℓ : ℕ} (i : Fin (ℓ + 1)) : xv ℓ i = MvPolynomial.X i := by
  simp [xv, i.isLt]

lemma eval_xv {B : Type} [CommRing B] (c : ℂ →+* B) (y : ℕ → B)
    {ℓ i : ℕ} (hi : i < ℓ + 1) :
    MvPolynomial.eval₂Hom c (fun j : Fin (ℓ + 1) => y j) (xv ℓ i) = y i := by
  rw [xv_at (⟨i, hi⟩ : Fin (ℓ + 1)), MvPolynomial.eval₂Hom_X']

lemma domain_quotient (ℓ r k : ℕ) (z : ℕ → ℂ) (h3 : 3 ≤ ℓ) (hr : 0 < r)
    (hk : k ≤ ℓ - 1) (hz : ∀ i ∈ Finset.Icc 1 ℓ, z i ≠ 0)
    (hd : ∀ i ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc 1 ℓ, i ≠ j → z i ≠ z j) :
    IsDomain (MvPolynomial (Fin (ℓ + 1)) ℂ ⧸ I ℓ r k z) := by
  classical
  have hzℓ := hz ℓ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let v (i : ℕ) := z (i + 1) / z ℓ
  have hv (i : ℕ) : z ℓ * v i = z (i + 1) := by
    rw [mul_comm, div_mul_cancel₀ _ hzℓ]
  have hvlast : v (ℓ - 1) = 1 := by
    dsimp only [v]
    rw [show ℓ - 1 + 1 = ℓ by omega, div_self hzℓ]
  have ha_last : affine v (ℓ - 1) = X := by simp [affine, hvlast]
  obtain ⟨T⟩ := stage_exists r v hr ℓ
    (by
      intro i hi
      exact div_ne_zero (hz (i+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hzℓ)
    (by
      intro i hi j hj hij he
      apply hd (i+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (j+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
      rw [← hv i, ← hv j, he])
  let J := I ℓ r k z
  let Q := MvPolynomial (Fin (ℓ + 1)) ℂ ⧸ J
  let μ : MvPolynomial (Fin (ℓ + 1)) ℂ →+* Q := Ideal.Quotient.mk J
  let Y (i : ℕ) := μ (xv ℓ i)
  let g : Polynomial ℂ →+* Q :=
    Polynomial.eval₂RingHom (μ.comp MvPolynomial.C) (Y ℓ ^ r)
  have gC (a : ℂ) : g (C a) = μ (MvPolynomial.C a) := Polynomial.eval₂_C _ _
  have gX : g X = Y ℓ ^ r := Polynomial.eval₂_X _ _
  have hQq (i : ℕ) (hi : i < ℓ) : Y (i + 1) ^ r = g (affine v i) := by
    by_cases hel : i + 1 = ℓ
    · have hix : i = ℓ - 1 := by omega
      rw [hix, ha_last, gX, show ℓ - 1 + 1 = ℓ by omega]
    · apply (ordinary_relation g hzℓ v i _).mp
      rw [hv, gX, gC, gC, gC]
      have hq : μ (q ℓ r z (i + 1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i + 1, ⟨by omega, by omega⟩, rfl⟩))
      simpa only [q, map_sub, map_mul, map_pow, Y] using hq
  obtain ⟨ρ, hρ, hρroot⟩ := T.lift Q g (fun i => Y (i + 1)) hQq
  have hρbase (u : Polynomial ℂ) : ρ (T.base u) = g u := DFunLike.congr_fun hρ u
  have hQp : Y 0 ^ (r + k) = ρ (T.last k (z ℓ)) := by
    have hp : μ (p ℓ r k z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert _ _))
    have hprod :
        (∏ i ∈ Finset.Icc 1 k, ρ (T.root (i - 1))) = ∏ i ∈ Finset.Icc 1 k, Y i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hh := Finset.mem_Icc.mp hi
      rw [hρroot (i - 1) (by omega), show i - 1 + 1 = i by omega]
    simp only [Stage.last, map_mul, map_prod, hρbase, map_sub, map_one, hprod]
    apply (exceptional_relation g hzℓ _ _).mp
    simpa only [p, map_sub, map_mul, map_pow, map_prod, map_one, gC, gX, Y] using hp
  let f : Polynomial T.A := X ^ (r + k) - C (T.last k (z ℓ))
  let F := AdjoinRoot f
  letI : IsDomain F := T.last_domain hr (by omega : k ≤ ℓ) hzℓ
  let e : T.A →+* F := AdjoinRoot.of f
  let b := e.comp T.base
  let y (i : ℕ) : F := if i = 0 then AdjoinRoot.root f else e (T.root (i - 1))
  have hy (i : ℕ) (hi : i ≠ 0) : y i = e (T.root (i - 1)) := if_neg hi
  have hy0 : y 0 = AdjoinRoot.root f := if_pos rfl
  have hlast : b X = y ℓ ^ r := by
    rw [hy ℓ (by omega), ← map_pow, T.relation (ℓ - 1) (by omega), ha_last]
    rfl
  let ev : MvPolynomial (Fin (ℓ + 1)) ℂ →+* F :=
    MvPolynomial.eval₂Hom (b.comp C) (fun i => y i)
  have evX {i : ℕ} (hi : i < ℓ + 1) : ev (xv ℓ i) = y i := eval_xv _ _ hi
  have evC (a : ℂ) : ev (MvPolynomial.C a) = b (C a) := MvPolynomial.eval₂Hom_C _ _ _
  have hkill : ∀ a ∈ J, ev a = 0 := by
    change J ≤ RingHom.ker ev
    apply Ideal.span_le.mpr
    intro a ha
    change ev a = 0
    rcases ha with ha | ⟨i, hi, rfl⟩
    · subst a
      have hprod :
          (∏ i ∈ Finset.Icc 1 k, y i) = e (∏ i ∈ Finset.Icc 1 k, T.root (i - 1)) := by
        rw [map_prod]
        apply Finset.prod_congr rfl
        intro i hi
        exact hy i (by have := (Finset.mem_Icc.mp hi).1; omega)
      have hpmap : (∏ i ∈ Finset.Icc 1 k, ev (xv ℓ i)) = ∏ i ∈ Finset.Icc 1 k, y i := by
        apply Finset.prod_congr rfl
        intro i hi
        exact evX (by have := (Finset.mem_Icc.mp hi).2; omega)
      simp only [p, map_sub, map_mul, map_prod, map_one, map_pow, evC, evX (by omega : 0 < ℓ + 1),
        evX (Nat.lt_succ_self ℓ), hpmap, ← hlast]
      apply (exceptional_relation b hzℓ _ _).mpr
      rw [hy0, hprod]
      have hpow : AdjoinRoot.root f ^ (r + k) = e (T.last k (z ℓ)) :=
        adjoin_root_pow (T.last k (z ℓ)) (r + k)
      rw [hpow]
      simp only [Stage.last, map_mul, map_sub, map_one, b, RingHom.comp_apply]
    · have hi₁ : 1 ≤ i := hi.1
      have hi₂ : i < ℓ := hi.2
      simp only [q, map_sub, map_mul, map_pow, evC, evX (by omega : i < ℓ + 1),
        evX (Nat.lt_succ_self ℓ), ← hlast]
      rw [← show z ℓ * v (i - 1) = z i by
        rw [hv, show i - 1 + 1 = i by omega]]
      have he : y i ^ r = b (affine v (i - 1)) := by
        rw [hy i (by omega), ← map_pow, T.relation (i - 1) (by omega)]
        rfl
      simpa only [map_sub] using (ordinary_relation b hzℓ v (i - 1) _).mpr he
  let toF := Ideal.Quotient.lift J ev hkill
  have hroot : f.eval₂ ρ (Y 0) = 0 := by
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, hQp, sub_self]
  let fromF : F →+* Q := AdjoinRoot.lift ρ (Y 0) hroot
  have hfromC (a : ℂ) : fromF (b (C a)) = μ (MvPolynomial.C a) := by
    change fromF (AdjoinRoot.of f (T.base (C a))) = _
    rw [AdjoinRoot.lift_of hroot, hρbase, gC]
  have hfromX (i : ℕ) (hi : i < ℓ + 1) : fromF (y i) = Y i := by
    by_cases hi0 : i = 0
    · subst i
      rw [hy0]
      exact AdjoinRoot.lift_root hroot
    · rw [hy i hi0]
      change fromF (AdjoinRoot.of f (T.root (i - 1))) = Y i
      rw [AdjoinRoot.lift_of hroot, hρroot (i - 1) (by omega),
        show i - 1 + 1 = i by omega]
  have hcomp : fromF.comp ev = μ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change fromF (ev (MvPolynomial.C a)) = _
      rw [evC, hfromC]
    · intro i
      rw [← xv_at i]
      change fromF (ev (xv ℓ i)) = Y i
      rw [evX i.isLt, hfromX i i.isLt]
  have hleft : Function.LeftInverse fromF toF := by
    intro x
    obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := J)) x
    change fromF (toF (Ideal.Quotient.mk J a)) = _
    rw [Ideal.Quotient.lift_mk]
    exact DFunLike.congr_fun hcomp a
  exact hleft.injective.isDomain toF

end OMA.P_mo_253019

theorem OMA.solution : type_of% @OMA.S_mo_253019.main := by
  intro ℓ r k z h3 hr hk hkl hz hd
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    (OMA.P_mo_253019.domain_quotient ℓ r k z h3 (by omega) hkl hz hd)
