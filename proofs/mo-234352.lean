import OMAStatements.S_mo_234352
open OMA.S_mo_234352
open Polynomial IsDedekindDomain

namespace MO234352

abbrev G := WithZero (Multiplicative ℤ)

lemma step_lt : (WithZero.exp (-1 : ℤ) : G) < 1 := by
  rw [← WithZero.exp_zero (M := ℤ), WithZero.exp_lt_exp]
  omega

lemma lt_step_iff {a : G} : a < 1 ↔ a ≤ WithZero.exp (-1 : ℤ) := by
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    change WithZero.exp a.toAdd < 1 ↔ WithZero.exp a.toAdd ≤ WithZero.exp (-1 : ℤ)
    rw [← WithZero.exp_zero (M := ℤ), WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

lemma val_eq {K : Type*} [Field K] (v w : Valuation K G)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (h : ∀ x, v x ≤ 1 ↔ w x ≤ 1) : v = w := by
  have cmp (x y : K) : v x ≤ v y ↔ w x ≤ w y := by
    by_cases hy : y = 0
    · simp [hy, map_eq_zero]
    · simpa only [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).2 hy)),
        div_le_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero w).2 hy))] using h (x / y)
  obtain ⟨u, hu⟩ := hv (WithZero.exp (-1 : ℤ))
  obtain ⟨z, hz⟩ := hw (WithZero.exp (-1 : ℤ))
  have hu' : w u = WithZero.exp (-1 : ℤ) := by
    apply le_antisymm
    · apply lt_step_iff.mp
      exact lt_of_not_ge (fun hh => step_lt.not_ge (by simpa [hu] using (cmp 1 u).mpr (by simpa using hh)))
    · rw [← hz]
      apply (cmp z u).mp
      rw [hu]
      apply lt_step_iff.mp
      exact lt_of_not_ge (fun hh => step_lt.not_ge (by simpa [hz] using (cmp 1 z).mp (by simpa using hh)))
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : v x ≠ 0 := (_root_.map_ne_zero v).2 hx
    obtain ⟨n, hn⟩ : ∃ n : ℤ, v x = WithZero.exp n := by
      generalize hval : v x = a at hnx ⊢
      induction a using WithZero.recZeroCoe with
      | zero => exact (hnx rfl).elim
      | coe a => exact ⟨a.toAdd, rfl⟩
    have H : v x = v (u ^ (-n)) := by
      rw [hn, map_zpow₀, hu, ← WithZero.exp_zsmul]
      congr 1
      simp
    have J : w x = w (u ^ (-n)) :=
      le_antisymm ((cmp _ _).mp H.le) ((cmp _ _).mp H.ge)
    rw [H, J, map_zpow₀, map_zpow₀, hu, hu']

lemma classify {B K : Type*} [CommRing B] [IsDedekindDomain B] [Field K]
    [Algebra B K] [IsFractionRing B K] (v : Valuation K G) (hv : Function.Surjective v)
    (hB : ∀ b : B, v (algebraMap B K b) ≤ 1) :
    ∃ P : HeightOneSpectrum B, v = P.valuation K := by
  let f : B →+* v.valuationSubring := (algebraMap B K).codRestrict _ hB
  let I : Ideal B := (IsLocalRing.maximalIdeal v.valuationSubring).comap f
  have hI (b : B) : b ∈ I ↔ v (algebraMap B K b) < 1 := by
    change f b ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ _
    exact Valuation.mem_maximalIdeal_iff _ _
  have hn : I ≠ ⊥ := by
    obtain ⟨x, hx⟩ := hv (WithZero.exp (-1 : ℤ))
    obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors B) x
    have hxa : v (algebraMap B K a) < 1 := by
      rw [← hab, map_mul, hx]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hB b)) step_lt
    intro he
    have ha : a = 0 := by simpa [he] using (hI a).mpr hxa
    have hneq : algebraMap B K (b : B) ≠ 0 :=
      fun hb => (nonZeroDivisors.ne_zero b.property) ((IsFractionRing.injective B K) (by simpa using hb))
    have hh : x * algebraMap B K (b : B) = 0 := by rwa [ha, map_zero] at hab
    rcases mul_eq_zero.mp hh with h | h
    · exact (WithZero.exp_ne_zero (a := (-1 : ℤ))) (by simpa only [h, map_zero] using hx.symm)
    · exact hneq h
  let P : HeightOneSpectrum B := ⟨I, Ideal.IsPrime.comap f, hn⟩
  refine ⟨P, val_eq v (P.valuation K) hv (P.valuation_surjective K) ?_⟩
  intro x
  obtain ⟨a,b,h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq x
  · have hb : v (algebraMap B K (b : B)) = 1 :=
      le_antisymm (hB _) (le_of_not_gt (fun hh => b.property ((hI _).mpr hh)))
    have hb' : P.valuation K (algebraMap B K (b : B)) = 1 := by
      apply le_antisymm (P.valuation_le_one _) (le_of_not_gt _)
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_dvd,
        Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact b.property
    have h₁ := congrArg v h
    have h₂ := congrArg (P.valuation K) h
    simp only [map_mul, hb, hb', mul_one] at h₁ h₂
    exact ⟨fun _ => h₂ ▸ P.valuation_le_one _, fun _ => h₁ ▸ hB _⟩
  · have hb : v (algebraMap B K (b : B)) = 1 :=
      le_antisymm (hB _) (le_of_not_gt (fun hh => b.property ((hI _).mpr hh)))
    have hb' : P.valuation K (algebraMap B K (b : B)) = 1 := by
      apply le_antisymm (P.valuation_le_one _) (le_of_not_gt _)
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_dvd,
        Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact b.property
    have h₁ := congrArg v h
    have h₂ := congrArg (P.valuation K) h
    simp only [map_mul, hb, hb'] at h₁ h₂
    have key (c d : G) (hd : d ≤ 1) (hc : c * d = 1) : c ≤ 1 ↔ d = 1 := by
      constructor
      · intro hh
        exact le_antisymm hd (hc ▸ mul_le_of_le_one_left zero_le hh)
      · intro hh
        simpa [hh] using hc.le
    rw [key _ _ (hB _) h₁, key _ _ (P.valuation_le_one _) h₂]
    have h₃ : P.valuation K (algebraMap B K a) ≤ 1 := P.valuation_le_one _
    rw [le_antisymm_iff, le_antisymm_iff]
    simp only [hB, h₃, true_and, ← not_lt]
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_dvd,
      Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, hI]

end MO234352

namespace MO234352

lemma coeff_mul_one {k : Type*} [Field k] (a b : PowerSeries k) :
    PowerSeries.coeff 1 (a * b) =
      PowerSeries.constantCoeff a * PowerSeries.coeff 1 b +
        PowerSeries.constantCoeff b * PowerSeries.coeff 1 a := by
  rw [PowerSeries.coeff_mul]
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  rw [h]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, mul_comm]

lemma coeff_pow_one {k : Type*} [Field k] (a : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff 1 (a ^ n) =
      (n : k) * PowerSeries.constantCoeff a ^ (n - 1) * PowerSeries.coeff 1 a := by
  cases n with
  | zero => simp [PowerSeries.coeff_one]
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ a, coeff_mul_one, ih]
      push_cast
      simp only [map_pow, Nat.add_sub_cancel]
      rw [pow_succ (PowerSeries.constantCoeff a)]
      ring

lemma const_coeff {F k : Type*} [Field F] [Finite F] [Field k]
    (f : F →+* PowerSeries k) (c : F) : PowerSeries.coeff 1 (f c) = 0 := by
  letI := Fintype.ofFinite F
  have hp : (f c) ^ Fintype.card F = f c := by rw [← map_pow, FiniteField.pow_card]
  have hq : (Fintype.card F : k) = 0 := by
    rw [← map_natCast (PowerSeries.constantCoeff.comp f), FiniteField.cast_card_eq_zero, map_zero]
  have he := congrArg (PowerSeries.coeff (R := k) 1) hp
  rwa [coeff_pow_one, hq, zero_mul, zero_mul, eq_comm] at he

lemma val_constants {F K : Type*} [Field F] [Finite F] [Field K]
    (f : F →+* K) (v : Valuation K G) (c : F) : v (f c) ≤ 1 := by
  letI := Fintype.ofFinite F
  by_contra! h
  have he : v (f c) ^ (Fintype.card F - 1) = 1 := by
    rw [← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one c, map_one, map_one]
    intro hc
    simp [hc] at h
  have hc : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  exact (one_lt_pow₀ h hc).ne' he

lemma deriv_coeff {k : Type*} [Field k] (x : LaurentSeries k) (n : ℤ) :
    (LaurentSeries.derivative k x).coeff n = (n + 1 : ℤ) • x.coeff (n + 1) := by
  simp [LaurentSeries.hasseDeriv_coeff]

lemma derivative_unit_iff {k : Type*} [Field k] (x : LaurentSeries k)
    (hx : (Valued.v : Valuation (LaurentSeries k) G) x ≤ 1) :
    (Valued.v : Valuation (LaurentSeries k) G) (LaurentSeries.derivative k x) = 1 ↔
      x.coeff 1 ≠ 0 := by
  have hz : ∀ n : ℤ, n < 0 → x.coeff n = 0 :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0)).mp (by simpa using hx)
  have hd : ∀ n : ℤ, n < 0 → (LaurentSeries.derivative k x).coeff n = 0 := by
    intro n hn
    rw [deriv_coeff]
    by_cases h : n + 1 = 0
    · simp [h]
    · rw [hz _ (by omega), smul_zero]
  have hle : (Valued.v : Valuation (LaurentSeries k) G) (LaurentSeries.derivative k x) ≤ 1 := by
    simpa using (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0)).mpr hd
  rw [le_antisymm_iff, and_iff_right hle, ← not_lt, lt_step_iff,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 1)]
  have he : (LaurentSeries.derivative k x).coeff 0 = x.coeff 1 := by simp [deriv_coeff]
  constructor
  · intro h h0
    apply h
    intro n hn
    by_cases hn' : n < 0
    · exact hd n hn'
    · have : n = 0 := by omega
      simpa [this, he] using h0
  · intro h H
    exact h (he ▸ H 0 (by decide))

lemma psMap_exists {B k : Type*} [CommRing B] [Field k] (f : B →+* LaurentSeries k)
    (hf : ∀ b, (Valued.v : Valuation (LaurentSeries k) G) (f b) ≤ 1) :
    ∃ g : B →+* PowerSeries k, ∀ b, HahnSeries.ofPowerSeries ℤ k (g b) = f b := by
  let e := LaurentSeries.powerSeriesEquivSubring k
  have hm (b : B) : f b ∈ LaurentSeries.powerSeries_as_subring k := by
    obtain ⟨p,hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe k _).mp (hf b)
    rw [← hp]
    exact (e p).property
  let j := f.codRestrict _ hm
  refine ⟨e.symm.toRingHom.comp j, ?_⟩
  intro b
  exact congrArg Subtype.val (e.apply_symm_apply (j b))

lemma coeffDerivation {A B k : Type*} [CommRing A] [CommRing B] [Field k] [Algebra A B]
    (g : B →+* PowerSeries k)
    (hg : ∀ a, PowerSeries.coeff 1 (g (algebraMap A B a)) = 0) :
    letI : Algebra B k := (PowerSeries.constantCoeff.comp g).toAlgebra
    letI : Algebra A k := ((PowerSeries.constantCoeff.comp g).comp (algebraMap A B)).toAlgebra
    ∃ D : Derivation A B k, ∀ b, D b = PowerSeries.coeff 1 (g b) := by
  letI : Algebra B k := (PowerSeries.constantCoeff.comp g).toAlgebra
  letI : Algebra A k := ((PowerSeries.constantCoeff.comp g).comp (algebraMap A B)).toAlgebra
  refine ⟨{ toLinearMap := {
              toFun := fun b => PowerSeries.coeff 1 (g b)
              map_add' := by intros; simp
              map_smul' := ?_ }
            map_one_eq_zero' := by change PowerSeries.coeff 1 (g 1) = 0; simp [PowerSeries.coeff_one]
            leibniz' := ?_ }, fun _ => rfl⟩
  · intro a b
    rw [Algebra.smul_def, map_mul, coeff_mul_one, hg, mul_zero, add_zero]
    rfl
  · intro a b
    change PowerSeries.coeff 1 (g (a * b)) =
      PowerSeries.constantCoeff (g a) * PowerSeries.coeff 1 (g b) +
        PowerSeries.constantCoeff (g b) * PowerSeries.coeff 1 (g a)
    rw [map_mul, coeff_mul_one]

end MO234352

namespace MO234352

lemma integral_le {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (v : Valuation K G) (hA : ∀ a : A, v (algebraMap A K a) ≤ 1) {x : K}
    (hx : IsIntegral A x) : v x ≤ 1 := by
  let f : A →+* v.valuationSubring := (algebraMap A K).codRestrict _ hA
  letI : Algebra A v.valuationSubring := f.toAlgebra
  letI : IsScalarTower A v.valuationSubring K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsIntegrallyClosed v.valuationSubring := (Valuation.valuationSubring.integers v).isIntegrallyClosed
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := ↥v.valuationSubring))
  rw [← hy]
  exact y.property

lemma affine_valuation {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra F[X] K] {t : K} (ha : ∀ q : F[X], algebraMap F[X] K q = aeval t q)
    (v : Valuation K G) (ht : v t ≤ 1) :
    ∀ q : F[X], v (algebraMap F[X] K q) ≤ 1 := by
  intro q
  rw [ha]
  change aeval t q ∈ v.valuationSubring
  induction q using Polynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact val_constants (algebraMap F K) v c
  | add p q hp hq =>
    rw [map_add]
    exact v.valuationSubring.toSubring.add_mem hp hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact v.valuationSubring.toSubring.mul_mem ih ht

lemma finite_prime_lt {B K : Type*} [CommRing B] [IsDedekindDomain B] [Field K]
    [Algebra B K] [IsFractionRing B K] (b : B) (hb : b ≠ 0) :
    Set.Finite {P : HeightOneSpectrum B | P.valuation K (algebraMap B K b) < 1} := by
  convert Ideal.finite_factors (I := Ideal.span {b}) (Ideal.span_singleton_eq_bot.not.mpr hb) using 1
  ext P
  change P.valuation K (algebraMap B K b) < 1 ↔ P.asIdeal ∣ Ideal.span {b}
  rw [HeightOneSpectrum.valuation_of_algebraMap (K := K), HeightOneSpectrum.intValuation_lt_one_iff_dvd]

lemma ps_val_lt {k : Type*} [Field k] (x : PowerSeries k) :
    (Valued.v : Valuation (LaurentSeries k) G) (HahnSeries.ofPowerSeries ℤ k x) < 1 ↔
      PowerSeries.constantCoeff x = 0 := by
  rw [lt_step_iff]
  have h := LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero k (d := 1) x
  simpa [Nat.lt_one_iff, PowerSeries.coeff_zero_eq_constantCoeff] using h

lemma ps_uniformizer {k : Type*} [Field k] (x : PowerSeries k)
    (hx : (Valued.v : Valuation (LaurentSeries k) G) (HahnSeries.ofPowerSeries ℤ k x) =
      WithZero.exp (-1 : ℤ)) : PowerSeries.coeff 1 x ≠ 0 := by
  intro h
  have h0 := (ps_val_lt x).mp (hx ▸ step_lt)
  have he : (Valued.v : Valuation (LaurentSeries k) G) (HahnSeries.ofPowerSeries ℤ k x) ≤
      WithZero.exp (-2 : ℤ) := by
    apply (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero k (d := 2) x).mpr
    intro n hn
    interval_cases n
    · simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    · exact h
  rw [hx, WithZero.exp_le_exp] at he
  omega

end MO234352

namespace MO234352

lemma minpoly_deriv_ne {A E B K : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field E] [Algebra A E] [IsFractionRing A E] [Field K] [Algebra E K]
    [Algebra A K] [IsScalarTower A E K] [Algebra.IsSeparable E K]
    [CommRing B] [IsDomain B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    (b : B) (hb : IsIntegral A b) : aeval b (derivative (minpoly A b)) ≠ 0 := by
  intro h
  have he := minpoly.isIntegrallyClosed_eq_field_fractions E K hb
  have hs : (minpoly E (algebraMap B K b)).Separable := Algebra.IsSeparable.isSeparable E _
  apply hs.aeval_derivative_ne_zero (minpoly.aeval E (algebraMap B K b))
  rw [he, derivative_map, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq,
    ← aeval_def]
  let j := IsScalarTower.toAlgHom A B K
  change aeval (j b) (derivative (minpoly A b)) = 0
  rw [aeval_algHom_apply j, h, map_zero]

set_option maxHeartbeats 600000 in
lemma local_good {F B K k : Type*} [Field F] [Finite F] [CommRing B] [IsDedekindDomain B]
    [Field K] [Field k] [Algebra F K] [Algebra F[X] K] [Algebra F[X] B]
    [Algebra B K] [IsScalarTower F[X] B K] [IsFractionRing B K] {t : K}
    (ha : ∀ q : F[X], algebraMap F[X] K q = aeval t q)
    (S : Finset B) (hS : Submodule.span F[X] (S : Set B) = ⊤)
    (P : HeightOneSpectrum B)
    (hgood : ∀ b ∈ S, P.valuation K (algebraMap B K (aeval b (derivative (minpoly F[X] b)))) = 1)
    (f : K →+* LaurentSeries k)
    (hf : ∀ x, (Valued.v : Valuation (LaurentSeries k) G) (f x) = P.valuation K x)
    (ht : P.valuation K t ≤ 1) :
    (Valued.v : Valuation (LaurentSeries k) G) (LaurentSeries.derivative k (f t)) = 1 := by
  let v := P.valuation K
  by_contra hb
  have hct : (f t).coeff 1 = 0 := by
    by_contra h
    exact hb ((derivative_unit_iff _ (by rw [hf]; exact ht)).mpr h)
  let fV : v.valuationSubring →+* LaurentSeries k := f.comp v.valuationSubring.toSubring.subtype
  obtain ⟨g, hg⟩ := psMap_exists fV (fun b => by change Valued.v (f (b : K)) ≤ 1; rw [hf]; exact b.property)
  let j : B →+* v.valuationSubring := (algebraMap B K).codRestrict _ P.valuation_le_one
  let gB : B →+* PowerSeries k := g.comp j
  have hgB (b : B) : HahnSeries.ofPowerSeries ℤ k (gB b) = f (algebraMap B K b) := hg (j b)
  have hc : ∀ q : F[X], PowerSeries.coeff 1 (gB (algebraMap F[X] B q)) = 0 := by
    let l := gB.comp (algebraMap F[X] B)
    change ∀ q : F[X], PowerSeries.coeff 1 (l q) = 0
    intro q
    induction q using Polynomial.induction_on with
    | C c => exact const_coeff (l.comp Polynomial.C) c
    | add p q hp hq => simp [hp, hq]
    | monomial n c ih =>
      have hX : PowerSeries.coeff 1 (l X) = 0 := by
        have h := hgB (algebraMap F[X] B (X : F[X]))
        rw [← IsScalarTower.algebraMap_apply, ha, aeval_X] at h
        rw [← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (n := 1)]
        exact h ▸ hct
      rw [pow_succ, ← mul_assoc, map_mul, coeff_mul_one, hX, ih, mul_zero, mul_zero, add_zero]
  letI : Algebra B k := (PowerSeries.constantCoeff.comp gB).toAlgebra
  letI : Algebra F[X] k := ((PowerSeries.constantCoeff.comp gB).comp (algebraMap F[X] B)).toAlgebra
  obtain ⟨D,hD⟩ := coeffDerivation gB hc
  have hgen : ∀ b ∈ S, D b = 0 := by
    intro b hb'
    have h := D.map_aeval (minpoly F[X] b) b
    rw [minpoly.aeval, map_zero] at h
    let d := aeval b (derivative (minpoly F[X] b))
    have hd : PowerSeries.constantCoeff (gB d) ≠ 0 := by
      intro hd'
      have hl := (ps_val_lt (gB d)).mpr hd'
      rw [hgB, hf, hgood b hb'] at hl
      exact (lt_irrefl _) hl
    change 0 = PowerSeries.constantCoeff (gB d) * D b at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd
  have hB (b : B) : PowerSeries.coeff 1 (gB b) = 0 := by
    rw [← hD]
    have hm : b ∈ Submodule.span F[X] (S : Set B) := by rw [hS]; trivial
    exact Submodule.span_induction hgen (map_zero D)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by
        change D.toLinearMap (a • x) = 0
        rw [map_smul, show D.toLinearMap x = 0 from hx, smul_zero]) hm
  obtain ⟨u,hu⟩ := P.valuation_surjective K (WithZero.exp (-1 : ℤ))
  have hu' : v u ≤ 1 := hu ▸ step_lt.le
  let U : v.valuationSubring := ⟨u,hu'⟩
  have hU : (Valued.v : Valuation (LaurentSeries k) G) (HahnSeries.ofPowerSeries ℤ k (g U)) =
      WithZero.exp (-1 : ℤ) := by rw [hg]; exact (hf u).trans hu
  obtain ⟨a,d,had⟩ := P.exists_primeCompl_mul_eq_of_integer u hu'
  have he : U * j d = j a := Subtype.ext had
  have hc' : PowerSeries.coeff 1 (g (U * j d)) = 0 := by rw [he]; exact hB a
  rw [map_mul, coeff_mul_one] at hc'
  have hd : PowerSeries.constantCoeff (gB d) ≠ 0 := by
    intro h
    have H := (ps_val_lt (gB d)).mpr h
    rw [hgB, hf, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at H
    exact d.property H
  change PowerSeries.constantCoeff (g U) * PowerSeries.coeff 1 (gB d) +
    PowerSeries.constantCoeff (gB d) * PowerSeries.coeff 1 (g U) = 0 at hc'
  rw [hB, mul_zero, zero_add] at hc'
  exact ps_uniformizer _ hU ((mul_eq_zero.mp hc').resolve_left hd)

end MO234352

namespace MO234352

def critical {K : Type*} [Field K] (t : K) (v : Valuation K G) : Prop :=
  let w : Valuation v.Completion G := Valued.v
  let k := IsLocalRing.ResidueField ↥(w.valuationSubring)
  let s : Valuation (LaurentSeries k) G := Valued.v
  ∃ e : v.Completion ≃+* LaurentSeries k,
    (∀ x : v.Completion, s (e x) = w x) ∧
      s (LaurentSeries.derivative k (e (t : v.Completion))) ≠ 1

set_option maxHeartbeats 800000 in
lemma chart {F K E : Type*} [Field F] [Finite F] [Field K] [Field E]
    [Algebra F K] [Algebra F[X] K] [Algebra F[X] E] [Algebra E K]
    [IsScalarTower F[X] E K] [IsFractionRing F[X] E]
    [FiniteDimensional E K] [Algebra.IsSeparable E K] (t : K)
    (ha : ∀ q : F[X], algebraMap F[X] K q = aeval t q) :
    Set.Finite {v : Valuation K G | Function.Surjective v ∧ v t < 1} ∧
    Set.Finite {v : Valuation K G | Function.Surjective v ∧ v t ≤ 1 ∧ critical t v} := by
  classical
  let A := F[X]
  let B := ↥(integralClosure A K)
  letI : IsFractionRing B K := IsIntegralClosure.isFractionRing_of_finite_extension A E K B
  letI : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A E K B
  letI : Module.Finite A B := IsIntegralClosure.finite A E K B
  have hc (v : Valuation K G) (hv : Function.Surjective v) (ht : v t ≤ 1) :
      ∃ P : HeightOneSpectrum B, v = P.valuation K := by
    apply classify v hv
    intro b
    exact integral_le v (affine_valuation ha v ht) b.property
  have hx : algebraMap A K (X : A) = t := by rw [ha, aeval_X]
  let tb : B := algebraMap A B (X : A)
  have htB : algebraMap B K tb = t := by rw [← hx]; exact (IsScalarTower.algebraMap_apply A B K _).symm
  have htb : tb ≠ 0 := by
    intro hz
    have H : algebraMap A K (X : A) = 0 := by
      rw [IsScalarTower.algebraMap_apply A B K, ← show tb = algebraMap A B X from rfl, hz, map_zero]
    rw [IsScalarTower.algebraMap_apply A E K] at H
    exact X_ne_zero ((IsFractionRing.injective A E) ((algebraMap E K).injective (by simpa using H)))
  constructor
  · apply ((finite_prime_lt (K := K) tb htb).image (fun P => P.valuation K)).subset
    rintro v ⟨hv,ht⟩
    obtain ⟨P,rfl⟩ := hc v hv ht.le
    exact ⟨P, by simpa only [Set.mem_setOf_eq, htB] using ht, rfl⟩
  · obtain ⟨S,hS⟩ := (Module.Finite.fg_top (R := A) (M := B))
    let d (b : B) : B := aeval b (derivative (minpoly A b))
    have hd (b : B) : d b ≠ 0 :=
      minpoly_deriv_ne (E := E) (K := K) b (Algebra.IsIntegral.isIntegral b)
    have hfin : Set.Finite (⋃ b : S, {P : HeightOneSpectrum B |
        P.valuation K (algebraMap B K (d b)) < 1}) :=
      Set.finite_iUnion (fun b => finite_prime_lt (d b) (hd b))
    apply (hfin.image (fun P => P.valuation K)).subset
    rintro v ⟨hv,ht,hbad⟩
    obtain ⟨P,rfl⟩ := hc v hv ht
    refine ⟨P, ?_, rfl⟩
    by_contra hn
    have hgood : ∀ b ∈ S, P.valuation K (algebraMap B K (d b)) = 1 := by
      intro b hb
      exact le_antisymm (P.valuation_le_one _) (le_of_not_gt fun h =>
        hn (Set.mem_iUnion.mpr ⟨⟨b,hb⟩,h⟩))
    obtain ⟨e,he,hne⟩ := hbad
    let v := P.valuation K
    let j : K →+* v.Completion := UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v).symm.toRingHom
    let f := e.toRingHom.comp j
    have hf : ∀ x, Valued.v (f x) = P.valuation K x := by
      intro x
      exact (he _).trans (Valued.valuedCompletion_apply (WithVal.toVal v x))
    exact hne (local_good ha S hS P hgood f hf ht)

set_option maxHeartbeats 600000 in
lemma chart_of_transcendental {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (t : K) (ht : Transcendental F t)
    [FiniteDimensional (IntermediateField.adjoin F {t}) K]
    [Algebra.IsSeparable (IntermediateField.adjoin F {t}) K] :
    Set.Finite {v : Valuation K G | Function.Surjective v ∧ v t < 1} ∧
    Set.Finite {v : Valuation K G | Function.Surjective v ∧ v t ≤ 1 ∧ critical t v} := by
  let E := IntermediateField.adjoin F ({t} : Set K)
  let x := IntermediateField.AdjoinSimple.gen F t
  letI : Algebra F[X] ↥E := (aeval x).toRingHom.toAlgebra
  letI : Algebra F[X] K := (aeval t).toRingHom.toAlgebra
  letI : IsScalarTower F[X] ↥E K := IsScalarTower.of_algebraMap_eq fun q => by
    change aeval t q = E.val (aeval x q)
    exact aeval_algHom_apply E.val x q
  let e := RatFunc.algEquivOfTranscendental t ht
  let j : E →ₐ[F[X]] RatFunc F :=
    { e.symm.toRingEquiv.toRingHom with
      commutes' := fun q => RatFunc.algEquivOfTranscendental_symm_aeval t ht q }
  letI : IsFractionRing F[X] ↥E := IsFractionRing.of_algHom j
  exact chart (F := F) (E := ↥E) t fun _ => rfl

end MO234352

open MO234352

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_234352.main := by
  classical
  intro p hp F K _ _ _ _ _ _ _ hK hF t ht
  letI : FunctionField F K := hK
  letI : Algebra.IsSeparable (IntermediateField.adjoin F ({t} : Set K)) K := ht
  have htr : Transcendental F t := by
    intro h
    have hmem : t ∈ algebraicClosure F K := mem_algebraicClosure_iff.mpr h
    rw [hF, IntermediateField.mem_bot] at hmem
    have he : IntermediateField.adjoin F ({t} : Set K) = ⊥ :=
      le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (IntermediateField.mem_bot.mpr hmem))) bot_le
    letI : Algebra.IsSeparable (⊥ : IntermediateField F K) K := he ▸ ht
    letI : Algebra.IsAlgebraic F (⊥ : IntermediateField F K) := inferInstance
    letI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.trans F (⊥ : IntermediateField F K) K
    have h' := Algebra.IsAlgebraic.isAlgebraic (R := F) (algebraMap (RatFunc F) K RatFunc.X)
    obtain ⟨q,hq,hq'⟩ := h'
    have hzero : (aeval (RatFunc.X : RatFunc F)) q = 0 := by
      apply (algebraMap (RatFunc F) K).injective
      let j := IsScalarTower.toAlgHom F (RatFunc F) K
      change j ((aeval (RatFunc.X : RatFunc F)) q) = j 0
      rw [← aeval_algHom_apply j, map_zero]
      exact hq'
    exact RatFunc.transcendental_X ⟨q,hq,hzero⟩
  have htri : Transcendental F t⁻¹ := fun h => htr (by simpa using h.inv)
  have hEq : IntermediateField.adjoin F ({t⁻¹} : Set K) =
      IntermediateField.adjoin F ({t} : Set K) := by
    apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr <;>
      rw [Set.singleton_subset_iff]
    · exact (IntermediateField.adjoin F ({t} : Set K)).inv_mem
        (IntermediateField.subset_adjoin F {t} (Set.mem_singleton t))
    · have hti := (IntermediateField.adjoin F ({t⁻¹} : Set K)).inv_mem
        (IntermediateField.subset_adjoin F {t⁻¹} (Set.mem_singleton t⁻¹))
      simpa using hti
  letI := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  letI := FunctionField.finiteDimensional_of_adjoin_transcendental htri
  letI : Algebra.IsSeparable (IntermediateField.adjoin F ({t⁻¹} : Set K)) K := hEq ▸ ht
  have h₁ := (chart_of_transcendental t htr).2
  have h₂ := (chart_of_transcendental t⁻¹ htri).1
  change Set.Finite {v : Valuation K G | Function.Surjective v ∧ critical t v}
  apply (h₁.union h₂).subset
  rintro v ⟨hv,hb⟩
  by_cases h : v t ≤ 1
  · exact Or.inl ⟨hv,h,hb⟩
  · exact Or.inr ⟨hv, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (lt_of_not_ge h)⟩
