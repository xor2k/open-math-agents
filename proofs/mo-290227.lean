import OMAStatements.S_mo_290227
import Mathlib

open Polynomial OMA.S_mo_290227
open scoped Pointwise

namespace Aux290227

universe u' v'

section general

variable {A : Type u'} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
  {K : Type v'} [Field K] [Algebra A K] [IsFractionRing A K]

theorem ordFrac_of_ord {a : A} (ha : a ≠ 0) {n : ℕ} (hn : Ring.ord A a = n) :
    Ring.ordFrac A (algebraMap A K a) = WithZero.exp (n : ℤ) := by
  rw [Ring.ordFrac_eq_ord A ha, Ring.ordMonoidWithZeroHom_eq_coe A (mem_nonZeroDivisors_iff_ne_zero.2 ha) hn]
  rfl

theorem ord_nat {a : A} (ha : a ≠ 0) : ∃ n : ℕ, Ring.ord A a = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.2 ha))
  exact ⟨n, hn.symm⟩

theorem ord_smul {a : A} (ha : a ≠ 0) (I : Ideal A) :
    Module.length A (A ⧸ (a • I)) = Module.length A (A ⧸ I) + Ring.ord A a :=
  Module.length_eq_add_of_exact (Ideal.mulQuot a I) (Ideal.quotOfMul a I)
    (Ideal.mulQuot_injective I (mem_nonZeroDivisors_iff_ne_zero.2 ha)) (Ideal.quotOfMul_surjective I)
    (Ideal.exact_mulQuot_quotOfMul I)

theorem length_quot {I : Ideal A} (hI : I ≠ ⊥) : Module.length A (A ⧸ I) ≠ ⊤ := by
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have h1 : Ideal.span {d} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hd
  have h2 : Module.length A (A ⧸ I) ≤ Ring.ord A d :=
    Module.length_le_of_surjective (Submodule.factor h1) (Submodule.factor_surjective h1)
  exact ne_top_of_le_ne_top (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.2 hd0)) h2

/-- an element of K which preserves a nonzero ideal of A has order zero -/
theorem ord_unit {I : Ideal A} (hI : I ≠ ⊥) {z : K} (hz : z ≠ 0) (h1 : ∀ x ∈ I, ∃ y ∈ I, algebraMap A K y = z * algebraMap A K x)
    (h2 : ∀ x ∈ I, ∃ y ∈ I, algebraMap A K x = z * algebraMap A K y) : Ring.ordFrac A z = WithZero.exp (0 : ℤ) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hinj := IsFractionRing.injective A K
  have hbK : algebraMap A K b ≠ 0 := fun h => hb0 (hinj (h.trans (map_zero _).symm))
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hz
  have hI' : a • I = b • I := by
    apply le_antisymm
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.1 hw
      obtain ⟨y, hy, hxy⟩ := h1 x hx
      refine Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.2 ⟨y, hy, hinj ?_⟩
      rw [smul_eq_mul, smul_eq_mul, map_mul, map_mul, hxy]
      field_simp
    · intro w hw
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.1 hw
      obtain ⟨y, hy, hxy⟩ := h2 x hx
      refine Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.2 ⟨y, hy, hinj ?_⟩
      rw [smul_eq_mul, smul_eq_mul, map_mul, map_mul, hxy]
      field_simp
  have h3 := ord_smul ha0 I
  rw [hI', ord_smul hb0 I] at h3
  obtain ⟨n, hn⟩ := ord_nat ha0
  obtain ⟨m, hm⟩ := ord_nat hb0
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.1 (length_quot hI)
  have h4 : Ring.ord A b = Ring.ord A a := by
    rw [← hl, hn, hm] at h3
    have h5 : l + m = l + n := by exact_mod_cast h3
    rw [hn, hm, Nat.add_left_cancel h5]
  rw [map_div₀, ordFrac_of_ord ha0 hn, ordFrac_of_ord hb0 (h4.trans hn), div_self WithZero.exp_ne_zero]
  rfl

theorem unit_of_ord {a : A} (ha : a ≠ 0) (h : Ring.ordFrac A (algebraMap A K a) = WithZero.exp (0 : ℤ)) : IsUnit a := by
  obtain ⟨n, hn⟩ := ord_nat ha
  rw [ordFrac_of_ord ha hn] at h
  have h1 : (n : ℤ) = 0 := WithZero.exp_injective h
  have h2 : n = 0 := by exact_mod_cast h1
  subst h2
  rw [Ring.ord, Nat.cast_zero, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff] at hn
  exact Ideal.span_singleton_eq_top.1 hn

theorem dvr_exact [IsDiscreteValuationRing A] : ExactAtFunctionField A K := by
  intro x hx h
  rcases ValuationRing.isInteger_or_isInteger A x with ⟨a, ha⟩ | ⟨a, ha⟩
  · have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx (by rw [← ha, map_zero])
    exact ⟨(unit_of_ord (K := K) ha0 (by rw [ha, h])).unit, ha⟩
  · have ha0 : a ≠ 0 := by
      rintro rfl
      exact inv_ne_zero hx (by rw [← ha, map_zero])
    have hu := unit_of_ord (K := K) ha0 (by rw [ha, map_inv₀, h]; exact inv_one)
    refine ⟨hu.unit⁻¹, ?_⟩
    have h1 : algebraMap A K ↑hu.unit⁻¹ * algebraMap A K a = 1 := by
      rw [← map_mul, hu.val_inv_mul, map_one]
    rw [ha] at h1
    exact (eq_of_mul_inv_eq_one h1)

theorem exp_zpow (a n : ℤ) : (WithZero.exp a) ^ n = WithZero.exp (n * a) := by
  rw [← smul_eq_mul, WithZero.exp_zsmul]

theorem dvr_surj [IsDiscreteValuationRing A] (n : ℤ) : InImage A K n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have h1 : Ring.ord A π = (1 : ℕ) := by
    rw [Ring.ord, ← hπ.maximalIdeal_eq, Nat.cast_one, Module.length_eq_one_iff]
    exact isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal A).out
  have h0 : algebraMap A K π ≠ 0 := fun h => hπ.ne_zero (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  refine ⟨algebraMap A K π ^ n, zpow_ne_zero _ h0, ?_⟩
  rw [map_zpow₀, ordFrac_of_ord hπ.ne_zero h1, exp_zpow, Nat.cast_one, mul_one]

/-- the conductor of A[x] -/
def cond (A : Type u') [CommRing A] {K : Type v'} [Field K] [Algebra A K] (S : Subalgebra A K) : Ideal A where
  carrier := {d | ∀ z ∈ S, ∃ w : A, algebraMap A K w = algebraMap A K d * z}
  add_mem' := by
    intro a b ha hb z hz
    obtain ⟨w, hw⟩ := ha z hz
    obtain ⟨w', hw'⟩ := hb z hz
    exact ⟨w + w', by rw [map_add, map_add, hw, hw', add_mul]⟩
  zero_mem' := fun z _ => ⟨0, by simp⟩
  smul_mem' := by
    intro c a ha z hz
    obtain ⟨w, hw⟩ := ha z hz
    exact ⟨c * w, by rw [smul_eq_mul, map_mul, map_mul, hw, mul_assoc]⟩

theorem cond_mul {S : Subalgebra A K} {z : K} (hz : z ∈ S) {x : A} (hx : x ∈ cond A S) :
    ∃ y ∈ cond A S, algebraMap A K y = z * algebraMap A K x := by
  obtain ⟨w, hw⟩ := hx z hz
  refine ⟨w, fun t ht => ?_, by rw [hw, mul_comm]⟩
  obtain ⟨w', hw'⟩ := hx (z * t) (S.mul_mem hz ht)
  exact ⟨w', by rw [hw', hw, mul_assoc]⟩

theorem dvr_of_exact [IsLocalRing A] (hA : ¬ IsField A) [Infinite (IsLocalRing.ResidueField A)] (H : ExactAtFunctionField A K) :
    IsDiscreteValuationRing A := by
  have hic : IsIntegrallyClosed A := by
    rw [isIntegrallyClosed_iff K]
    rintro x ⟨P, hP, hPx⟩
    have hPx' : aeval x P = 0 := hPx
    -- a translate x - c with P(c) a unit
    obtain ⟨c, hc⟩ : ∃ c : A, IsUnit (P.eval c) := by
      by_contra hcon
      push Not at hcon
      have h1 : P.map (IsLocalRing.residue A) = 0 := by
        apply Polynomial.funext
        intro r
        obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
        rw [eval_map, eval₂_at_apply, eval_zero, IsLocalRing.residue_eq_zero_iff]
        exact hcon c
      exact (hP.map (IsLocalRing.residue A)).ne_zero h1
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := c)
    have h1 := congrArg (aeval x) hQ
    rw [map_sub, hPx', aeval_C, map_mul, map_sub, aeval_X, aeval_C, zero_sub] at h1
    obtain ⟨e, he⟩ := hc
    have hinj := IsFractionRing.injective A K
    have he0 : algebraMap A K (P.eval c) ≠ 0 := by
      rw [← he]
      exact fun h => e.ne_zero (hinj (h.trans (map_zero _).symm))
    have hz0 : x - algebraMap A K c ≠ 0 := by
      intro h
      rw [h, zero_mul, neg_eq_zero] at h1
      exact he0 h1
    let S := Algebra.adjoin A {x}
    have hxS : x ∈ S := Algebra.subset_adjoin rfl
    have hzS : x - algebraMap A K c ∈ S := S.sub_mem hxS (S.algebraMap_mem c)
    have hzS' : (x - algebraMap A K c)⁻¹ ∈ S := by
      have h2 : (x - algebraMap A K c)⁻¹ = algebraMap A K (-(↑e⁻¹ : A)) * aeval x Q := by
        have h3 : algebraMap A K (↑e⁻¹ : A) * algebraMap A K (P.eval c) = 1 := by
          rw [← he, ← map_mul, e.inv_mul, map_one]
        apply inv_eq_of_mul_eq_one_right
        rw [map_neg]
        linear_combination h3 + algebraMap A K (↑e⁻¹ : A) * h1
      rw [h2]
      exact S.mul_mem (S.algebraMap_mem _) (aeval_mem_adjoin_singleton A x)
    have hI : cond A S ≠ ⊥ := by
      have hfg : (Subalgebra.toSubmodule S).FG := IsIntegral.fg_adjoin_singleton ⟨P, hP, hPx⟩
      obtain ⟨d, hd, hd'⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors A) hfg
      intro hbot
      have : d ∈ cond A S := by
        intro z hz
        obtain ⟨w, hw⟩ := hd' z hz
        exact ⟨w, by rw [hw, Algebra.smul_def]⟩
      rw [hbot] at this
      exact nonZeroDivisors.ne_zero hd this
    obtain ⟨w, hw⟩ := H _ hz0 (ord_unit hI hz0 (fun y hy => cond_mul hzS hy) (fun y hy => by
      obtain ⟨t, ht, ht'⟩ := cond_mul hzS' hy
      exact ⟨t, ht, by rw [ht', mul_inv_cancel_left₀ hz0]⟩))
    exact ⟨w + c, by rw [map_add, hw, sub_add_cancel]⟩
  have hpr : ∀ P : Ideal A, P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal A := fun P h0 hP =>
    IsLocalRing.eq_maximalIdeal (Ring.krullDimLE_one_iff_of_noZeroDivisors.1 inferInstance P h0 hP)
  have htf := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 3 0 rfl rfl
  have hpir : IsPrincipalIdealRing A := htf.1 ⟨hic, hpr⟩
  exact { not_a_field' := fun h => hA (IsLocalRing.isField_iff_maximalIdeal_eq.2 h) }

end general

/-! The local ring of the real curve u^2 + v^2 = 0 at the origin: fractions p/q of complex polynomials with q(0) = 1 and
p(0) real. -/

noncomputable abbrev io : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)

theorem io_inj : Function.Injective io := IsFractionRing.injective _ _

theorem io_ne {p : ℂ[X]} (h : p ≠ 0) : io p ≠ 0 := fun h1 => h (io_inj (h1.trans (map_zero _).symm))

theorem ne_of_eval {p : ℂ[X]} (h : p.eval 0 ≠ 0) : p ≠ 0 := by
  rintro rfl
  simp at h

noncomputable def RA : Subalgebra ℝ (RatFunc ℂ) where
  carrier := {h | ∃ p q : ℂ[X], q.eval 0 = 1 ∧ (p.eval 0).im = 0 ∧ h * io q = io p}
  mul_mem' := by
    rintro x y ⟨p, q, hq, hp, h⟩ ⟨p', q', hq', hp', h'⟩
    refine ⟨p * p', q * q', by rw [eval_mul, hq, hq', one_mul], by rw [eval_mul, Complex.mul_im, hp, hp']; ring, ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  add_mem' := by
    rintro x y ⟨p, q, hq, hp, h⟩ ⟨p', q', hq', hp', h'⟩
    refine ⟨p * q' + p' * q, q * q', by rw [eval_mul, hq, hq', one_mul], by
      rw [eval_add, eval_mul, eval_mul, hq, hq', mul_one, mul_one, Complex.add_im, hp, hp', add_zero], ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
    ring
  algebraMap_mem' r := by
    refine ⟨C (r : ℂ), 1, by simp, by simp, ?_⟩
    rw [map_one, mul_one, IsScalarTower.algebraMap_apply ℝ ℂ[X] (RatFunc ℂ)]
    rfl

noncomputable instance : Field (RatFunc ℂ) := inferInstance

noncomputable def mk (p q : ℂ[X]) (hq : q.eval 0 = 1) (hp : (p.eval 0).im = 0) : RA :=
  ⟨io p / io q, p, q, hq, hp, div_mul_cancel₀ _ (io_ne (ne_of_eval (by rw [hq]; exact one_ne_zero)))⟩

theorem mk_mul (p q : ℂ[X]) (hq : q.eval 0 = 1) (hp : (p.eval 0).im = 0) : (mk p q hq hp : RatFunc ℂ) * io q = io p :=
  div_mul_cancel₀ _ (io_ne (ne_of_eval (by rw [hq]; exact one_ne_zero)))

theorem RA_unit (a : RA) (p q : ℂ[X]) (hq : q.eval 0 = 1) (hp : (p.eval 0).im = 0) (hp0 : p.eval 0 ≠ 0)
    (h : (a : RatFunc ℂ) * io q = io p) : IsUnit a := by
  have hr : p.eval 0 = ((p.eval 0).re : ℂ) := Complex.ext (by simp) (by simp [hp])
  let c : ℂ := (p.eval 0)⁻¹
  have hc : c.im = 0 := by
    change ((p.eval 0)⁻¹).im = 0
    rw [hr, ← Complex.ofReal_inv, Complex.ofReal_im]
  let b : RA := mk (C c * q) (C c * p) (by rw [eval_mul, eval_C]; exact inv_mul_cancel₀ hp0)
    (by rw [eval_mul, eval_C, hq, mul_one]; exact hc)
  refine IsUnit.of_mul_eq_one b (Subtype.ext ?_)
  have h1 : (b : RatFunc ℂ) * io (C c * p) = io (C c * q) := mk_mul _ _ _ _
  have hC : io (C c) ≠ 0 := io_ne (C_ne_zero.2 (inv_ne_zero hp0))
  have hpn := io_ne (ne_of_eval hp0)
  rw [map_mul, map_mul] at h1
  apply mul_right_cancel₀ (mul_ne_zero hC hpn)
  change (a : RatFunc ℂ) * b * _ = 1 * _
  rw [mul_assoc, h1, one_mul, mul_left_comm, h]

noncomputable instance RA_local : IsLocalRing RA := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  rintro ⟨a, p, q, hq, hp, h⟩
  by_cases hp0 : p.eval 0 = 0
  · right
    refine RA_unit _ (q - p) q hq (by rw [eval_sub, hq, hp0]; simp) (by rw [eval_sub, hq, hp0]; simp) ?_
    change (1 - a) * io q = _
    rw [map_sub, ← h]
    ring
  · left
    exact RA_unit _ p q hq hp hp0 h

theorem mem_max (a : RA) (p q : ℂ[X]) (hq : q.eval 0 = 1) (h : (a : RatFunc ℂ) * io q = io p) :
    a ∈ IsLocalRing.maximalIdeal RA ↔ p.eval 0 = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hu
    by_contra hp0
    apply hu
    obtain ⟨p', q', hq', hp', h'⟩ := a.2
    have h2 : p * q' = p' * q := by
      apply io_inj
      rw [map_mul, map_mul, ← h, ← h']
      ring
    have h3 := congrArg (eval 0) h2
    rw [eval_mul, eval_mul, hq, hq', mul_one, mul_one] at h3
    exact RA_unit a p q hq (h3 ▸ hp') hp0 h
  · intro hp0 hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    obtain ⟨p', q', hq', hp', h'⟩ := b.2
    have hb' : (a : RatFunc ℂ) * b = 1 := congrArg Subtype.val hb
    have h2 : q * q' = p * p' := by
      apply io_inj
      rw [map_mul, map_mul, ← h, ← h']
      linear_combination -(io q * io q') * hb'
    have h3 := congrArg (eval 0) h2
    rw [eval_mul, eval_mul, hq, hq', hp0, zero_mul, mul_one] at h3
    exact one_ne_zero h3

/-- the coordinate x of the normalization -/
noncomputable def xA : RA := mk X 1 (by simp) (by simp)

noncomputable def yA : RA := mk (C Complex.I * X) 1 (by simp) (by simp)

theorem xA_val : (xA : RatFunc ℂ) = io X := by
  change io X / io 1 = _
  rw [map_one, div_one]

theorem yA_val : (yA : RatFunc ℂ) = io (C Complex.I) * io X := by
  change io (C Complex.I * X) / io 1 = _
  rw [map_one, div_one, map_mul]

theorem xA_ne : xA ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  rw [xA_val] at this
  exact io_ne X_ne_zero this

theorem factor {p : ℂ[X]} (hp : p ≠ 0) : ∃ (n : ℕ) (p' : ℂ[X]), p = X ^ n * p' ∧ p'.eval 0 ≠ 0 := by
  obtain ⟨q, hq, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, q, by simpa using hq, fun h => hd (dvd_iff_isRoot.2 h)⟩

theorem adjoin_pol (s : ℂ[X]) : ∀ h : ((X * s).eval 0).im = 0,
    mk (X * s) 1 (by simp) h ∈ Algebra.adjoin ℝ ({xA, yA} : Set RA) := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq =>
    intro h
    have h1 := hp (by simp)
    have h2 := hq (by simp)
    have : mk (X * (p + q)) 1 (by simp) h = mk (X * p) 1 (by simp) (by simp) + mk (X * q) 1 (by simp) (by simp) := by
      apply Subtype.ext
      change io _ / io 1 = io _ / io 1 + io _ / io 1
      rw [mul_add, map_add, add_div]
    rw [this]
    exact Subalgebra.add_mem _ h1 h2
  | monomial n c =>
    intro h
    have : mk (X * monomial n c) 1 (by simp) h = xA ^ n * (algebraMap ℝ RA c.re * xA + algebraMap ℝ RA c.im * yA) := by
      apply Subtype.ext
      have hr : ∀ r : ℝ, ((algebraMap ℝ RA r : RA) : RatFunc ℂ) = io (C (r : ℂ)) := by
        intro r
        change algebraMap ℝ (RatFunc ℂ) r = _
        rw [IsScalarTower.algebraMap_apply ℝ ℂ[X] (RatFunc ℂ)]
        rfl
      change io (X * monomial n c) / io 1 = (xA : RatFunc ℂ) ^ n * (((algebraMap ℝ RA c.re : RA) : RatFunc ℂ) * xA +
        ((algebraMap ℝ RA c.im : RA) : RatFunc ℂ) * yA)
      rw [hr, hr, xA_val, yA_val, map_one, div_one, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul]
      congr 1
      rw [← C_mul_X_pow_eq_monomial]
      have hc : C c = C (c.re : ℂ) + C (c.im : ℂ) * C Complex.I := by
        rw [← C_mul, ← C_add, Complex.re_add_im]
      rw [hc]
      ring
    rw [this]
    have hx : xA ∈ Algebra.adjoin ℝ ({xA, yA} : Set RA) := Algebra.subset_adjoin (by simp)
    have hy : yA ∈ Algebra.adjoin ℝ ({xA, yA} : Set RA) := Algebra.subset_adjoin (by simp)
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx _) (Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hx) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hy))

theorem adjoin_all (p : ℂ[X]) (h : (p.eval 0).im = 0) : mk p 1 (by simp) h ∈ Algebra.adjoin ℝ ({xA, yA} : Set RA) := by
  have h1 : mk p 1 (by simp) h = mk (X * p.divX) 1 (by simp) (by simp) + algebraMap ℝ RA (p.eval 0).re := by
    apply Subtype.ext
    change io p / io 1 = io (X * p.divX) / io 1 + algebraMap ℝ (RatFunc ℂ) _
    rw [IsScalarTower.algebraMap_apply ℝ ℂ[X] (RatFunc ℂ), map_one, div_one, div_one]
    change io p = io (X * p.divX) + io (C ((p.eval 0).re : ℂ))
    rw [← map_add]
    congr 1
    conv_lhs => rw [← X_mul_divX_add p]
    congr 2
    rw [coeff_zero_eq_eval_zero]
    exact Complex.ext (by simp) (by simp [h])
  rw [h1]
  exact Subalgebra.add_mem _ (adjoin_pol _ _) (Subalgebra.algebraMap_mem _ _)

instance RA_ess : Algebra.EssFiniteType ℝ RA := by
  classical
  rw [Algebra.essFiniteType_iff]
  refine ⟨{xA, yA}, ?_⟩
  rintro ⟨a, p, q, hq, hp, h⟩
  have hq1 : (q.eval 0).im = 0 := by rw [hq]; simp
  have hv : ∀ (s : ℂ[X]) (hs : (s.eval 0).im = 0), (mk s 1 (by simp) hs : RatFunc ℂ) = io s := by
    intro s hs
    change io s / io 1 = _
    rw [map_one, div_one]
  rw [Finset.coe_insert, Finset.coe_singleton]
  refine ⟨mk q 1 (by simp) hq1, adjoin_all q hq1, RA_unit _ q 1 (by simp) hq1 (by rw [hq]; exact one_ne_zero)
    (mk_mul _ _ _ _), ?_⟩
  have : (⟨a, p, q, hq, hp, h⟩ : RA) * mk q 1 (by simp) hq1 = mk p 1 (by simp) hp := by
    apply Subtype.ext
    change a * (mk q 1 (by simp) hq1 : RatFunc ℂ) = _
    rw [hv, hv, h]
  rw [this]
  exact adjoin_all p hp

instance RA_noeth : IsNoetherianRing RA := Algebra.EssFiniteType.isNoetherianRing ℝ RA

instance RA_dim : Ring.KrullDimLE 1 RA := by
  rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
  intro P hP0 hP
  have hmax : IsLocalRing.maximalIdeal RA ≤ P := by
    obtain ⟨⟨h0, p0, q0, hq0, hp0, he0⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have hp0n : p0 ≠ 0 := by
      rintro rfl
      apply hne
      apply Subtype.ext
      rw [map_zero] at he0
      exact (mul_eq_zero.1 he0).resolve_right (io_ne (ne_of_eval (by rw [hq0]; exact one_ne_zero)))
    obtain ⟨n, p', hp', hp'0⟩ := factor hp0n
    let c := (p'.eval 0)⁻¹
    let w : RA := mk (C c * X * q0) (C c * p') (by rw [eval_mul, eval_C]; exact inv_mul_cancel₀ hp'0) (by simp)
    have hx : xA ^ (n + 1) ∈ P := by
      have h1 : xA ^ (n + 1) = w * ⟨h0, p0, q0, hq0, hp0, he0⟩ := by
        apply Subtype.ext
        change (xA : RatFunc ℂ) ^ (n + 1) = (w : RatFunc ℂ) * h0
        have h2 : (w : RatFunc ℂ) * io (C c * p') = io (C c * X * q0) := mk_mul _ _ _ _
        have hC : io (C c) ≠ 0 := io_ne (C_ne_zero.2 (inv_ne_zero hp'0))
        have hpn := io_ne (ne_of_eval hp'0)
        have hqn : io q0 ≠ 0 := io_ne (ne_of_eval (by rw [hq0]; exact one_ne_zero))
        rw [hp', map_mul, map_pow] at he0
        rw [map_mul, map_mul, map_mul] at h2
        rw [xA_val]
        apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hC hpn) hqn)
        linear_combination (-(h0 * io q0)) * h2 - (io (C c) * io X * io q0) * he0
      rw [h1]
      exact P.mul_mem_left _ hmem
    have hxP : xA ∈ P := hP.mem_of_pow_mem _ hx
    intro a ha
    obtain ⟨p, q, hq, hp, h⟩ := a.2
    have hpz := (mem_max a p q hq h).1 ha
    obtain ⟨s, rfl⟩ := (X_dvd_iff.2 ((coeff_zero_eq_eval_zero p).trans hpz) : X ∣ p)
    apply hP.mem_of_pow_mem 2
    have h1 : a ^ 2 = mk (X * s ^ 2) (q ^ 2) (by simp [hq]) (by simp) * xA := by
      apply Subtype.ext
      change (a : RatFunc ℂ) ^ 2 = (mk (X * s ^ 2) (q ^ 2) (by simp [hq]) (by simp) : RatFunc ℂ) * xA
      have h2 := mk_mul (X * s ^ 2) (q ^ 2) (by simp [hq]) (by simp)
      have hqn : io q ≠ 0 := io_ne (ne_of_eval (by rw [hq]; exact one_ne_zero))
      rw [xA_val]
      apply mul_right_cancel₀ (pow_ne_zero 2 hqn)
      rw [map_mul, map_pow, map_pow] at h2
      rw [map_mul] at h
      linear_combination ((a : RatFunc ℂ) * io q + io X * io s) * h - io X * h2
    rw [h1]
    exact P.mul_mem_left _ hxP
  rw [← IsLocalRing.eq_maximalIdeal (I := IsLocalRing.maximalIdeal RA) (IsLocalRing.maximalIdeal.isMaximal RA)] at hmax
  have h2 : P = IsLocalRing.maximalIdeal RA := le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) hmax
  rw [h2]
  exact IsLocalRing.maximalIdeal.isMaximal RA

instance RA_frac : IsFractionRing RA (RatFunc ℂ) := by
  haveI : FaithfulSMul RA (RatFunc ℂ) := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  apply IsFractionRing.of_field
  intro z
  refine ⟨mk (X * z.num) 1 (by simp) (by simp), mk (X * z.denom) 1 (by simp) (by simp), ?_⟩
  change z = (io _ / io 1) / (io _ / io 1)
  rw [map_one, div_one, div_one, map_mul, map_mul, mul_div_mul_left _ _ (io_ne X_ne_zero)]
  exact z.num_div_denom.symm

theorem max_ne : IsLocalRing.maximalIdeal RA ≠ ⊥ := by
  intro h
  have h1 : xA ∈ IsLocalRing.maximalIdeal RA := (mem_max xA X 1 (by simp) (mk_mul _ _ _ _)).2 (by simp)
  rw [h] at h1
  exact xA_ne h1

/-- multiplication by a fraction with nonzero values at 0 preserves the maximal ideal -/
theorem pres (p q : ℂ[X]) (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0) (x : RA) (hx : x ∈ IsLocalRing.maximalIdeal RA) :
    ∃ y ∈ IsLocalRing.maximalIdeal RA, algebraMap RA (RatFunc ℂ) y = io p / io q * algebraMap RA (RatFunc ℂ) x := by
  obtain ⟨p', q', hq', hp', h⟩ := x.2
  have hpz := (mem_max x p' q' hq' h).1 hx
  let c := (q.eval 0)⁻¹
  have h1 : (C c * q * q').eval 0 = 1 := by
    rw [eval_mul, eval_mul, eval_C, hq', mul_one]
    exact inv_mul_cancel₀ hq
  have h2 : (C c * p * p').eval 0 = 0 := by rw [eval_mul, hpz, mul_zero]
  refine ⟨mk (C c * p * p') (C c * q * q') h1 (by rw [h2]; simp), (mem_max _ _ _ h1 (mk_mul _ _ _ _)).2 h2, ?_⟩
  change io _ / io _ = _ * (x : RatFunc ℂ)
  have hC : io (C c) ≠ 0 := io_ne (C_ne_zero.2 (inv_ne_zero hq))
  have hqn := io_ne (ne_of_eval hq)
  have hqn' : io q' ≠ 0 := io_ne (ne_of_eval (by rw [hq']; exact one_ne_zero))
  rw [map_mul, map_mul, map_mul, map_mul, ← h]
  field_simp

theorem ord_u (p q : ℂ[X]) (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0) :
    Ring.ordFrac RA (io p / io q) = WithZero.exp (0 : ℤ) := by
  have hpn := io_ne (ne_of_eval hp)
  have hqn := io_ne (ne_of_eval hq)
  refine ord_unit max_ne (div_ne_zero hpn hqn) (pres p q hp hq) (fun x hx => ?_)
  obtain ⟨y, hy, h⟩ := pres q p hq hp x hx
  refine ⟨y, hy, ?_⟩
  rw [h]
  field_simp

theorem ord_x : Ring.ord RA xA = (2 : ℕ) := by
  let M := IsLocalRing.maximalIdeal RA
  have hM : Module.length RA (RA ⧸ M) = 1 :=
    Module.length_eq_one_iff.2 (isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal RA).out)
  have hxM : xA ∈ M := (mem_max xA X 1 (by simp) (mk_mul _ _ _ _)).2 (by simp)
  have hle : Ideal.span {xA} ≤ M := (Ideal.span_singleton_le_iff_mem M).2 hxM
  have hdec : ∀ a ∈ M, ∃ (p q : ℂ[X]) (hq : q.eval 0 = 1), (a : RatFunc ℂ) * io q = io (X * p) := by
    intro a ha
    obtain ⟨p, q, hq, hp, h⟩ := a.2
    have hpz := (mem_max a p q hq h).1 ha
    obtain ⟨s, rfl⟩ := (X_dvd_iff.2 ((coeff_zero_eq_eval_zero p).trans hpz) : X ∣ p)
    exact ⟨s, q, hq, h⟩
  have hf : M ≤ Submodule.comap (LinearMap.mul RA RA yA) (Ideal.span {xA}) := by
    intro a ha
    obtain ⟨p, q, hq, h⟩ := hdec a ha
    rw [Submodule.mem_comap]
    refine Ideal.mem_span_singleton.2 ⟨mk (C Complex.I * (X * p)) q hq (by simp), Subtype.ext ?_⟩
    change (yA : RatFunc ℂ) * a = xA * (mk (C Complex.I * (X * p)) q hq (by simp) : RatFunc ℂ)
    have h2 := mk_mul (C Complex.I * (X * p)) q hq (by simp)
    apply mul_right_cancel₀ (io_ne (ne_of_eval (by rw [hq]; exact one_ne_zero)) : io q ≠ 0)
    rw [map_mul] at h2
    rw [xA_val, yA_val]
    linear_combination (io (C Complex.I) * io X) * h - io X * h2
  have hlen := Module.length_eq_add_of_exact (Submodule.mapQ M (Ideal.span {xA}) (LinearMap.mul RA RA yA) hf)
    (Submodule.factor hle) ?_ (Submodule.factor_surjective hle) ?_
  · rw [Ring.ord, hlen, hM]
    rfl
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ m
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 hm
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hb' : (yA : RatFunc ℂ) * a = xA * b := congrArg Subtype.val hb
    rw [xA_val, yA_val] at hb'
    have hb2 : io (C Complex.I) * (a : RatFunc ℂ) = b :=
      mul_left_cancel₀ (io_ne X_ne_zero) (by linear_combination hb')
    obtain ⟨p, q, hq, hp, h⟩ := a.2
    obtain ⟨p', q', hq', hp', h'⟩ := b.2
    have h2 : C Complex.I * p * q' = p' * q := by
      apply io_inj
      rw [map_mul, map_mul, map_mul, ← h, ← h', ← hb2]
      ring
    have h3 := congrArg (eval 0) h2
    rw [eval_mul, eval_mul, eval_mul, eval_C, hq, hq', mul_one, mul_one] at h3
    refine (mem_max a p q hq h).2 (Complex.ext ?_ hp)
    have h4 := congrArg Complex.im h3
    rw [hp'] at h4
    simpa using h4
  · intro m
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ m
    constructor
    · intro hm
      have ha : a ∈ M := (Submodule.Quotient.mk_eq_zero M).1 hm
      obtain ⟨p, q, hq, h⟩ := hdec a ha
      let β : ℝ := (p.eval 0).im
      let b : RA := mk (p - C (β : ℂ) * C Complex.I * q) q hq (by simp [hq, β])
      refine ⟨Submodule.Quotient.mk (algebraMap ℝ RA β), ?_⟩
      rw [Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine Ideal.mem_span_singleton.2 ⟨-b, Subtype.ext ?_⟩
      have hr : ((algebraMap ℝ RA β : RA) : RatFunc ℂ) = io (C (β : ℂ)) := by
        change algebraMap ℝ (RatFunc ℂ) β = _
        rw [IsScalarTower.algebraMap_apply ℝ ℂ[X] (RatFunc ℂ)]
        rfl
      change (yA : RatFunc ℂ) * ((algebraMap ℝ RA β : RA) : RatFunc ℂ) - a = xA * (-(b : RatFunc ℂ))
      have h2 : (b : RatFunc ℂ) * io q = _ := mk_mul _ _ _ _
      rw [xA_val, yA_val, hr]
      apply mul_right_cancel₀ (io_ne (ne_of_eval (by rw [hq]; exact one_ne_zero)) : io q ≠ 0)
      rw [map_sub, map_mul, map_mul] at h2
      rw [map_mul] at h
      linear_combination -h + io X * h2
    · rintro ⟨m, hm⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ m
      rw [← hm, Submodule.mkQ_apply, Submodule.mapQ_apply]
      refine (Submodule.Quotient.mk_eq_zero M).2 ?_
      have hyM : yA ∈ M := (mem_max yA _ 1 (by simp) (mk_mul _ _ _ _)).2 (by simp)
      exact M.mul_mem_right c hyM

theorem RA_image (n : ℤ) : InImage RA (RatFunc ℂ) n ↔ Even n := by
  have hx : Ring.ordFrac RA (io X) = WithZero.exp (2 : ℤ) := by
    have := ordFrac_of_ord (K := RatFunc ℂ) xA_ne ord_x
    rw [← xA_val]
    exact this
  constructor
  · rintro ⟨x, hx0, h⟩
    have hn : x.num ≠ 0 := by simpa using hx0
    obtain ⟨k, p', hp, hp0⟩ := factor hn
    obtain ⟨l, q', hq, hq0⟩ := factor x.denom_ne_zero
    have hxe : x = io X ^ k / io X ^ l * (io p' / io q') := by
      conv_lhs => rw [← x.num_div_denom, hp, hq]
      rw [map_mul, map_mul, map_pow, map_pow, mul_div_mul_comm]
    rw [hxe, map_mul, ord_u p' q' hp0 hq0, map_div₀, map_pow, map_pow, hx, WithZero.exp_zero, mul_one, ← zpow_natCast,
      ← zpow_natCast, exp_zpow, exp_zpow, ← WithZero.exp_sub] at h
    have h1 := WithZero.exp_injective h
    exact ⟨k - l, by omega⟩
  · rintro ⟨k, rfl⟩
    refine ⟨io X ^ k, zpow_ne_zero _ (io_ne X_ne_zero), ?_⟩
    rw [map_zpow₀, hx, exp_zpow, mul_two]

end Aux290227

open Aux290227 in
theorem OMA.solution : type_of% @OMA.S_mo_290227.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ _ _ _ K _ _ _ hA
    exact ⟨fun _ => ⟨dvr_exact, dvr_surj⟩, fun _ H => dvr_of_exact hA H⟩
  · refine ⟨RA, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, RatFunc ℂ,
      inferInstance, inferInstance, inferInstance, ?_, inferInstance, RA_image⟩
    exact fun h => max_ne (IsLocalRing.isField_iff_maximalIdeal_eq.1 h)
