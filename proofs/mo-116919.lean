import OMAStatements.S_mo_116919

open OMA.S_mo_116919

namespace Mo116919

open Polynomial UniformSpace

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Q := ℚ_[2]
abbrev P := Polynomial Q
abbrev R := RatFunc Q

noncomputable def v : AbsoluteValue Q ℝ where
  toFun := norm
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le

noncomputable def g : AbsoluteValue P ℝ :=
  (Polynomial.gaussNorm_isAbsoluteValue (v := v)
    IsUltrametricDist.norm_add_le_max zero_lt_one).toAbsoluteValue

lemma g_eq (f : P) : g f = f.gaussNorm v 1 := rfl

lemma g_add (f h : P) : g (f + h) ≤ max (g f) (g h) :=
  Polynomial.isNonarchimedean_gaussNorm v IsUltrametricDist.norm_add_le_max zero_le_one f h

lemma g_coeff (f : P) (i : ℕ) : ‖f.coeff i‖ ≤ g f := by
  simpa [g_eq, v] using Polynomial.le_gaussNorm v f zero_le_one i

lemma g_exists (f : P) : ∃ i, g f = ‖f.coeff i‖ := by
  simpa [g_eq, v] using Polynomial.exists_eq_gaussNorm v 1 f

noncomputable def j : P →+* R := algebraMap P R

noncomputable def gm : P →*₀ ℝ := g.toMonoidWithZeroHom

open scoped nonZeroDivisors in
noncomputable def w : R →*₀ ℝ :=
  RatFunc.liftMonoidWithZeroHom gm (by
    intro x hx
    simpa [mem_nonZeroDivisors_iff_ne_zero, gm, AbsoluteValue.ne_zero_iff] using hx)

lemma w_div (f h : P) : w (j f / j h) = g f / g h := by
  exact RatFunc.liftMonoidWithZeroHom_apply_div _ _ _ _

lemma w_poly (f : P) : w (j f) = g f := by
  simpa only [map_one, div_one] using w_div f 1

lemma w_nonneg (x : R) : 0 ≤ w x := by
  induction x using RatFunc.induction_on with
  | f a b hb => rw [show w (algebraMap P R a / algebraMap P R b) = _ from w_div a b]
                exact div_nonneg (g.nonneg _) (g.nonneg _)

set_option maxRecDepth 4096 in
lemma w_add (x y : R) : w (x + y) ≤ max (w x) (w y) := by
  induction x using RatFunc.induction_on with
  | f a b hb =>
    induction y using RatFunc.induction_on with
    | f c d hd =>
      change w (j a / j b + j c / j d) ≤ max (w (j a / j b)) (w (j c / j d))
      have hb' : j b ≠ 0 := RatFunc.algebraMap_ne_zero hb
      have hd' : j d ≠ 0 := RatFunc.algebraMap_ne_zero hd
      rw [div_add_div _ _ hb' hd',
        ← map_mul, ← map_mul, ← map_mul, ← map_add, w_div, w_div, w_div]
      have hp := mul_pos (g.pos hb) (g.pos hd)
      rw [div_le_iff₀ (by simpa only [map_mul] using hp), map_mul,
        max_mul_of_nonneg _ _ hp.le]
      have h₁ : g a / g b * (g b * g d) = g a * g d := by
        field_simp [(g.pos hb).ne']
      have h₂ : g c / g d * (g b * g d) = g b * g c := by
        field_simp [(g.pos hd).ne']
        <;> ring
      rw [h₁, h₂, ← map_mul, ← map_mul]
      exact g_add _ _

noncomputable def av : AbsoluteValue R ℝ where
  toFun := w
  nonneg' := w_nonneg
  map_mul' := map_mul w
  eq_zero' x := by
    constructor
    · intro h
      by_contra hn
      have hh := map_mul w x x⁻¹
      rw [mul_inv_cancel₀ hn, map_one, h, zero_mul] at hh
      exact one_ne_zero hh
    · rintro rfl
      exact map_zero w
  add_le' x y := (w_add x y).trans
    (max_le_add_of_nonneg (w_nonneg x) (w_nonneg y))

abbrev A := WithAbs av
abbrev K := Completion A

noncomputable def ja : P →+* A := (WithAbs.equiv av).symm.toRingHom.comp j
noncomputable def ca : A →+* K := Completion.coeRingHom
noncomputable def jk : P →+* K := ca.comp ja

lemma norm_ja (f : P) : ‖ja f‖ = g f := by
  change ‖WithAbs.toAbs av (j f)‖ = _
  rw [WithAbs.norm_toAbs_eq]
  exact w_poly f

lemma norm_jk (f : P) : ‖jk f‖ = g f := by
  change ‖((ja f : A) : K)‖ = _
  rw [Completion.norm_coe, norm_ja]

instance : IsUltrametricDist A := by
  constructor
  intro x y z
  simp only [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs]
  have h : (x - z).ofAbs = (x - y).ofAbs + (y - z).ofAbs := by
    change (WithAbs.equiv av) (x - z) = (WithAbs.equiv av) (x-y) + (WithAbs.equiv av) (y-z)
    rw [← map_add]
    congr 1
    abel
  rw [h]
  exact w_add _ _

instance : IsUltrametricDist K :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (by
    intro x y
    refine Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro a b
    simpa only [← Completion.coe_add, Completion.norm_coe] using
      IsUltrametricDist.norm_add_le_max a b)

lemma g_monomial (n : ℕ) (c : Q) : g (monomial n c) = ‖c‖ := by
  rw [g_eq, Polynomial.gaussNorm_monomial]
  simp [v]

lemma g_C (c : Q) : g (C c) = ‖c‖ := by
  rw [← monomial_zero_left, g_monomial]

noncomputable instance : Algebra Q K := (jk.comp C).toAlgebra

lemma base_norm (c : Q) : ‖algebraMap Q K c‖ = ‖c‖ := by
  change ‖jk (C c)‖ = _
  rw [norm_jk, g_C]

lemma two_norm : ‖(2 : K)‖ = 1 / 2 := by
  rw [← map_ofNat (algebraMap Q K) 2, base_norm]
  change ‖((2 : ℕ) : Q)‖ = _
  rw [Padic.norm_p (p := 2)]
  norm_num

noncomputable def sP : P →+* P := Polynomial.compRingHom (X ^ 2)

lemma coeff_sP (f : P) (i : ℕ) :
    (sP f).coeff i = if 2 ∣ i then f.coeff (i / 2) else 0 := by
  induction f using Polynomial.induction_on' with
  | add f h hf hh =>
    rw [map_add, coeff_add, hf, hh, coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    change ((monomial n c).comp (X ^ 2)).coeff i = _
    rw [monomial_comp, ← pow_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases h : 2 ∣ i
    · rw [if_pos h]
      by_cases he : i = 2*n
      · have hh : i/2 = n := by omega
        rw [if_pos he, if_pos hh.symm, mul_one]
      · have hh : i/2 ≠ n := by omega
        simp only [he, hh, Ne.symm hh, if_false, mul_zero]
    · have he : i ≠ 2*n := by omega
      rw [if_neg h, if_neg he, mul_zero]

lemma gs (f : P) : g (sP f) = g f := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := g_exists (sP f)
    rw [hi, coeff_sP]
    split_ifs
    · exact g_coeff _ _
    · simpa using g.nonneg f
  · obtain ⟨i, hi⟩ := g_exists f
    have hh := g_coeff (sP f) (i * 2)
    rwa [coeff_sP, if_pos (by omega), show i * 2 / 2 = i by omega, ← hi] at hh

open scoped nonZeroDivisors in
noncomputable def sR : R →+* R :=
  RatFunc.liftRingHom (j.comp sP)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((RatFunc.algebraMap_injective (K := Q)).comp (by
        intro f h he
        have hh : g (sP (f - h)) = 0 := by rw [map_sub, he, sub_self, map_zero]
        rw [gs, g.eq_zero, sub_eq_zero] at hh
        exact hh)))

lemma sr_j (f : P) : sR (j f) = j (sP f) :=
  RatFunc.liftRingHom_algebraMap _ _ _

noncomputable def sa : A →+* A :=
  (WithAbs.equiv av).symm.toRingHom.comp (sR.comp (WithAbs.equiv av).toRingHom)

lemma sa_ja (f : P) : sa (ja f) = ja (sP f) := by
  apply (WithAbs.equiv av).injective
  change sR (j f) = j (sP f)
  exact sr_j f

lemma sa_norm (x : A) : ‖sa x‖ = ‖x‖ := by
  change w (sR x.ofAbs) = w x.ofAbs
  generalize x.ofAbs = r
  induction r using RatFunc.induction_on with
  | f a b hb =>
    change w (sR (j a / j b)) = w (j a / j b)
    rw [map_div₀, sr_j, sr_j, w_div, w_div, gs, gs]

lemma sa_iso : Isometry sa := by
  intro x y
  simp only [edist_dist, dist_eq_norm, ← map_sub, sa_norm]

noncomputable def sigma : K →+* K := Completion.mapRingHom sa sa_iso.continuous

lemma sig_ca (x : A) : sigma (ca x) = ca (sa x) :=
  Completion.mapRingHom_coe _ _

lemma sig_jk (f : P) : sigma (jk f) = jk (sP f) := by
  change sigma (ca (ja f)) = ca (ja (sP f))
  rw [sig_ca, sa_ja]


lemma add_bound {F : Type*} [NormedField F] [IsUltrametricDist F] {x y : F} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma padic_zpow (x : Q) (hx : x ≠ 0) : ∃ z : ℤ, ‖x‖ = (2 : ℝ) ^ z :=
  ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩

lemma half_of_zpow {r : ℝ} (hr : ∃ z : ℤ, r = (2 : ℝ) ^ z) (h : r < 1) :
    r ≤ 1 / 2 := by
  obtain ⟨z, rfl⟩ := hr
  have hh : z < 0 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (by simpa using h)
  simpa using (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show z ≤ -1 by omega))

lemma padic_defect (x : Q) (hx : ‖x‖ ≤ 1) : ‖x - x ^ 2‖ ≤ 1 / 2 := by
  let y : ℤ_[2] := ⟨x, hx⟩
  have hy : PadicInt.toZMod (y - y ^ 2) = 0 := by
    rw [map_sub, map_pow]
    generalize PadicInt.toZMod y = z
    fin_cases z <;> decide
  have ht : ‖y - y ^ 2‖ < 1 := by
    rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PadicInt.not_isUnit_iff] at hy
  change ‖x - x ^ 2‖ < 1 at ht
  by_cases hh : x - x ^ 2 = 0
  · rw [hh, norm_zero]; norm_num
  · exact half_of_zpow (padic_zpow _ hh) ht

lemma Pdef (f : P) (hf : g f ≤ 1) : ‖jk (sP f) - (jk f) ^ 2‖ ≤ 1 / 2 := by
  classical
  have step (a b : P) (ha : g a ≤ 1) (hb : g b ≤ 1)
      (hda : ‖jk (sP a) - (jk a)^2‖ ≤ 1/2)
      (hdb : ‖jk (sP b) - (jk b)^2‖ ≤ 1/2) :
      ‖jk (sP (a+b)) - (jk (a+b))^2‖ ≤ 1/2 := by
    simp only [map_add]
    rw [show jk (sP a) + jk (sP b) - (jk a + jk b)^2 =
      (jk (sP a) - (jk a)^2) + (jk (sP b) - (jk b)^2) +
        -(2 * jk a * jk b) by ring]
    apply add_bound (add_bound hda hdb)
    rw [norm_neg, norm_mul, norm_mul, norm_jk, norm_jk, two_norm]
    nlinarith [g.nonneg a, g.nonneg b, mul_le_mul ha hb (g.nonneg b) zero_le_one]
  have hm (n : ℕ) (c : Q) (hc : ‖c‖ ≤ 1) :
      ‖jk (sP (monomial n c)) - (jk (monomial n c))^2‖ ≤ 1/2 := by
    rw [← map_pow, ← map_sub, norm_jk]
    change g ((monomial n c).comp (X^2) - monomial n c ^ 2) ≤ _
    rw [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial, pow_two, monomial_mul_monomial]
    rw [show 2*n = n+n by omega, ← monomial_sub, g_monomial, ← pow_two]
    exact padic_defect c hc
  suffices hh : ∀ s : Finset ℕ,
      g (∑ i ∈ s, monomial i (f.coeff i)) ≤ 1 ∧
      ‖jk (sP (∑ i ∈ s, monomial i (f.coeff i))) -
        (jk (∑ i ∈ s, monomial i (f.coeff i)))^2‖ ≤ 1/2 by
    have hs : (∑ i ∈ f.support, monomial i (f.coeff i)) = f := f.sum_monomial_eq
    simpa only [hs] using (hh f.support).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hc := (g_coeff f i).trans hf
    have hg : g (monomial i (f.coeff i)) ≤ 1 := by rwa [g_monomial]
    exact ⟨(g_add _ _).trans (max_le hg ih.1), step _ _ hg ih.1 (hm _ _ hc) ih.2⟩

lemma ca_norm (x : A) : ‖ca x‖ = ‖x‖ := Completion.norm_coe x

lemma sigma_norm (x : K) : ‖sigma x‖ = ‖x‖ := by
  have hc : Continuous sigma := Completion.continuous_map
  refine Completion.induction_on x (isClosed_eq (continuous_norm.comp hc) continuous_norm) ?_
  intro a
  change ‖sigma (ca a)‖ = ‖ca a‖
  rw [sig_ca, ca_norm, ca_norm, sa_norm]

lemma repr (x : A) : ∃ a b : P, b ≠ 0 ∧ x = ja a / ja b := by
  have h : ∃ a b : P, b ≠ 0 ∧ x.ofAbs = j a / j b := by
    generalize x.ofAbs = r
    induction r using RatFunc.induction_on with
    | f a b hb => exact ⟨a, b, hb, rfl⟩
  obtain ⟨a,b,hb,he⟩ := h
  exact ⟨a,b,hb,(WithAbs.equiv av).injective (by simpa [ja] using he)⟩

lemma rational_defect (x : A) (hx : ‖x‖ ≤ 1) : ‖sigma (ca x) - (ca x)^2‖ ≤ 1/2 := by
  obtain ⟨a,b,hb,rfl⟩ := repr x
  rw [norm_div, norm_ja, norm_ja, div_le_one (g.pos hb)] at hx
  obtain ⟨i, hi⟩ := g_exists b
  let d := C (b.coeff i)⁻¹
  have hd : g d * g b = 1 := by
    have hp := g.pos hb
    rw [hi] at hp
    rw [show g d = ‖(b.coeff i)⁻¹‖ from g_C _, norm_inv, hi,
      inv_mul_cancel₀ hp.ne']
  have hn : g (d * b) = 1 := by rwa [map_mul]
  have hm : g (d * a) ≤ 1 := by
    rw [map_mul, ← hd]
    exact mul_le_mul_of_nonneg_left hx (g.nonneg d)
  have he : ca (ja a / ja b) = jk (d*a) / jk (d*b) := by
    change ca (ja a / ja b) = ca (ja (d*a)) / ca (ja (d*b))
    rw [map_div₀, map_mul, map_mul, map_mul, map_mul, mul_div_mul_left _ _]
    intro h
    have h' : g d = 0 := by rw [← norm_jk, show jk d = 0 from h, norm_zero]
    rw [h', zero_mul] at hd
    exact zero_ne_one hd
  rw [he, map_div₀, sig_jk, sig_jk, div_pow]
  set B := jk (sP (d*b))
  set D := jk (d*b)
  set U := jk (sP (d*a))
  set V := jk (d*a)
  have hB : ‖B‖ = 1 := by change ‖jk (sP (d*b))‖ = 1; rw [norm_jk, gs, hn]
  have hD : ‖D‖ = 1 := by change ‖jk (d*b)‖ = 1; rw [norm_jk, hn]
  have hV : ‖V‖ ≤ 1 := by simpa [V, norm_jk] using hm
  have hbn : B ≠ 0 := by intro h; simp [h] at hB
  have hdn : D ≠ 0 := by intro h; simp [h] at hD
  have hdif : U / B - V^2 / D^2 =
      ((U-V^2)*D^2 + V^2*(D^2-B))/(B*D^2) := by
    field_simp
    <;> ring
  rw [hdif, norm_div, norm_mul, norm_pow, hB, hD]
  simp only [one_pow, mul_one, div_one]
  apply add_bound
  · rw [norm_mul, norm_pow, hD, one_pow, mul_one]
    exact Pdef _ hm
  · rw [norm_mul, norm_pow, norm_sub_rev]
    have hh := Pdef (d*b) hn.le
    have hh' : ‖B-D^2‖ ≤ 1/2 := hh
    nlinarith [norm_nonneg V, norm_nonneg (B-D^2),
      mul_le_mul (pow_le_one₀ (n := 2) (norm_nonneg V) hV) hh' (norm_nonneg _) zero_le_one]

lemma approx (x : K) {r : ℝ} (hr : 0 < r) : ∃ a : A, ‖ca a - x‖ < r := by
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp
    (Completion.denseRange_coe : DenseRange (fun a : A => (a : K))) x r hr
  refine ⟨a, ?_⟩
  change ‖(a : K) - x‖ < r
  rwa [norm_sub_rev, ← dist_eq_norm]

lemma sigma_lifts : LiftsPower 2 sigma := by
  intro x hx
  refine ⟨sigma_norm x ▸ hx, ?_⟩
  obtain ⟨a, ha⟩ := approx x (by norm_num : (0 : ℝ) < 1/2)
  have ha' : ‖ca a‖ ≤ 1 := by
    rw [show ca a = (ca a - x) + x by ring]
    exact add_bound (by linarith) hx
  have h₁ : ‖sigma x - sigma (ca a)‖ ≤ 1/2 := by
    rw [← map_sub, sigma_norm, norm_sub_rev]
    exact ha.le
  have h₂ : ‖(ca a)^2 - x^2‖ ≤ 1/2 := by
    rw [show (ca a)^2 - x^2 = (ca a - x)*(ca a + x) by ring, norm_mul]
    exact (mul_le_mul ha.le (add_bound ha' hx) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hh := add_bound (add_bound h₁ (rational_defect a (by rwa [← ca_norm]))) h₂
  rw [show (sigma x - sigma (ca a) + (sigma (ca a) - (ca a)^2)) + ((ca a)^2-x^2)
      = sigma x - x^2 by ring] at hh
  linarith

lemma gapA (a : A) (ha : ‖a‖ < 1) : ‖a‖ ≤ 1/2 := by
  obtain ⟨f,h,hh,rfl⟩ := repr a
  rw [norm_div, norm_ja, norm_ja] at *
  obtain ⟨i, hi⟩ := g_exists f
  obtain ⟨j, hj⟩ := g_exists h
  by_cases hf : f = 0
  · rw [hf, map_zero, zero_div]; norm_num
  have h₁ := g.pos hf
  have h₂ := g.pos hh
  rw [hi] at h₁
  rw [hj] at h₂
  obtain ⟨m, hm⟩ := padic_zpow _ (norm_pos_iff.mp h₁)
  obtain ⟨n, hn⟩ := padic_zpow _ (norm_pos_iff.mp h₂)
  apply half_of_zpow _ ha
  exact ⟨m-n, by rw [hi, hj, hm, hn, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩

lemma gap (x : K) (hx : ‖x‖ < 1) : ‖x‖ ≤ 1/2 := by
  obtain ⟨a, ha⟩ := approx x (by norm_num : (0 : ℝ) < 1/2)
  have hc : ‖ca a‖ < 1 := by
    rw [show ca a = (ca a-x)+x by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by linarith) hx)
  have hb : ‖ca a‖ ≤ 1/2 := by rw [ca_norm]; exact gapA a (ca_norm a ▸ hc)
  rw [show x = ca a + -(ca a - x) by ring]
  exact add_bound hb (by rw [norm_neg]; exact ha.le)

lemma norm_same {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm (add_bound le_rfl h.le)
  have hb := IsUltrametricDist.norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right, norm_neg] at hb
  exact (le_max_iff.mp hb).resolve_right (not_le_of_gt h)

lemma square_gap (x : K) (hx : ‖x^2-1‖ = 1/2) : False := by
  have h1 : ‖x‖ = 1 := by
    have hh := norm_same (x := (1 : K)) (y := x^2-1) (by rw [hx, norm_one]; norm_num)
    rw [show 1+(x^2-1) = x^2 by ring, norm_pow, norm_one] at hh
    nlinarith [norm_nonneg x]
  set y := x-1 with hy
  have hy1 : ‖y‖ ≤ 1 := by
    rw [hy, sub_eq_add_neg]
    exact add_bound h1.le (by simp)
  have hrel : y^2 = (x^2-1) + -(2*y) := by rw [hy]; ring
  have hy2 : ‖y‖ ^ 2 ≤ 1/2 := by
    rw [← norm_pow, hrel]
    apply add_bound hx.le
    rw [norm_neg, norm_mul, two_norm]
    linarith
  have hyhalf := gap y (by nlinarith)
  have hh : ‖x^2-1‖ ≤ 1/4 := by
    rw [show x^2-1 = y^2 + 2*y by rw [hy]; ring]
    apply add_bound
    · rw [norm_pow]; nlinarith [norm_nonneg y]
    · rw [norm_mul, two_norm]; linarith
  linarith

noncomputable def t : K := jk X
noncomputable def u (i : ℕ) : K := 1 + 2 * t ^ i

lemma norm_t : ‖t‖ = 1 := by
  rw [t, norm_jk, ← monomial_one_one_eq_X, g_monomial, norm_one]

lemma u_diff (i : ℕ) : ‖u i - 1‖ = 1/2 := by
  rw [show u i - 1 = 2*t^i by unfold u; ring, norm_mul, norm_pow, norm_t, one_pow, mul_one, two_norm]

lemma u_unit (i : ℕ) : ‖u i‖ = 1 := by
  have h := norm_same (x := (1 : K)) (y := u i-1) (by rw [u_diff, norm_one]; norm_num)
  simpa only [add_sub_cancel, norm_one] using h

lemma nonsq (i : ℕ) (x : K) : x ^ 2 ≠ u i := by
  intro h
  apply square_gap x
  rw [h, u_diff]

lemma nonsq_mul {i j : ℕ} (hij : i ≠ j) (x : K) : x ^ 2 ≠ u i * u j := by
  have hsum : ‖t^i + t^j‖ = 1 := by
    apply le_antisymm (add_bound (by rw [norm_pow, norm_t, one_pow])
      (by rw [norm_pow, norm_t, one_pow]))
    rw [t, ← map_pow, ← map_pow, ← map_add, norm_jk]
    have h := g_coeff (X^i + X^j) i
    simpa [coeff_add, coeff_X_pow, hij] using h
  intro h
  apply square_gap x
  rw [h, show u i * u j - 1 = 2*(t^i+t^j) + (2*t^i)*(2*t^j) by unfold u; ring]
  have h₁ : ‖(2 : K)*(t^i+t^j)‖ = 1/2 := by rw [norm_mul, hsum, two_norm, mul_one]
  have h₂ : ‖(2*t^i)*(2*t^j)‖ = 1/4 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_t, one_pow, one_pow, two_norm]
    norm_num
  rw [norm_same (by rw [h₁,h₂]; norm_num), h₁]

lemma sigma_t : sigma t = t^2 := by
  rw [t, sig_jk, ← map_pow]
  congr 1
  exact X_comp

lemma iterate_t (n : ℕ) : (sigma^[n]) t = t^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, sigma_t, ← pow_mul, pow_succ, Nat.mul_comm]

lemma iterate_u (n i : ℕ) : (sigma^[n]) (u i) = u (2^n*i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [u, map_add, map_one, map_mul, map_ofNat, map_pow, sigma_t, ← pow_mul]
    rw [pow_succ]
    have hn : 2 * (2^n * i) = (2^n * 2) * i := by ac_rfl
    rw [hn]

lemma quadratic_repr {F E : Type*} [Field F] [Field E] [Algebra F E]
    {z : E} (hz : IsAlgebraic F z) (d : F) (hd : z^2 = algebraMap F E d)
    {w : E} (hw : w ∈ IntermediateField.adjoin F ({z} : Set E)) :
    ∃ a b : F, w = algebraMap F E a + algebraMap F E b * z := by
  change w ∈ (IntermediateField.adjoin F ({z} : Set E)).toSubalgebra at hw
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz] at hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    have : x = z := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨0, 1, by simp⟩
  | algebraMap a => exact ⟨a, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,e,rfl⟩ := hy
    exact ⟨a+c,b+e,by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,e,rfl⟩ := hy
    refine ⟨a*c+b*e*d,a*e+b*c,?_⟩
    simp only [map_add, map_mul, ← hd]
    ring

lemma distinct_fields {E : Type*} [Field E] [Algebra K E]
    {i j : ℕ} (hij : i ≠ j) {v w : E}
    (hv : v^2 = algebraMap K E (u i)) (hw : w^2 = algebraMap K E (u j))
    (ha : IsAlgebraic K v) :
    IntermediateField.adjoin K ({v} : Set E) ≠ IntermediateField.adjoin K ({w} : Set E) := by
  intro he
  have hm : w ∈ IntermediateField.adjoin K ({v} : Set E) :=
    he ▸ IntermediateField.subset_adjoin K ({w} : Set E) (Set.mem_singleton w)
  obtain ⟨a,b,hab⟩ := quadratic_repr ha (u i) hv hm
  let f := algebraMap K E
  change v^2 = f (u i) at hv
  change w^2 = f (u j) at hw
  change w = f a + f b * v at hab
  have h1 : f (u j - a^2-b^2*u i) = f (2*a*b) * v := by
    simp only [map_sub, map_pow, map_mul, ← hv, ← hw, map_ofNat]
    rw [hab]
    ring
  have hn : f (2*a*b) = 0 := by
    by_contra hn
    have hh : v = f ((u j-a^2-b^2*u i)/(2*a*b)) := by
      rw [map_div₀, h1, mul_comm, mul_div_cancel_right₀ _ hn]
    exact nonsq i _ (f.injective (by rw [map_pow, ← hh, hv]))
  have h2 := f.injective (hn.trans (map_zero f).symm)
  rcases mul_eq_zero.mp h2 with h | h
  · rcases mul_eq_zero.mp h with h | rfl
    · have h' := two_norm
      rw [h, norm_zero] at h'
      norm_num at h'
    · have h3 : (b*u i)^2 = u j*u i := by
        apply f.injective
        simp only [map_mul, map_pow, ← hv, ← hw]
        simp only [map_zero, zero_add] at hab
        rw [hab]
        ring
      exact nonsq_mul hij.symm _ h3
  · subst b
    simp only [map_zero, zero_mul, add_zero] at hab
    exact nonsq j a (f.injective (by rw [map_pow, ← hab, hw]))

instance : CharZero K where
  cast_injective := by
    intro m n h
    apply Nat.cast_injective (R := Q)
    apply (algebraMap Q K).injective
    simpa only [map_natCast] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma obstruction (h : type_of% @OMA.S_mo_116919.main)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (zl : L) (hzl : zl^2 = algebraMap K L (u 1)) : False := by
  classical
  let : NontriviallyNormedField K := {
    (inferInstance : NormedField K) with
    non_trivial := ⟨(2 : K)⁻¹, by rw [norm_inv, two_norm]; norm_num⟩ }
  let : NormedField L := spectralNorm.normedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  let : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := K) (L := L))
  have hL (x : K) : ‖algebraMap K L x‖ = ‖x‖ := norm_algebraMap' L x
  obtain ⟨M, hM, hA, hum, hfd, hnorm, e, tau, he, htau, hτ⟩ :=
    @h 2 inferInstance K inferInstance inferInstance inferInstance inferInstance
      base_norm sigma sigma_lifts L inferInstance inferInstance inferInstance inferInstance
      hL
  let : NormedField M := hM
  let : Algebra L M := hA
  let : FiniteDimensional L M := hfd
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional K M := FiniteDimensional.trans K L M
  let : Finite (IntermediateField K M) :=
    Field.finite_intermediateField_of_exists_primitive_element K M
      (Field.exists_primitive_element K M)
  let r (n : ℕ) := (tau^[n]) (algebraMap L M zl)
  have hr (n : ℕ) : (r n)^2 = algebraMap K M (u (2^(e*n))) := by
    induction n with
    | zero =>
      change (algebraMap L M zl)^2 = algebraMap L M (algebraMap K L (u 1))
      rw [← map_pow, hzl]
    | succ n ih =>
      change ((tau^[n+1]) (algebraMap L M zl))^2 = _
      rw [Function.iterate_succ_apply', ← map_pow]
      change tau ((r n)^2) = _
      rw [ih]
      change tau (algebraMap L M (algebraMap K L (u (2^(e*n))))) = _
      rw [hτ, iterate_u]
      change algebraMap K M (u (2^e * 2^(e*n))) = algebraMap K M (u (2^(e*(n+1))))
      rw [Nat.mul_succ, pow_add, Nat.mul_comm (2^e) (2^(e*n))]
  let S (n : ℕ) := IntermediateField.adjoin K ({r n} : Set M)
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite S
  have hne : (2 : ℕ)^(e*i) ≠ 2^(e*j) := by
    intro hh
    apply hij
    have hh' : e*i = e*j := Nat.pow_right_injective (by decide : (2 : ℕ) ≤ 2) hh
    exact Nat.eq_of_mul_eq_mul_left he hh'
  exact distinct_fields hne (hr i) (hr j) (IsAlgebraic.of_finite K (r i)) heq

end Mo116919

open Mo116919

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116919.main) := by
  classical
  intro h
  let E := AlgebraicClosure K
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 - Polynomial.C (algebraMap K E (u 1))) (by
      rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < (2 : ℕ))]
      decide)
  have hz' : z^2 = algebraMap K E (u 1) := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hz
  let L : IntermediateField K E := IntermediateField.adjoin K ({z} : Set E)
  letI : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  let zl : L := ⟨z, IntermediateField.subset_adjoin K ({z} : Set E) (Set.mem_singleton z)⟩
  have hzl : zl^2 = algebraMap K L (u 1) := Subtype.ext hz'
  exact obstruction h L zl hzl
