import OMAStatements.S_mo_242530
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory

namespace OMA242530

private abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def w {n : ℕ} (R E : ℝ) (c x : X n) : ENNReal :=
  ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))

private noncomputable def v {n : ℕ} (R E : ℝ) (z : X n) : ENNReal :=
  ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)

private theorem measurable_w {n : ℕ} {R E : ℝ} (_hR : 0 < R) (c : X n) :
    Measurable (w R E c) := by
  unfold w
  fun_prop

private theorem w_le {n : ℕ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (c x y : X n) : w R E c x ≤ v R E (x - y) * w R E c y := by
  let a := 1 + ‖x - c‖ / R
  let b := 1 + ‖y - c‖ / R
  let d := 1 + ‖x - y‖ / R
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : ‖y - c‖ ≤ ‖x - y‖ + ‖x - c‖ := by
    simpa only [dist_eq_norm, norm_sub_rev y x] using (dist_triangle y x c)
  have ht' := div_le_div_of_nonneg_right ht hR.le
  rw [add_div] at ht'
  have hab : b ≤ d * a := by
    dsimp [a, b, d]
    nlinarith only [ht', mul_nonneg (div_nonneg (norm_nonneg (x - y)) hR.le)
      (div_nonneg (norm_nonneg (x - c)) hR.le)]
  have he := Real.rpow_le_rpow hb.le hab hE
  rw [Real.mul_rpow hd.le ha.le] at he
  change ENNReal.ofReal (a ^ (-E)) ≤ ENNReal.ofReal (d ^ E) * ENNReal.ofReal (b ^ (-E))
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← one_div (a ^ E), ← one_div (b ^ E), mul_one_div]
  exact (div_le_div_iff₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)).2
    (by simpa using he)

private theorem kernel_bound {n : ℕ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (c : X n) (K : X n → ℂ) (y : X n) :
    (∫⁻ x, ‖K (x - y)‖ₑ * w R E c x) ≤
      (∫⁻ z, ‖K z‖ₑ * v R E z) * w R E c y := by
  calc
    _ ≤ ∫⁻ x, w R E c y * (‖K (x - y)‖ₑ * v R E (x - y)) := by
      apply lintegral_mono
      intro x
      dsimp only
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        (mul_le_mul_right (w_le hR hE c x y) ‖K (x - y)‖ₑ)
    _ = _ := by
      rw [lintegral_sub_right_eq_self (fun z => w R E c y * (‖K z‖ₑ * v R E z)) y]
      rw [lintegral_const_mul' _ _ (by simp [w]), mul_comm]


private theorem pointwise {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (f K : X n → ℂ) (hf : Measurable f) (hK : Measurable K) (x : X n) :
    ‖∫ y, f y * K (x - y)‖ₑ ^ p ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * (∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) := by
  have hi : ‖∫ y, f y * K (x - y)‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ := by
    simpa only [enorm_mul] using
      (enorm_integral_le_lintegral_enorm (μ := volume) (fun y => f y * K (x - y)))
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simpa using hi
  let μ := (volume : Measure (X n)).withDensity (fun y => ‖K (x - y)‖ₑ)
  have hk : Measurable (fun y => ‖K (x - y)‖ₑ) := by fun_prop
  have hchange (g : X n → ENNReal) (hg : Measurable g) :
      ∫⁻ y, g y ∂μ = ∫⁻ y, g y * ‖K (x - y)‖ₑ := by
    dsimp only [μ]
    rw [lintegral_withDensity_eq_lintegral_mul _ hk hg]
    simp only [Pi.mul_apply, mul_comm]
  let q := Real.conjExponent p
  have hq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp'
  have hexp : (1 / q) * p = p - 1 := by
    have h := hq.one_div_add_one_div
    rw [one_div_one] at h
    calc
      (1 / q) * p = (1 - 1 / p) * p := by rw [show 1 / q = 1 - 1 / p by linarith]
      _ = p - 1 := by field_simp
  have hmass : (∫⁻ y, (1 : ENNReal) ∂μ) = ∫⁻ z : X n, ‖K z‖ₑ := by
    rw [hchange _ measurable_const]
    simp only [one_mul]
    exact lintegral_sub_left_eq_self (fun z => ‖K z‖ₑ) x
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq
    (f := fun y => ‖f y‖ₑ) (g := fun _ => 1)
    hf.enorm.aemeasurable measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow] at hh
  rw [hchange _ hf.enorm, hchange _ (hf.enorm.pow_const _), hmass] at hh
  have h := ENNReal.rpow_le_rpow (hi.trans hh) (by positivity : 0 ≤ p)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : p ≠ 0),
    hexp, ENNReal.rpow_one, mul_comm] at h

private theorem convolution_bound {n : ℕ} {p R E : ℝ} (hp : 1 ≤ p)
    (hR : 0 < R) (hE : 0 ≤ E) (c : X n) (f K : X n → ℂ)
    (hf : Measurable f) (hK : Measurable K) :
    (∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * w R E c x) ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * (∫⁻ z, ‖K z‖ₑ * v R E z) *
        ∫⁻ y, ‖f y‖ₑ ^ p * w R E c y := by
  let A := (∫⁻ z, ‖K z‖ₑ) ^ (p - 1)
  let B := ∫⁻ z, ‖K z‖ₑ * v R E z
  let F (x y : X n) := ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ
  let H (x y : X n) := F x y * w R E c x
  have hw := measurable_w (E := E) hR c
  have hF : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hH : Measurable (Function.uncurry H) := hF.mul (hw.comp measurable_fst)
  have hs (x : X n) : Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
  have hk (y : X n) : Measurable (fun x => ‖K (x - y)‖ₑ * w R E c x) := by fun_prop
  calc
    _ ≤ ∫⁻ x, A * (∫⁻ y, F x y) * w R E c x :=
      lintegral_mono fun x => mul_le_mul_left (pointwise hp f K hf hK x) _
    _ = A * ∫⁻ x, ∫⁻ y, H x y := by
      have hm : Measurable (fun x => ∫⁻ y, H x y) := hH.lintegral_prod_right'
      rw [← lintegral_const_mul A hm]
      apply lintegral_congr
      intro x
      have h := lintegral_const_mul (μ := volume) (w R E c x) (hs x)
      change A * (∫⁻ y, F x y) * w R E c x = A * ∫⁻ y, F x y * w R E c x
      simp only [mul_comm (F x _) (w R E c x), h, mul_assoc,
        mul_comm (∫⁻ y, F x y) (w R E c x)]
    _ = A * ∫⁻ y, ∫⁻ x, H x y := by rw [lintegral_lintegral_swap hH.aemeasurable]
    _ ≤ A * ∫⁻ y, B * (‖f y‖ₑ ^ p * w R E c y) := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro y
      change (∫⁻ x, (‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) * w R E c x) ≤ _
      simp_rw [mul_assoc, lintegral_const_mul _ (hk y)]
      simpa only [mul_left_comm] using
        (mul_le_mul_right (kernel_bound hR hE c K y) (‖f y‖ₑ ^ p))
    _ = _ := by
      have hm : Measurable (fun y => ‖f y‖ₑ ^ p * w R E c y) :=
        (hf.enorm.pow_const _).mul hw
      rw [lintegral_const_mul B hm, ← mul_assoc]

private noncomputable def L {n : ℕ} (p R E : ℝ) (c : X n) (g : X n → ℂ) : ENNReal :=
  (∫⁻ x, ‖g x‖ₑ ^ p * w R E c x) ^ (1 / p)

private noncomputable def T {n : ℕ} (f K : X n → ℂ) (x : X n) : ℂ :=
  ∫ y, f y * K (x - y)

private theorem measurable_T {n : ℕ} {f K : X n → ℂ}
    (hf : Measurable f) (hK : Measurable K) : Measurable (T f K) := by
  have h : Measurable (fun z : X n × X n => f z.2 * K (z.1 - z.2)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem L_sum {n : ℕ} {ι : Type*} {p R E : ℝ} (hp : 1 ≤ p) (hR : 0 < R)
    (c : X n) (s : Finset ι) (g : ι → X n → ℂ) (hg : ∀ i ∈ s, Measurable (g i)) :
    L p R E c (fun x => ∑ i ∈ s, g i x) ≤ ∑ i ∈ s, L p R E c (g i) := by
  let μ := (volume : Measure (X n)).withDensity (w R E c)
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by
    simpa [q] using ENNReal.ofReal_le_ofReal hp
  have hq₀ : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq)
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have he (f : X n → ℂ) (hf : Measurable f) : eLpNorm f q μ = L p R E c f := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ hqtop]
    have h : q.toReal = p := ENNReal.toReal_ofReal (by positivity)
    rw [h]
    unfold L
    congr 1
    have hm : Measurable (fun x => ‖f x‖ₑ ^ p) := hf.enorm.pow_const _
    dsimp only [μ]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_w hR c) hm]
    simp only [Pi.mul_apply, mul_comm]
  have hsum : (∑ i ∈ s, g i) = (fun x => ∑ i ∈ s, g i x) :=
    funext fun x => Finset.sum_apply x s g
  have hs : Measurable (∑ i ∈ s, g i) := hsum ▸ Finset.measurable_sum s hg
  have ht := eLpNorm_sum_le (μ := μ) (p := q)
    (fun i hi => (hg i hi).aestronglyMeasurable) hq
  rw [he _ hs] at ht
  rw [← hsum]
  refine ht.trans_eq ?_
  exact Finset.sum_congr rfl fun i hi => he _ (hg i hi)

private theorem finite_cs {N : ℕ} (a : Fin N → ENNReal) :
    (∑ j, a j) ≤ (N : ENNReal) ^ ((1 : ℝ) / 2) *
      (∑ j, a j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure (Fin N)) hq
    (f := fun _ => 1) (g := a) Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_count,
    tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] using h

private theorem local_bound {n N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p R E : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hE : 0 ≤ E) (c : X n)
    (P : Fin N → Finset ι)
    (hcover : ∀ θ : ι, ∃ j : Fin N, θ ∈ P j)
    (hdisj : ∀ j k : Fin N, j ≠ k → Disjoint (P j) (P k))
    (f K : ι → X n → ℂ) (hf : ∀ θ, Measurable (f θ)) (hK : ∀ θ, Measurable (K θ))
    (K₂ M₁ M₂ : ENNReal)
    (hM₁ : ∀ θ, ∫⁻ z, ‖K θ z‖ₑ ≤ M₁)
    (hM₂ : ∀ θ, ∫⁻ z, ‖K θ z‖ₑ * v R E z ≤ M₂)
    (hid : ∀ x, ∑ θ, f θ x = ∑ j, ∑ θ ∈ P j, T (f θ) (K θ) x)
    (hlocal : ∀ j, L p R E c (fun x => ∑ θ ∈ P j, T (f θ) (K θ) x) ≤
      K₂ * (∑ θ ∈ P j, L p R E c (T (f θ) (K θ)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :
    L p R E c (fun x => ∑ θ, f θ x) ≤
      (N : ENNReal) ^ ((1 : ℝ) / 2) * M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) * K₂ *
        (∑ θ, L p R E c (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  let C := M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p)
  let b (θ : ι) := L p R E c (f θ)
  let t (θ : ι) := L p R E c (T (f θ) (K θ))
  let a (j : Fin N) := (∑ θ ∈ P j, t θ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have he : (p - 1) * (1 / p) = 1 - 1 / p := by
    field_simp
  have ht (θ : ι) : t θ ≤ C * b θ := by
    have hh := convolution_bound hp hR hE c (f θ) (K θ) (hf θ) (hK θ)
    have hm := hh.trans (mul_le_mul_left
      (mul_le_mul' (ENNReal.rpow_le_rpow (hM₁ θ) (sub_nonneg.mpr hp)) (hM₂ θ)) _)
    have hr := ENNReal.rpow_le_rpow hm (one_div_nonneg.mpr hp0.le)
    simpa only [C, b, t, L, T, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ← ENNReal.rpow_mul, he] using hr
  have hpartition : Finset.univ.biUnion P = Finset.univ := by
    ext θ
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true] using hcover θ
  have ha : (∑ j, a j ^ (2 : ℝ)) = ∑ θ, t θ ^ (2 : ℝ) := by
    simp only [a, ← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [← Finset.sum_biUnion, hpartition]
    exact fun j _ k _ hjk => hdisj j k hjk
  have hb : (∑ θ, t θ ^ (2 : ℝ)) ≤ C ^ (2 : ℝ) * ∑ θ, b θ ^ (2 : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro θ _
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.rpow_le_rpow (ht θ) (by norm_num)
  rw [show (fun x => ∑ θ, f θ x) =
    (fun x => ∑ j, ∑ θ ∈ P j, T (f θ) (K θ) x) from funext hid]
  calc
    _ ≤ ∑ j, L p R E c (fun x => ∑ θ ∈ P j, T (f θ) (K θ) x) :=
      L_sum hp hR c Finset.univ _ fun j _ =>
        Finset.measurable_sum _ fun θ _ => measurable_T (hf θ) (hK θ)
    _ ≤ ∑ j, K₂ * a j := Finset.sum_le_sum fun j _ => hlocal j
    _ = K₂ * ∑ j, a j := (Finset.mul_sum ..).symm
    _ ≤ K₂ * ((N : ENNReal) ^ ((1 : ℝ) / 2) *
        (∑ j, a j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := mul_le_mul_right (finite_cs a) _
    _ ≤ K₂ * ((N : ENNReal) ^ ((1 : ℝ) / 2) *
        (C ^ (2 : ℝ) * ∑ θ, b θ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
      rw [ha]
      exact mul_le_mul_right (mul_le_mul_right
        (ENNReal.rpow_le_rpow hb (by norm_num)) _) _
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
      simp only [C, b, mul_assoc, mul_comm, mul_left_comm]

end OMA242530

open OMA242530 in
theorem OMA.solution : type_of% @OMA.S_mo_242530.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n R E hR hE c K
    exact ⟨w_le hR hE c, kernel_bound hR hE c K⟩
  · intro n p R E hp hR hE c f K hf hK
    exact convolution_bound hp hR hE c f K hf hK
  · intro n N ι _ _ p R E hp hR hE c P hcover hdisj f K hf hK K₂ M₁ M₂ hM₁ hM₂
    exact local_bound hp hR hE c P hcover hdisj f K hf hK K₂ M₁ M₂ hM₁ hM₂
