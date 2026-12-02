import OMAStatements.S_mo_57284
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_57284
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

private theorem quoteMoments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (η ξ : Ω → ℝ) (q : Quote) (μ v x p : ℝ)
    (hη : MemLp η 2 P) (hξ : MemLp ξ 2 P) (hind : η ⟂ᵢ[P] ξ)
    (hηmean : (∫ ω, η ω ∂P) = 0) (hξmean : (∫ ω, ξ ω ∂P) = 0) :
    let Y := fun ω => value q (v + η ω) (x + μ * (v - p) + ξ ω)
    (∫ ω, Y ω ∂P) = meanNext μ q v x p ∧
      Var[Y; P] = varianceNext (Var[η; P]) (Var[ξ; P]) q := by
  dsimp only
  let c := meanNext μ q v x p
  let Yv : Ω → ℝ := fun ω => q.fundamental * η ω
  let Yx : Ω → ℝ := fun ω => q.inventory * ξ ω
  have hY : (fun ω => value q (v + η ω) (x + μ * (v - p) + ξ ω)) =
      fun ω => c + (Yv ω + Yx ω) := by
    funext ω
    dsimp [c, Yv, Yx, meanNext, value]
    ring
  rw [hY]
  have hv : MemLp Yv 2 P := hη.const_mul _
  have hx : MemLp Yx 2 P := hξ.const_mul _
  constructor
  · have hvi := hv.integrable one_le_two
    have hxi := hx.integrable one_le_two
    have hsum : Integrable (fun ω => Yv ω + Yx ω) P := hvi.add hxi
    rw [integral_add (integrable_const c) hsum, integral_add hvi hxi]
    simp [Yv, Yx, integral_const_mul, hηmean, hξmean, c]
  · have hind' : Yv ⟂ᵢ[P] Yx :=
      hind.comp (φ := fun a : ℝ => q.fundamental * a) (ψ := fun a : ℝ => q.inventory * a)
        (by fun_prop) (by fun_prop)
    have hsum : AEStronglyMeasurable (fun ω => Yv ω + Yx ω) P :=
      (hv.add hx).aestronglyMeasurable
    rw [variance_const_add hsum c, hind'.variance_fun_add hv hx]
    simp only [Yv, Yx, variance_const_mul, varianceNext]

private theorem original_iff_reduced (δ μ risk interest vv vx : ℝ) (q : Quote)
    (v x p : ℝ) (hx : x ≠ 0) :
    original δ μ risk interest vv vx q v x p ↔ reduced δ μ risk interest vv vx q v x p := by
  have hfactor :
      x * (p - (δ * (interest + meanNext μ q v x p) + risk * x * varianceNext vv vx q)) =
        x * (p - δ * (interest + meanNext μ q v x p)) - risk * x ^ 2 * varianceNext vv vx q := by
    ring
  unfold original reduced
  rw [← hfactor, mul_eq_zero, or_iff_right hx, sub_eq_zero]

private theorem backwardQuote (δ μ risk interest vv vx : ℝ) (next : Quote)
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hrisk : 0 ≤ risk) (hvv : 0 ≤ vv) (hvx : 0 ≤ vx)
    (hnext : 0 ≤ next.inventory) :
    0 ≤ (backward δ μ risk interest vv vx next).inventory ∧
      ∀ v x p,
        (reduced δ μ risk interest vv vx next v x p ↔
          p = value (backward δ μ risk interest vv vx next) v x) ∧
        (x ≠ 0 →
          (original δ μ risk interest vv vx next v x p ↔
            p = value (backward δ μ risk interest vv vx next) v x)) := by
  let D := 1 + δ * μ * next.inventory
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg hδ hμ) hnext)
  have hvar : 0 ≤ varianceNext vv vx next :=
    add_nonneg (mul_nonneg (sq_nonneg _) hvv) (mul_nonneg (sq_nonneg _) hvx)
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hδ hnext) (mul_nonneg hrisk hvar)) hD.le, ?_⟩
  intro v x p
  let R := δ * (interest + next.intercept) + δ * (next.fundamental + μ * next.inventory) * v +
    (δ * next.inventory + risk * varianceNext vv vx next) * x
  have hreduce : reduced δ μ risk interest vv vx next v x p ↔ p * D = R := by
    unfold reduced meanNext value
    dsimp [D, R]
    constructor <;> intro h <;> linear_combination h
  have hquote : value (backward δ μ risk interest vv vx next) v x = R / D := by
    change _ / D + _ / D * v + _ / D * x = R / D
    rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, ← add_div, ← add_div]
  have hprice : reduced δ μ risk interest vv vx next v x p ↔
      p = value (backward δ μ risk interest vv vx next) v x := by
    rw [hreduce, hquote, eq_div_iff hD.ne']
  exact ⟨hprice, fun hx => (original_iff_reduced δ μ risk interest vv vx next v x p hx).trans hprice⟩

private theorem equilibrium_iff_fixed (δ μ risk interest vv vx : ℝ) (q : Quote) :
    equilibrium δ μ risk interest vv vx q ↔ affineFixed δ μ risk interest vv vx q := by
  let A := denominator δ μ q * q.intercept - δ * interest
  let B := denominator δ μ q * q.fundamental - δ * μ * q.inventory
  let C := denominator δ μ q * q.inventory - risk * varianceNext vv vx q
  have hcoeff (v x : ℝ) (hx : x ≠ 0) :
      original δ μ risk interest vv vx q v x (value q v x) ↔ A + B * v + C * x = 0 := by
    rw [original_iff_reduced δ μ risk interest vv vx q v x (value q v x) hx]
    unfold reduced meanNext value
    dsimp [A, B, C, denominator]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro h
    have h₁ := (hcoeff 0 1 (by norm_num)).mp (h 0 1)
    have h₂ := (hcoeff 1 1 (by norm_num)).mp (h 1 1)
    have h₃ := (hcoeff 0 (-1) (by norm_num)).mp (h 0 (-1))
    have hA : A = 0 := by linarith only [h₁, h₃]
    have hB : B = 0 := by linarith only [h₁, h₂]
    have hC : C = 0 := by linarith only [h₁, h₃]
    exact ⟨sub_eq_zero.mp hA, sub_eq_zero.mp hB, sub_eq_zero.mp hC⟩
  · rintro ⟨hA, hB, hC⟩ v x
    by_cases hx : x = 0
    · simp [hx, original]
    · apply (hcoeff v x hx).mpr
      have hA' : A = 0 := sub_eq_zero.mpr hA
      have hB' : B = 0 := sub_eq_zero.mpr hB
      have hC' : C = 0 := sub_eq_zero.mpr hC
      simp [hA', hB', hC']

private theorem constantQuote (δ μ risk interest vv vx : ℝ) (hδ : δ < 1) :
    equilibrium δ μ risk interest vv vx ⟨δ * interest / (1 - δ), 0, 0⟩ ∧
      ∀ q, equilibrium δ μ risk interest vv vx q → q.fundamental ≠ 1 := by
  constructor
  · apply (equilibrium_iff_fixed δ μ risk interest vv vx _).mpr
    simp [affineFixed, denominator, varianceNext, mul_div_cancel₀ _ (sub_pos.mpr hδ).ne']
  · intro q hq hfund
    have h := ((equilibrium_iff_fixed δ μ risk interest vv vx q).mp hq).2.1
    rw [hfund, mul_one, denominator] at h
    linarith

/-- The third fixed-point residual is the cubic residual times a nonzero factor. -/
private theorem scaled_inventory_iff (d m risk vv vx y : ℝ)
    (hd : d ≠ 0) (hm : m ≠ 0) (hy : y ≠ 0) (hs : 1 + y ≠ 0) :
    d * (1 + y) * (d * y / m) = risk * ((y / (1 + y)) ^ 2 * vv + (d * y / m) ^ 2 * vx) ↔
      cubic (1 - risk * vx / m) (risk * vv * m / d ^ 2) y := by
  unfold cubic
  have hfactor :
      d * (1 + y) * (d * y / m) - risk * ((y / (1 + y)) ^ 2 * vv + (d * y / m) ^ 2 * vx) =
        (d ^ 2 * y / (m * (1 + y) ^ 2)) *
          ((1 + (1 - risk * vx / m) * y) * (1 + y) ^ 2 - risk * vv * m / d ^ 2 * y) := by
    field_simp
    ring
  have hnonzero : d ^ 2 * y / (m * (1 + y) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hd) hy) (mul_ne_zero hm (pow_ne_zero _ hs))
  rw [← sub_eq_zero, hfactor, mul_eq_zero, or_iff_right hnonzero, sub_eq_zero]

private theorem scaled_fixed_iff {δ μ risk interest vv vx y : ℝ}
    (hd : 1 - δ ≠ 0) (hm : δ * μ ≠ 0) (hy : 0 < y) :
    affineFixed δ μ risk interest vv vx (scaledQuote δ μ interest y) ↔
      cubic (α δ μ risk vx) (β δ μ risk vv) y := by
  let q := scaledQuote δ μ interest y
  have hs : (1 + y) ≠ 0 := (add_pos zero_lt_one hy).ne'
  have hD : denominator δ μ q = (1 - δ) * (1 + y) := by
    change (1 - δ) + (δ * μ) * ((1 - δ) * y / (δ * μ)) = _
    rw [mul_div_cancel₀ _ hm]
    ring
  have hi : ((1 - δ) * (1 + y)) * q.intercept = δ * interest :=
    mul_div_cancel₀ _ (mul_ne_zero hd hs)
  have hf : ((1 - δ) * (1 + y)) * q.fundamental = δ * μ * q.inventory := by
    change (1 - δ) * (1 + y) * (y / (1 + y)) = (δ * μ) * ((1 - δ) * y / (δ * μ))
    rw [mul_assoc, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hm]
  change affineFixed δ μ risk interest vv vx q ↔ _
  simp only [affineFixed, hD, hi, hf, true_and]
  exact scaled_inventory_iff (1 - δ) (δ * μ) risk vv vx y hd hm hy.ne' hs

private theorem positiveEquilibria (δ μ risk interest vv vx : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hμ : 0 < μ) (q : Quote) (hq : 0 < q.inventory) :
    equilibrium δ μ risk interest vv vx q ↔
      ∃ y, 0 < y ∧ q = scaledQuote δ μ interest y ∧
        cubic (α δ μ risk vx) (β δ μ risk vv) y := by
  rw [equilibrium_iff_fixed]
  have hd : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hm : 0 < δ * μ := mul_pos hδ hμ
  constructor
  · intro hf
    let y := (δ * μ) * q.inventory / (1 - δ)
    have hy : 0 < y := div_pos (mul_pos hm hq) hd
    have hy_eq : (1 - δ) * y = δ * μ * q.inventory := mul_div_cancel₀ _ hd.ne'
    have hD : denominator δ μ q = (1 - δ) * (1 + y) := by
      unfold denominator
      rw [← hy_eq]
      ring
    have hs : 0 < 1 + y := add_pos zero_lt_one hy
    have hi : q.intercept = δ * interest / ((1 - δ) * (1 + y)) := by
      apply (eq_div_iff (mul_pos hd hs).ne').mpr
      rw [mul_comm q.intercept, ← hD]
      exact hf.1
    have hfund : q.fundamental = y / (1 + y) := by
      apply (eq_div_iff hs.ne').mpr
      apply mul_left_cancel₀ hd.ne'
      calc
        (1 - δ) * (q.fundamental * (1 + y)) = denominator δ μ q * q.fundamental := by
          rw [hD]
          ring
        _ = δ * μ * q.inventory := hf.2.1
        _ = (1 - δ) * y := hy_eq.symm
    have hinv : q.inventory = (1 - δ) * y / (δ * μ) := by
      apply (eq_div_iff hm.ne').mpr
      rw [mul_comm q.inventory, hy_eq]
    have hqeq : q = scaledQuote δ μ interest y := by
      cases q
      simpa only [scaledQuote, Quote.mk.injEq] using And.intro hi (And.intro hfund hinv)
    refine ⟨y, hy, hqeq, (scaled_fixed_iff (interest := interest) hd.ne' hm.ne' hy).mp ?_⟩
    rwa [← hqeq]
  · rintro ⟨y, hy, rfl, hc⟩
    exact (scaled_fixed_iff hd.ne' hm.ne' hy).mpr hc

private def cubicResidual (b y : ℝ) : ℝ := (1 + y) ^ 3 - b * y

private theorem cubic_one_iff (b y : ℝ) : cubic 1 b y ↔ cubicResidual b y = 0 := by
  unfold cubic cubicResidual
  constructor <;> intro h <;> linear_combination h

private theorem threshold_factor (y : ℝ) :
    cubicResidual (27 / 4) y = (y + 4) * (y - 1 / 2) ^ 2 := by
  unfold cubicResidual
  ring

private theorem threshold_lower_bound (b y : ℝ) (hy : 0 < y) (hc : cubic 1 b y) :
    27 / 4 ≤ b := by
  have hr := (cubic_one_iff b y).mp hc
  have hfactor : (y + 4) * (y - 1 / 2) ^ 2 = (b - 27 / 4) * y := calc
    _ = cubicResidual (27 / 4) y := (threshold_factor y).symm
    _ = _ := by
      unfold cubicResidual at hr ⊢
      linear_combination hr
  have hnonneg : 0 ≤ (y + 4) * (y - 1 / 2) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [hfactor] at hnonneg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hnonneg hy)

private theorem threshold_root (y : ℝ) (hy : 0 < y) :
    cubic 1 (27 / 4) y ↔ y = 1 / 2 := by
  have hy4 : 0 < y + 4 := by linarith
  rw [cubic_one_iff, threshold_factor]
  simp [hy4.ne', sub_eq_zero]

private theorem roots_above_threshold (b : ℝ) (hb : 27 / 4 < b) :
    (∃ y, 0 < y ∧ y < 1 / 2 ∧ cubic 1 b y) ∧
      (∃ y, 1 / 2 < y ∧ cubic 1 b y) := by
  have hcont : Continuous (cubicResidual b) := by
    unfold cubicResidual
    fun_prop
  have hzero : 0 < cubicResidual b 0 := by norm_num [cubicResidual]
  have hmid : cubicResidual b (1 / 2) < 0 := by
    norm_num [cubicResidual]
    linarith
  let R := b + 1
  have hR : 1 / 2 < R := by
    dsimp [R]
    linarith
  have hRpos : 0 < R := by linarith
  have hlarge : 0 < cubicResidual b R := by
    have hgap : R - b = 1 := by
      dsimp [R]
      ring
    calc
      0 < R := hRpos
      _ = R * (R - b) := by rw [hgap, mul_one]
      _ ≤ cubicResidual b R := by
        unfold cubicResidual
        nlinarith only [sq_nonneg R, pow_nonneg hRpos.le 3, hRpos.le]
  obtain ⟨y, hy, hroot⟩ :=
    intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont.continuousOn
      (show (0 : ℝ) ∈ Ioo (cubicResidual b (1 / 2)) (cubicResidual b 0) from ⟨hmid, hzero⟩)
  obtain ⟨z, hz, hzroot⟩ := intermediate_value_Ioo hR.le hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo (cubicResidual b (1 / 2)) (cubicResidual b R) from ⟨hmid, hlarge⟩)
  exact ⟨⟨y, hy.1, hy.2, (cubic_one_iff b y).mpr hroot⟩,
    ⟨z, hz.1, (cubic_one_iff b z).mpr hzroot⟩⟩

private theorem roots_iff_threshold (b : ℝ) :
    (∃ y, 0 < y ∧ cubic 1 b y) ↔ 27 / 4 ≤ b := by
  constructor
  · rintro ⟨y, hy, hc⟩
    exact threshold_lower_bound b y hy hc
  · intro hb
    rcases hb.eq_or_lt with h | h
    · subst b
      exact ⟨1 / 2, by norm_num, (threshold_root (1 / 2) (by norm_num)).mpr rfl⟩
    · obtain ⟨y, hy, _, hc⟩ := (roots_above_threshold b h).1
      exact ⟨y, hy, hc⟩

private theorem no_third_positive_root (b u v w : ℝ) (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hcu : cubic 1 b u) (hcv : cubic 1 b v) : ¬ cubic 1 b w := by
  intro hcw
  have hpair (s t : ℝ) (hst : s < t) (hs : cubic 1 b s) (ht : cubic 1 b t) :
      t ^ 2 + t * s + s ^ 2 + 3 * (t + s) + 3 = b := by
    have hs' := (cubic_one_iff b s).mp hs
    have ht' := (cubic_one_iff b t).mp ht
    have hprod : (t - s) * (t ^ 2 + t * s + s ^ 2 + 3 * (t + s) + 3 - b) = 0 := by
      unfold cubicResidual at hs' ht'
      linear_combination ht' - hs'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hst.ne'))
  have huv' := hpair u v huv hcu hcv
  have hvw' := hpair v w hvw hcv hcw
  have hpos : 0 < (w - u) * (w + u + v + 3) :=
    mul_pos (sub_pos.mpr (huv.trans hvw)) (by linarith)
  have heq : (w - u) * (w + u + v + 3) = 0 := by
    linear_combination hvw' - huv'
  exact hpos.ne' heq

theorem OMA.solution : type_of% @OMA.S_mo_57284.main := by
  refine ⟨quoteMoments, backwardQuote, equilibrium_iff_fixed, constantQuote, positiveEquilibria,
    roots_iff_threshold, threshold_root, roots_above_threshold, no_third_positive_root, ?_⟩
  intro interest
  have heq (y : ℝ) (hy : 0 < y) (hc : cubic (2 / 7) (36 / 7) y) :
      equilibrium (1 / 2) 1 1 interest (18 / 7) (5 / 14) (scaledQuote (1 / 2) 1 interest y) := by
    apply (equilibrium_iff_fixed (1 / 2) 1 1 interest (18 / 7) (5 / 14) _).mpr
    apply (scaled_fixed_iff (by norm_num) (by norm_num) hy).mpr
    norm_num [α, β] at hc ⊢
    exact hc
  refine ⟨heq (1 / 2) (by norm_num) (by norm_num [cubic]),
    heq 1 (by norm_num) (by norm_num [cubic]), ?_, ?_, ?_⟩ <;> norm_num [scaledQuote]
