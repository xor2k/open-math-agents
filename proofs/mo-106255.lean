import OMAStatements.S_mo_106255

open MeasureTheory

namespace OMA.Mo106255Aux

private theorem pointwise_unit (q x y : ℝ) (hq : 1 ≤ q) (hq' : q ≤ 5 / 4) :
    (1 - 4 * q * (q - 1)^2) * (x^2 + 1)^q + 2 * q * (y - 1) ≤
      (x^2 + y^2)^q := by
  let F : ℝ := x^2 + 1
  let G : ℝ := x^2 + y^2
  let w : ℝ := F ^ (q - 1)
  let k : ℝ := 2 * (q - 1) * Real.sqrt F
  have hF : 1 ≤ F := by dsimp [F]; linarith [sq_nonneg x]
  have hF' : 0 < F := by linarith
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hw : 1 ≤ w := Real.one_le_rpow hF (by linarith)
  have hwF : w * F = F ^ q := by
    rw [show q = (q - 1) + 1 by ring, Real.rpow_add hF', Real.rpow_one]
  have hs : 0 ≤ Real.sqrt F := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt F)^2 = F := Real.sq_sqrt hF'.le
  have hwk : w - 1 ≤ k := by
    have h := rpow_one_add_le_one_add_mul_self
      (s := Real.sqrt F - 1) (p := 2 * (q - 1)) (by linarith) (by linarith) (by linarith)
    rw [show 1 + (Real.sqrt F - 1) = Real.sqrt F by ring] at h
    have heq : (Real.sqrt F) ^ (2 * (q - 1)) = w := by
      rw [Real.rpow_mul hs, Real.rpow_two, hs2]
    rw [heq] at h
    dsimp [k]
    linarith
  have hk2 : k^2 = 4 * (q - 1)^2 * F := by
    dsimp [k]
    rw [mul_pow, mul_pow, hs2]
    ring
  have hcomp : 0 ≤ w * (y - 1)^2 + 2 * (w - 1) * (y - 1) + w * k^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hw (sq_nonneg (y - 1))
    have h₂ := mul_le_mul_of_nonneg_right hw (sq_nonneg k)
    have h₃ := pow_le_pow_left₀ (show 0 ≤ w - 1 by linarith) hwk 2
    nlinarith only [h₁, h₂, h₃, sq_nonneg (y - 1 + (w - 1))]
  have htan : F^q + q * w * (G - F) ≤ G^q := by
    have h := mul_le_mul_of_nonneg_right
      (one_add_mul_self_le_rpow_one_add (s := G / F - 1)
        (by linarith [div_nonneg hG hF'.le]) hq) (Real.rpow_nonneg hF'.le q)
    rw [show 1 + (G / F - 1) = G / F by ring, ← Real.mul_rpow (div_nonneg hG hF'.le) hF'.le,
      div_mul_cancel₀ G hF'.ne', ← hwF] at h
    have heq : (1 + q * (G / F - 1)) * (w * F) =
        w * F + q * w * (G - F) := by
      field_simp
    rw [← hwF]
    rwa [heq] at h
  change (1 - 4 * q * (q - 1)^2) * F^q + 2 * q * (y - 1) ≤ G^q
  apply le_trans _ htan
  have hm := mul_nonneg (show 0 ≤ q by linarith) hcomp
  rw [hk2] at hm
  rw [← hwF]
  dsimp [F, G] at *
  nlinarith only [hm]

private theorem pointwise (q x y a : ℝ) (hq : 1 ≤ q) (hq' : q ≤ 5 / 4) :
    (1 - 4 * q * (q - 1)^2) * (x^2 + a^2)^q +
        (2 * q * (a^2)^q / a) * (y - a) ≤ (x^2 + y^2)^q := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, div_zero, zero_mul]
    have hk : 0 ≤ 4 * q * (q - 1)^2 := by positivity
    calc
      (1 - 4 * q * (q - 1)^2) * (x^2)^q ≤ 1 * (x^2)^q :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (x^2 + y^2)^q := by
        rw [one_mul]
        exact Real.rpow_le_rpow (sq_nonneg x) (le_add_of_nonneg_right (sq_nonneg y))
          (by linarith)
  have heq (b : ℝ) : ((x / a)^2 + (b / a)^2)^q * (a^2)^q = (x^2 + b^2)^q := by
    rw [← Real.mul_rpow (by positivity) (sq_nonneg a)]
    congr 1
    field_simp
  have h := mul_le_mul_of_nonneg_right (pointwise_unit q (x / a) (y / a) hq hq')
    (Real.rpow_nonneg (sq_nonneg a) q)
  rw [heq] at h
  have hh : ((x / a)^2 + 1)^q * (a^2)^q = (x^2 + a^2)^q := by
    simpa [ha] using heq a
  rw [add_mul, mul_assoc (1 - 4 * q * (q - 1)^2), hh] at h
  have hcorr : (2 * q * (y / a - 1)) * (a^2)^q =
      (2 * q * (a^2)^q / a) * (y - a) := by
    field_simp
  rwa [hcorr] at h

private theorem memLp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 0 ≤ q) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal (2 * q)) μ) :
    MemLp (fun x => (f x)^2) (ENNReal.ofReal q) μ := by
  have h := hf.norm_rpow_div 2
  rw [mul_comm, ENNReal.ofReal_mul hq, ENNReal.ofReal_ofNat,
    ENNReal.mul_div_cancel_right (by norm_num) (by simp)] at h
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private theorem bound (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ 5 / 4) :
    OMA.S_mo_106255.TwoFunctionBound q (1 + 16 * (q - 1)^2) := by
  let C : ℝ := 1 + 16 * (q - 1)^2
  let K : ℝ := 4 * q * (q - 1)^2
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (q - 1)]
  have hq0 : 0 < q := by linarith
  refine ⟨by linarith, ?_⟩
  intro Ω _ _ μ _ f g hf hg
  let a : ℝ := ∫ z, g z ∂μ
  let F : Ω → ℝ := fun z => (f z)^2 + a^2
  let G : Ω → ℝ := fun z => (f z)^2 + (g z)^2
  let L : Ω → ℝ := fun z => (2 * q * (a^2)^q / a) * (g z - a)
  have hF (z : Ω) : 0 ≤ F z := by dsimp [F]; positivity
  have hG (z : Ω) : 0 ≤ G z := by dsimp [G]; positivity
  have hFp : MemLp F (ENNReal.ofReal q) μ :=
    (memLp_sq hq0.le hf).add (memLp_const (a^2))
  have hGp : MemLp G (ENNReal.ofReal q) μ :=
    (memLp_sq hq0.le hf).add (memLp_sq hq0.le hg)
  have hFi : Integrable (fun z => (F z)^q) μ := by
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, abs_of_nonneg (hF _)]
      using hFp.integrable_norm_rpow'
  have hGi : Integrable (fun z => (G z)^q) μ := by
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, abs_of_nonneg (hG _)]
      using hGp.integrable_norm_rpow'
  have hgi : Integrable g μ := hg.integrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  have hLi : Integrable L μ :=
    (hgi.sub (integrable_const a)).const_mul _
  have hL : ∫ z, L z ∂μ = 0 := by
    dsimp [L]
    rw [integral_const_mul, integral_sub hgi (integrable_const a)]
    simp [integral_const, a]
  have hI := integral_mono_ae ((hFi.const_mul (1 - K)).add hLi) hGi
      (Filter.Eventually.of_forall fun z => pointwise q (f z) (g z) a hq hq')
  change (∫ z, (1 - K) * (F z)^q + L z ∂μ) ≤ _ at hI
  rw [integral_add (hFi.const_mul (1 - K)) hLi, integral_const_mul, hL, add_zero] at hI
  let A : ℝ := ∫ z, (F z)^q ∂μ
  let B : ℝ := ∫ z, (G z)^q ∂μ
  have hA : 0 ≤ A := integral_nonneg fun z => Real.rpow_nonneg (hF z) q
  have hB : 0 ≤ B := integral_nonneg fun z => Real.rpow_nonneg (hG z) q
  have ht : (q - 1)^2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg (show 0 ≤ q - 1 by linarith)
      (show 0 ≤ 5 / 4 - q by linarith)]
  have hK : K ≤ 8 * (q - 1)^2 := by
    dsimp [K]
    gcongr
    linarith
  have hK' : K ≤ 1 / 2 := by linarith
  have hprod : 1 ≤ C * (1 - K) := by
    dsimp [C]
    nlinarith only [hK, mul_nonneg (show 0 ≤ 16 * (q - 1)^2 by positivity)
      (show 0 ≤ 1 / 2 - K by linarith)]
  have hAB : A ≤ C ^ q * B := calc
    A = 1 * A := by ring
    _ ≤ (C * (1 - K)) * A := mul_le_mul_of_nonneg_right hprod hA
    _ = C * ((1 - K) * A) := by ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left hI (by linarith)
    _ ≤ C ^ q * B := by
      apply mul_le_mul_of_nonneg_right _ hB
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hq
  have hp : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq0
  change lpNorm F (ENNReal.ofReal q) μ ≤ C * lpNorm G (ENNReal.ofReal q) μ
  rw [lpNorm_eq_integral_norm_rpow_toReal hp (by simp) hFp.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hp (by simp) hGp.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  simp only [Real.norm_eq_abs, abs_of_nonneg (hF _), abs_of_nonneg (hG _)]
  change A ^ q⁻¹ ≤ C * B ^ q⁻¹
  calc
    A ^ q⁻¹ ≤ (C ^ q * B) ^ q⁻¹ := Real.rpow_le_rpow hA hAB (by positivity)
    _ = C * B ^ q⁻¹ := by
      have hC0 : 0 ≤ C := by linarith
      rw [Real.mul_rpow (Real.rpow_nonneg hC0 _) hB, ← Real.rpow_mul hC0,
        mul_inv_cancel₀ hq0.ne', Real.rpow_one]

end OMA.Mo106255Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106255.main) := by
  intro h
  obtain ⟨M, hM, δ, hδ, hlow⟩ := h.2
  let t : ℝ := min (δ / 2) (min (M / 32) (1 / 4))
  have ht : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have htδ : t ≤ δ / 2 := min_le_left _ _
  have htM : t ≤ M / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have htq : t ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hlin := hlow (1 + t) (by linarith) (by linarith) _
    (OMA.Mo106255Aux.bound (1 + t) (by linarith) (by linarith))
  have hle : M ≤ 16 * t := by
    apply (mul_le_mul_iff_left₀ ht).mp
    nlinarith only [hlin]
  linarith
