import OMAStatements.S_arxiv_1803_10224
import Mathlib.Tactic.LinearCombination

open Filter Asymptotics
open scoped Topology

private lemma complex_sqrt_sq (z : ℂ) : (z ^ (2⁻¹ : ℂ)) ^ (2 : ℕ) = z :=
  Complex.cpow_nat_inv_pow z (by decide)

private lemma cusp_ratio {z r s : ℂ} (hz : z - 1 ≠ 0) (hrs : r + s ≠ 0) :
    z / (z - 1) = (r - s) / (r + s) ↔ r = (1 - 2 * z) * s := by
  rw [div_eq_div_iff hz hrs]
  constructor <;> intro h <;> linear_combination h

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10224.main := by
  intro j A d hd hA hj
  let l := 𝓝[≠] (0 : ℂ)
  let k (q : ℂ) := 1 + q * A q
  let t (q : ℂ) := q / k q
  let w (q : ℂ) := (1 - t q) ^ (2⁻¹ : ℂ)
  let x (q : ℂ) := (1 - w q) / 2
  let s (q : ℂ) := j q ^ (2⁻¹ : ℂ)
  let r (q : ℂ) := w q * s q
  have hq : Tendsto (fun q : ℂ => q) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hq₀ : ∀ᶠ q in l, q ≠ 0 := self_mem_nhdsWithin
  have hAlim : Tendsto A l (𝓝 (A 0)) := hA.tendsto.mono_left nhdsWithin_le_nhds
  have hone : Tendsto (fun _ : ℂ => (1 : ℂ)) l (𝓝 1) := tendsto_const_nhds
  have hk : Tendsto k l (𝓝 1) := by
    simpa only [zero_mul, add_zero] using hone.add (hq.mul hAlim)
  have hk₀ := hk.eventually_ne one_ne_zero
  have ht : Tendsto t l (𝓝 0) := by
    simpa only [Pi.div_def, zero_div, t] using hq.div hk one_ne_zero
  have hw : Tendsto w l (𝓝 1) := by
    have harg : Tendsto (fun q => 1 - t q) l (𝓝 1) := by
      simpa only [sub_zero] using hone.sub ht
    simpa only [Function.comp_def, Complex.one_cpow, w] using
      (continuousAt_cpow_const (b := (2⁻¹ : ℂ))
        Complex.one_mem_slitPlane).tendsto.comp harg
  have hx : Tendsto x l (𝓝 0) := by
    simpa only [sub_self, zero_div] using (hone.sub hw).div_const (2 : ℂ)
  have hwsq (q : ℂ) : w q ^ (2 : ℕ) = 1 - t q := complex_sqrt_sq _
  have hquad (q : ℂ) : x q * (1 - x q) = t q / 4 := by
    dsimp only [x]
    linear_combination -(1 / 4 : ℂ) * hwsq q
  have hnorm : ∀ᶠ q in l, j q * t q = d ∧ j q ≠ 0 := by
    filter_upwards [hj, hq₀, hk₀] with q hjq hq_ne hk_ne
    have hprod : j q * t q = d := by
      rw [hjq]
      change d * (q⁻¹ + A q) * (q / k q) = d
      field_simp [hq_ne, hk_ne]
      dsimp only [k]
    have hprod_ne : j q * t q ≠ 0 := by rwa [hprod]
    exact ⟨hprod, (mul_ne_zero_iff.mp hprod_ne).1⟩

  -- Rationalizing the branch gives a bounded multiple of q.
  let b (q : ℂ) := 2 * (1 + w q) * k q
  have hb : Tendsto b l (𝓝 4) := by
    simpa only [one_add_one_eq_two, mul_one, show (2 : ℂ) * 2 = 4 by norm_num] using
      ((hone.add hw).const_mul (2 : ℂ)).mul hk
  have hb₀ : (4 : ℂ) ≠ 0 := by norm_num
  have hrat : (fun q => q / b q) =ᶠ[l] x := by
    filter_upwards [hk₀, hb.eventually_ne hb₀] with q hk_ne hb_ne
    apply (div_eq_iff hb_ne).2
    have htk : t q * k q = q := div_mul_cancel₀ _ hk_ne
    dsimp only [x, b]
    linear_combination k q * hwsq q - htk
  have hx_big : x =O[l] fun q => q := by
    apply IsBigO.congr' ?_ hrat EventuallyEq.rfl
    simpa only [div_eq_mul_inv, mul_one] using
      (isBigO_refl (fun q : ℂ => q) l).mul ((hb.inv₀ hb₀).isBigO_one ℂ)
  have hcoef : Tendsto (fun q => A q / (4 * k q)) l (𝓝 (A 0 / 4)) := by
    simpa only [Pi.div_def, mul_one] using
      hAlim.div (hk.const_mul (4 : ℂ)) (mul_ne_zero hb₀ one_ne_zero)
  have hcorrection : (fun q => q ^ (2 : ℕ) * (A q / (4 * k q))) =O[l]
      fun q => q ^ (2 : ℕ) := by
    simpa only [mul_one] using
      (isBigO_refl (fun q : ℂ => q ^ (2 : ℕ)) l).mul (hcoef.isBigO_one ℂ)
  refine ⟨x, r, s, ?_, ?_, ?_⟩
  · refine ((hx_big.pow 2).sub hcorrection).congr' ?_ EventuallyEq.rfl
    filter_upwards [hk₀] with q hk_ne
    have hdiff : t q / 4 = q / 4 - q ^ (2 : ℕ) * (A q / (4 * k q)) := by
      change q / k q / 4 = _
      field_simp [hk_ne]
      dsimp only [k]
      ring
    linear_combination -hquad q - hdiff
  · have hsum : Tendsto (fun q => 1 + w q) l (𝓝 2) := by
      simpa only [one_add_one_eq_two] using hone.add hw
    filter_upwards [hnorm, hx.eventually_ne zero_ne_one,
      hsum.eventually_ne (by norm_num : (2 : ℂ) ≠ 0)] with q ⟨hjt, hj_ne⟩ hx_ne hw_ne
    have hssq : s q ^ (2 : ℕ) = j q := complex_sqrt_sq _
    have hs_ne : s q ≠ 0 := by
      intro hs_zero
      exact hj_ne (by simpa [hs_zero] using hssq.symm)
    have hrs_ne : r q + s q ≠ 0 := by
      change w q * s q + s q ≠ 0
      rw [show w q * s q + s q = (1 + w q) * s q by ring]
      exact mul_ne_zero hw_ne hs_ne
    have hx_sub : x q - 1 ≠ 0 := sub_ne_zero.mpr hx_ne
    refine ⟨?_, hssq, hx_sub, hrs_ne, (cusp_ratio hx_sub hrs_ne).2 ?_⟩
    · change (w q * s q) ^ (2 : ℕ) = j q - d
      rw [mul_pow, hwsq, hssq]
      linear_combination -hjt
    · dsimp only [r, x]
      ring
  · intro y r' s' hy hyroots
    have hlim : Tendsto (fun q => 1 - y q - x q) l (𝓝 1) := by
      simpa only [sub_zero] using (hone.sub hy).sub hx
    filter_upwards [hnorm, hyroots, hlim.eventually_ne one_ne_zero] with q
      ⟨hjt, hj_ne⟩ ⟨hr', hs', hy_ne, hrs', hratio⟩ hsum_ne
    rw [(cusp_ratio hy_ne hrs').1 hratio, mul_pow, hs'] at hr'
    have hpoly : j q * (y q * (1 - y q) - t q / 4) = 0 := by
      linear_combination -(1 / 4 : ℂ) * hr' - (1 / 4 : ℂ) * hjt
    have hyquad := sub_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hj_ne)
    have hfactor : (y q - x q) * (1 - y q - x q) = 0 := by
      linear_combination hyquad - hquad q
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hsum_ne)
