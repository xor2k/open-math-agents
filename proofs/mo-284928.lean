import OMAStatements.S_mo_284928

namespace OMA_Mo284928
open Set Filter OMA.S_mo_284928
open scoped Topology

private lemma rpow_dist {a u v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |u ^ a - v ^ a| ≤ |u - v| ^ a := by
  have step : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      |y ^ a - x ^ a| ≤ |y - x| ^ a := by
    intro x y hx hxy
    have hr := Real.rpow_add_le_add_rpow hx (sub_nonneg.mpr hxy) ha ha'
    rw [add_sub_cancel] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy ha)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  rcases le_total v u with h | h
  · exact step hv h
  · rw [abs_sub_comm (u ^ a), abs_sub_comm u]
    exact step hu h

private def clip (y : ℝ) : ℝ := min (max y 0) 1

private noncomputable def outer (y : ℝ) : ℝ := clip y ^ (1 / 2 : ℝ)

private lemma outer_holder {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) :
    Holder β univ outer := by
  have hclip : LipschitzWith 1 clip :=
    (LipschitzWith.id.max_const (0 : ℝ)).min_const 1
  have hnn (y : ℝ) : 0 ≤ clip y := le_min (le_max_right _ _) zero_le_one
  have hle (y : ℝ) : clip y ≤ 1 := min_le_right _ _
  refine ⟨1, zero_le_one, ?_⟩
  intro s _ t _
  rw [one_mul]
  have hc : |clip t - clip s| ≤ |t - s| := by
    simpa [Real.dist_eq] using hclip.dist_le_mul t s
  change |clip t ^ (1 / 2 : ℝ) - clip s ^ (1 / 2 : ℝ)| ≤ _
  rcases eq_or_ne t s with rfl | hts
  · simp [Real.zero_rpow hβ.ne']
  rcases le_total |t - s| 1 with h | h
  · exact (rpow_dist (by norm_num) (by norm_num) (hnn t) (hnn s)).trans
      ((Real.rpow_le_rpow (abs_nonneg _) hc (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hts)) h hβ'.le))
  · have hb (y : ℝ) : 0 ≤ clip y ^ (1 / 2 : ℝ) ∧ clip y ^ (1 / 2 : ℝ) ≤ 1 :=
      ⟨Real.rpow_nonneg (hnn y) _, Real.rpow_le_one (hnn y) (hle y) (by norm_num)⟩
    exact (abs_le.mpr ⟨by linarith [(hb t).1, (hb s).2],
      by linarith [(hb t).2, (hb s).1]⟩).trans (Real.one_le_rpow h hβ.le)

private lemma sq_rpow (h : ℝ) (hh : 0 ≤ h) (a : ℝ) :
    (h ^ a) ^ 2 = h ^ (2 * a) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hh, mul_comm a]

private lemma rough_lift {a : ℝ} {x : ℝ → ℝ} (hx : Continuous x)
    (hh : Holder a (Icc 0 3) x) :
    Rough a x (fun s t => (x t - x s) ^ 2 / 2) := by
  refine ⟨hx.continuousOn, hh, fun s u t => by ring, ?_⟩
  rcases hh with ⟨K, hK, h⟩
  refine ⟨K ^ 2 / 2, by positivity, fun s hs t ht => ?_⟩
  have hsquare : |x t - x s| ^ 2 ≤ (K * |t - s| ^ a) ^ 2 := by
    gcongr
    exact h s hs t ht
  calc
    |(x t - x s) ^ 2 / 2| = |x t - x s| ^ 2 / 2 := by
      rw [abs_of_nonneg (by positivity), sq_abs]
    _ ≤ (K * |t - s| ^ a) ^ 2 / 2 := by linarith
    _ = K ^ 2 / 2 * |t - s| ^ (2 * a) := by
      rw [mul_pow, sq_rpow _ (abs_nonneg _)]; ring

private lemma outer_integral_bounds {a : ℝ} (ha : 0 < a) {x : ℝ → ℝ}
    (hc : Continuous x) (hx : ∀ t ∈ Icc (0 : ℝ) 1, x t = 1 + t ^ a)
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1 / 2) :
    h ^ (1 / 2 : ℝ) ≤ outer (∫ t in (0 : ℝ)..h, x t) ∧
    outer (∫ t in (0 : ℝ)..h, x t) ≤ 2 * h ^ (1 / 2 : ℝ) := by
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) : 1 ≤ x t ∧ x t ≤ 2 := by
    rw [hx t ⟨ht.1, by linarith [ht.2]⟩]
    have hp := Real.rpow_nonneg ht.1 a
    have hp' := Real.rpow_le_one ht.1 (show t ≤ 1 by linarith [ht.2]) ha.le
    constructor <;> linarith
  let B := ∫ t in (0 : ℝ)..h, x t
  have hlo : h ≤ B := by
    simpa [B, intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hh
        (continuous_const.intervalIntegrable 0 h) (hc.intervalIntegrable 0 h) (fun t ht => (hb t ht).1))
  have hhi : B ≤ 2 * h := by
    simpa [B, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      (intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hh
        (hc.intervalIntegrable 0 h) (continuous_const.intervalIntegrable 0 h) (fun t ht => (hb t ht).2))
  change h ^ (1 / 2 : ℝ) ≤ outer B ∧ outer B ≤ 2 * h ^ (1 / 2 : ℝ)
  rw [outer, clip, max_eq_left (hh.trans hlo), min_eq_left (by linarith : B ≤ 1)]
  refine ⟨Real.rpow_le_rpow hh hlo (by norm_num), ?_⟩
  calc
    B ^ (1 / 2 : ℝ) ≤ (2 * h) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (hh.trans hlo) hhi (by norm_num)
    _ = (2 : ℝ) ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hh
    _ ≤ 2 * h ^ (1 / 2 : ℝ) := by
      gcongr
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _

private lemma small_power {q : ℝ} (hq : 0 < q) :
    Tendsto (fun h : ℝ => h ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Real.zero_rpow hq.ne'] using
    ((Real.continuous_rpow_const hq.le).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private lemma obstruction {a q d K : ℝ} {Y : ℝ → ℝ}
    (ha : a < 1 / 2) (hq : 1 / 2 < q)
    (hY : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ^ (1 / 2 : ℝ) ≤ Y h ∧ Y h ≤ 2 * h ^ (1 / 2 : ℝ))
    (hE : ∀ᶠ h in 𝓝[>] (0 : ℝ), |Y h - d * h ^ a| ≤ K * h ^ q) : False := by
  have hp : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hD : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      |d| ≤ 2 * h ^ (1 / 2 - a) + K * h ^ (q - a) := by
    filter_upwards [hp, hY, hE] with h hh hy he
    have hy' := (Real.rpow_nonneg hh.le (1 / 2)).trans hy.1
    have ht := abs_sub (Y h) (Y h - d * h ^ a)
    rw [sub_sub_cancel, abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.le a),
      abs_of_nonneg hy'] at ht
    have hv : |d| * h ^ a ≤ 2 * h ^ (1 / 2 : ℝ) + K * h ^ q := by linarith [hy.2]
    have hd := (le_div_iff₀ (Real.rpow_pos_of_pos hh a)).2 hv
    simpa only [add_div, mul_div_assoc, ← Real.rpow_sub hh] using hd
  have ht (r L : ℝ) (hr : 0 < r) :
      Tendsto (fun h : ℝ => L * h ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (small_power hr).const_mul L
  have htD : Tendsto (fun h : ℝ => 2 * h ^ (1 / 2 - a) + K * h ^ (q - a))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using
      (ht (1 / 2 - a) 2 (by linarith)).add (ht (q - a) K (by linarith))
  have hd : d = 0 := abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htD hD)
  have hlast : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ K * h ^ (q - 1 / 2) := by
    filter_upwards [hp, hY, hE] with h hh hy he
    rw [hd, zero_mul, sub_zero, abs_of_nonneg ((Real.rpow_nonneg hh.le _).trans hy.1)] at he
    have hmul := hy.1.trans he
    have hout := (le_div_iff₀ (Real.rpow_pos_of_pos hh (1 / 2))).2
      (show 1 * h ^ (1 / 2 : ℝ) ≤ K * h ^ q by simpa only [one_mul] using hmul)
    simpa only [mul_div_assoc, ← Real.rpow_sub hh] using hout
  exact one_pos.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds
    (ht (q - 1 / 2) K (sub_pos.mpr hq)) hlast)

private lemma defect {x Y D I : ℝ → ℝ} {p C : ℝ}
    (hE : ∀ s ∈ Icc (0 : ℝ) 3, ∀ t ∈ Icc (0 : ℝ) 3, s < t →
      |I t - I s - Y s * (x t - x s) - D s * ((x t - x s) ^ 2 / 2)| ≤ C * (t - s) ^ p)
    {s u t : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) (hu : u ∈ Icc (0 : ℝ) 3)
    (ht : t ∈ Icc (0 : ℝ) 3) (hsu : s < u) (hut : u < t) :
    |(Y u - Y s - D s * (x u - x s)) * (x t - x u) +
        (D u - D s) * ((x t - x u) ^ 2 / 2)| ≤
      C * (u - s) ^ p + C * (t - u) ^ p + C * (t - s) ^ p := by
  let E (v w : ℝ) :=
    I w - I v - Y v * (x w - x v) - D v * ((x w - x v) ^ 2 / 2)
  have heq : (Y u - Y s - D s * (x u - x s)) * (x t - x u) +
      (D u - D s) * ((x t - x u) ^ 2 / 2) = E s t - (E s u + E u t) := by
    dsimp [E]
    ring
  rw [heq]
  calc
    |E s t - (E s u + E u t)| ≤ |E s t| + |E s u| + |E u t| := by
      linarith [abs_sub (E s t) (E s u + E u t), abs_add_le (E s u) (E u t)]
    _ ≤ _ := by
      linarith [show |E s t| ≤ C * (t - s) ^ p from hE s hs t ht (hsu.trans hut),
        show |E s u| ≤ C * (u - s) ^ p from hE s hs u hu hsu,
        show |E u t| ≤ C * (t - u) ^ p from hE u hu t ht hut]

private lemma expansion_remainder {a : ℝ} {x Y : ℝ → ℝ}
    (ha : 0 < a) (hx : ∀ t ∈ Icc (0 : ℝ) 1, x t = 1 + t ^ a) (hy0 : Y 0 = 0)
    (hexp : Expansion x Y (fun s t => (x t - x s) ^ 2 / 2)) :
    ∃ d q K : ℝ, 1 - a < q ∧
      ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), |Y h - d * h ^ a| ≤ K * h ^ q := by
  rcases hexp with ⟨D, I, _, p, C, hp, _, hE⟩
  let k (m : ℝ) := m ^ (1 / a)
  have hk (m : ℝ) (hm : 1 < m) : 1 < k m := by
    simpa [k] using Real.rpow_lt_rpow zero_le_one hm (one_div_pos.mpr ha)
  have hka (m : ℝ) (hm : 1 < m) : (k m) ^ a = m := by
    dsimp [k]
    rw [← Real.rpow_mul (by linarith : 0 ≤ m),
      show 1 / a * a = 1 by field_simp, Real.rpow_one]
  let K (m : ℝ) := C * (1 + (k m - 1) ^ p + (k m) ^ p)
  refine ⟨D 0, p - a, 2 * K 2 + K 3 / 2, by linarith, ?_⟩
  have hk2 := hk 2 (by norm_num)
  have hk3 := hk 3 (by norm_num)
  have hsmall : 0 < min (1 / k 2) (1 / k 3) :=
    lt_min (one_div_pos.mpr (by linarith)) (one_div_pos.mpr (by linarith))
  filter_upwards [Ioo_mem_nhdsGT hsmall] with h hh
  have h2 : k 2 * h ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < k 2)).1 (hh.2.le.trans (min_le_left _ _))
  have h3 : k 3 * h ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < k 3)).1 (hh.2.le.trans (min_le_right _ _))
  let U := Y h - D 0 * h ^ a
  let V := (D h - D 0) * (h ^ a) ^ 2 / 2
  have step (m : ℝ) (hm : 1 < m) (ht : k m * h ≤ 1) :
      |(m - 1) * (U * h ^ a) + (m - 1) ^ 2 * V| ≤ K m * h ^ p := by
    have hk' := hk m hm
    have hht : h < k m * h := by nlinarith [mul_pos (sub_pos.mpr hk') hh.1]
    have hx0 : x 0 = 1 := by
      simpa [Real.zero_rpow ha.ne'] using hx 0 ⟨le_rfl, zero_le_one⟩
    have hxh := hx h ⟨hh.1.le, hht.le.trans ht⟩
    have hxt := hx (k m * h) ⟨by linarith [hh.1], ht⟩
    have hpow : (k m * h) ^ a = m * h ^ a := by
      rw [Real.mul_rpow (by linarith : 0 ≤ k m) hh.1.le, hka m hm]
    rw [hpow] at hxt
    have hd := defect hE (s := 0) (u := h) (t := k m * h)
      ⟨le_rfl, by norm_num⟩ ⟨hh.1.le, by linarith⟩ ⟨by linarith [hh.1], by linarith⟩ hh.1 hht
    rw [hx0, hxh, hxt, hy0] at hd
    simp only [zero_mul, sub_zero] at hd
    rw [show k m * h - h = (k m - 1) * h by ring,
      Real.mul_rpow (sub_nonneg.mpr hk'.le) hh.1.le,
      Real.mul_rpow (by linarith : 0 ≤ k m) hh.1.le] at hd
    convert hd using 1 <;> first | (congr 1; dsimp [U, V]; ring) | (dsimp [K]; ring)
  have hs2 : |U * h ^ a + V| ≤ K 2 * h ^ p := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, one_pow]
      using step 2 (by norm_num) h2
  have hs3 : |2 * (U * h ^ a) + 4 * V| ≤ K 3 * h ^ p := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num]
      using step 3 (by norm_num) h3
  have hbound : |U * h ^ a| ≤ (2 * K 2 + K 3 / 2) * h ^ p := by
    have hr : U * h ^ a = 2 * (U * h ^ a + V) - (2 * (U * h ^ a) + 4 * V) / 2 := by ring
    calc
      |U * h ^ a| ≤ 2 * |U * h ^ a + V| + |2 * (U * h ^ a) + 4 * V| / 2 := by
        conv_lhs => rw [hr]
        simpa [abs_mul, abs_div] using
          (abs_sub (2 * (U * h ^ a + V)) ((2 * (U * h ^ a) + 4 * V) / 2))
      _ ≤ _ := by nlinarith only [hs2, hs3]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.1.le a)] at hbound
  have hd := (le_div_iff₀ (Real.rpow_pos_of_pos hh.1 a)).2 hbound
  simpa only [U, mul_div_assoc, ← Real.rpow_sub hh.1] using hd

end OMA_Mo284928

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_284928.main := by
  open Set Filter OMA.S_mo_284928 OMA_Mo284928 in
  intro a ha1 ha2
  have ha : 0 < a := by linarith
  let b := fun t : ℝ => 1 + (max t 0) ^ a
  refine ⟨b, outer, ?_⟩
  intro g hgc hg hg0
  let x := fun t => b t + g t
  let Y := fun t => outer (∫ s in (0 : ℝ)..t, x s)
  change Rough a x (fun s t => (x t - x s) ^ 2 / 2) ∧
    (∀ β : ℝ, 0 < β → β < 1 / 2 → Holder β univ outer) ∧
    ¬ Controlled a x Y ∧ ¬ Expansion x Y (fun s t => (x t - x s) ^ 2 / 2)
  have hxc : Continuous x := (continuous_const.add
    ((Real.continuous_rpow_const ha.le).comp (continuous_id.max continuous_const))).add hgc
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x t = 1 + t ^ a := by
    dsimp [x, b]
    rw [max_eq_left ht.1, hg0 t ⟨ht.1, by linarith [ht.2]⟩, add_zero]
  have hx0 : x 0 = 1 := by
    simpa [Real.zero_rpow ha.ne'] using hx 0 ⟨le_rfl, zero_le_one⟩
  have hY0 : Y 0 = 0 := by
    simp [Y, outer, clip]
  have hY : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      h ^ (1 / 2 : ℝ) ≤ Y h ∧ Y h ≤ 2 * h ^ (1 / 2 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
    exact outer_integral_bounds ha hxc hx hh.1.le hh.2.le
  refine ⟨rough_lift hxc ?_, fun _ => outer_holder, ?_, ?_⟩
  · rcases hg with ⟨C, hC, hg⟩
    refine ⟨1 + C, by positivity, fun s hs t ht => ?_⟩
    have hb : |(max t 0) ^ a - (max s 0) ^ a| ≤ |t - s| ^ a :=
      (rpow_dist ha.le (by linarith) (le_max_right _ _) (le_max_right _ _)).trans
        (Real.rpow_le_rpow (abs_nonneg _) (abs_max_sub_max_le_abs t s 0) ha.le)
    have hsub : x t - x s = ((max t 0) ^ a - (max s 0) ^ a) + (g t - g s) := by
      dsimp [x, b]
      ring
    rw [hsub]
    exact (abs_add_le _ _).trans ((add_le_add hb (hg s hs t ht)).trans_eq (by ring))
  · rintro ⟨D, _, C, _, hD⟩
    apply obstruction (d := D 0) (K := C) ha2 (show 1 / 2 < 2 * a by linarith) hY
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
    have he := hD 0 ⟨le_rfl, by norm_num⟩ h ⟨hh.1.le, by linarith [hh.2]⟩ hh.1
    rw [hY0, hx0, hx h ⟨hh.1.le, hh.2.le⟩] at he
    simpa only [zero_mul, sub_zero, add_sub_cancel_left] using he
  · intro hE
    obtain ⟨d, q, K, hq, hE'⟩ := expansion_remainder ha hx hY0 hE
    exact obstruction ha2 (by linarith : 1 / 2 < q) hY hE'
