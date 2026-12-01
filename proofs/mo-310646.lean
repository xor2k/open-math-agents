import OMAStatements.S_mo_310646

/-!
# Eight equal-area pieces from four concurrent lines

We prove the bisection characterization and the 3A/8 to 5A/8 half-plane area bounds
using measurability and finite additivity of sector areas together with strict
monotonicity of the swept area on [0, 2π] via open balls inside any sector.
-/

namespace OMA.mo_310646

open MeasureTheory Set
open OMA.S_mo_310646

lemma angleFrom_mem_Ico (o : ℂ) (β : ℝ) (z : ℂ) :
    angleFrom o β z ∈ Ico 0 (2 * Real.pi) := by
  dsimp [angleFrom]
  set s := Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I)))
  have h1 : -Real.pi < s := Complex.neg_pi_lt_arg _
  have h2 : s ≤ Real.pi := Complex.arg_le_pi _
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith, by linarith⟩

lemma measurable_angleFrom (o : ℂ) (β : ℝ) : Measurable (angleFrom o β) := by
  have hf : Measurable (fun z : ℂ =>
      Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I)))) :=
    Complex.measurable_arg.comp
      ((continuous_id.sub continuous_const).mul continuous_const).measurable
  change Measurable (fun z => if 0 ≤ Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I)))
    then Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I)))
    else Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I))) + 2 * Real.pi)
  exact Measurable.ite (measurableSet_le measurable_const hf) hf (hf.add_const _)

lemma swept_eq_zero_of_le_zero (K : Set ℂ) (o : ℂ) (β : ℝ) {t : ℝ} (ht : t ≤ 0) :
    swept K o β t = 0 := by
  have h_empty : K ∩ (angleFrom o β ⁻¹' Iio t) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and,
      not_lt]
    intro _
    exact le_trans ht (angleFrom_mem_Ico o β z).1
  simp [swept, h_empty]

lemma swept_two_pi (K : Set ℂ) (o : ℂ) (β : ℝ) :
    swept K o β (2 * Real.pi) = volume.real K := by
  have h_eq : K ∩ (angleFrom o β ⁻¹' Iio (2 * Real.pi)) = K := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iio, and_iff_left_iff_imp]
    intro _
    exact (angleFrom_mem_Ico o β z).2
  simp [swept, h_eq]

lemma sectorArea_eq_sub {K : Set ℂ} (hK : IsCompact K) (o : ℂ) (β : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    sectorArea K o β a b = swept K o β b - swept K o β a := by
  have h_union : Iio b = Iio a ∪ Ico a b := by
    ext x
    simp only [mem_Iio, mem_union, mem_Ico]
    constructor
    · intro hx
      by_cases hxa : x < a
      · exact Or.inl hxa
      · exact Or.inr ⟨not_lt.mp hxa, hx⟩
    · rintro (hxa | ⟨_, hxb⟩)
      · exact lt_of_lt_of_le hxa hab
      · exact hxb
  have h_inter : K ∩ (angleFrom o β ⁻¹' Iio b) =
      (K ∩ (angleFrom o β ⁻¹' Iio a)) ∪ (K ∩ (angleFrom o β ⁻¹' Ico a b)) := by
    rw [h_union, preimage_union, inter_union_distrib_left]
  have h_disj : Disjoint (K ∩ (angleFrom o β ⁻¹' Iio a))
      (K ∩ (angleFrom o β ⁻¹' Ico a b)) := by
    rw [Set.disjoint_iff]
    intro z ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact absurd h1 (not_lt.mpr h2.1)
  have hm1 : volume (K ∩ (angleFrom o β ⁻¹' Iio a)) ≠ ⊤ :=
    ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)
  have hm2 : volume (K ∩ (angleFrom o β ⁻¹' Ico a b)) ≠ ⊤ :=
    ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)
  have h_add : swept K o β b = swept K o β a + sectorArea K o β a b := by
    change volume.real (K ∩ (angleFrom o β ⁻¹' Iio b)) =
      volume.real (K ∩ (angleFrom o β ⁻¹' Iio a)) + volume.real (K ∩ (angleFrom o β ⁻¹' Ico a b))
    rw [h_inter]
    exact MeasureTheory.measureReal_union h_disj
      (hK.measurableSet.inter (measurableSet_Ico.preimage (measurable_angleFrom o β))) hm1 hm2
  linarith

lemma swept_mono {K : Set ℂ} (hK : IsCompact K) (o : ℂ) (β : ℝ) :
    Monotone (swept K o β) := by
  intro a b hab
  apply MeasureTheory.measureReal_mono
  · exact inter_subset_inter_right K (preimage_mono (Iio_subset_Iio hab))
  · exact ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)

lemma sectorArea_pos {K : Set ℂ} (hK : IsCompact K) {o : ℂ} (ho : o ∈ interior K) (β : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * Real.pi) :
    0 < sectorArea K o β a b := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  set m : ℝ := if (a + b) / 2 = Real.pi then (a + (a + b) / 2) / 2 else (a + b) / 2
  have hm_Ioo : m ∈ Ioo a b := by
    dsimp [m]
    split_ifs <;> constructor <;> linarith
  have hm_ne_pi : m ≠ Real.pi := by
    dsimp [m]
    split_ifs with h
    · linarith
    · exact h
  have hm_pos : 0 < m := lt_of_le_of_lt ha hm_Ioo.1
  have hm_lt_two_pi : m < 2 * Real.pi := lt_of_lt_of_le hm_Ioo.2 hb
  set w₀ : ℂ := ((r / 2 : ℝ) : ℂ) * Complex.exp ((m : ℂ) * Complex.I)
  set p : ℂ := o + w₀ * Complex.exp ((β : ℂ) * Complex.I)
  have hp_sub : (p - o) * Complex.exp (-((β : ℂ) * Complex.I)) = w₀ := by
    dsimp [p]
    rw [add_sub_cancel_left, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      mul_one]
  have hw₀_norm : ‖w₀‖ = r / 2 := by
    dsimp [w₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hp_ball : p ∈ Metric.ball o r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h_sub : p - o = w₀ * Complex.exp ((β : ℂ) * Complex.I) := by
      dsimp [p]; ring
    rw [h_sub, norm_mul, hw₀_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith
  have hw₀_im : w₀.im ≠ 0 := by
    dsimp [w₀]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    have hsin : Real.sin m ≠ 0 := by
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      obtain ⟨k, hk⟩ := hs
      have hk1 : (0 : ℝ) < k := by
        have : (0 : ℝ) < k * Real.pi := hk ▸ hm_pos
        exact (mul_pos_iff_of_pos_right Real.pi_pos).mp this
      have hk2 : (k : ℝ) < 2 := by
        have : (k : ℝ) * Real.pi < 2 * Real.pi := hk ▸ hm_lt_two_pi
        exact (mul_lt_mul_iff_left₀ Real.pi_pos).mp this
      have hk_int : k = 1 := by
        have : (0 : ℤ) < k := by exact_mod_cast hk1
        have : k < (2 : ℤ) := by exact_mod_cast hk2
        omega
      subst hk_int
      exact hm_ne_pi (by simpa using hk.symm)
    exact mul_ne_zero (by positivity) hsin
  have hw₀_slit : w₀ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hw₀_im)
  have harg_w₀ : Complex.arg w₀ = if m < Real.pi then m else m - 2 * Real.pi := by
    dsimp [w₀]
    rw [Complex.arg_real_mul _ (by positivity : 0 < r / 2), Complex.arg_exp_mul_I]
    split_ifs with hm_lt
    · exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩
    · have hm_gt : Real.pi < m := lt_of_le_of_ne (not_lt.mp hm_lt) hm_ne_pi.symm
      have h_eq : m = (m - 2 * Real.pi) + (1 : ℤ) • (2 * Real.pi) := by simp
      conv_lhs => rw [h_eq]
      rw [toIocMod_add_zsmul, (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith⟩]
  have harg_ne_zero : Complex.arg w₀ ≠ 0 := by
    rw [harg_w₀]
    split_ifs with hm_lt
    · exact hm_pos.ne'
    · linarith
  have hp_angle : angleFrom o β p = m := by
    dsimp [angleFrom]
    rw [hp_sub, harg_w₀]
    split_ifs with hm_lt h_nn
    · rfl
    · exfalso; exact h_nn hm_pos.le
    · exfalso; linarith
    · ring
  have h_cont_s : ContinuousAt
      (fun z : ℂ => Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I)))) p := by
    have h_inner : ContinuousAt (fun z : ℂ => (z - o) * Complex.exp (-((β : ℂ) * Complex.I))) p :=
      ((continuous_id.sub continuous_const).mul continuous_const).continuousAt
    refine (Complex.continuousAt_arg ?_).comp h_inner
    rw [hp_sub]
    exact hw₀_slit
  have h_cont_ang : ContinuousAt (angleFrom o β) p := by
    by_cases hpos : 0 < Complex.arg w₀
    · have h_ev : ∀ᶠ z in nhds p, angleFrom o β z =
          Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I))) := by
        have h_lt : ∀ᶠ z in nhds p,
            0 < Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I))) :=
          h_cont_s.eventually (isOpen_Ioi.mem_nhds (by simpa [hp_sub] using hpos))
        filter_upwards [h_lt] with z hz
        dsimp [angleFrom]
        exact if_pos hz.le
      exact ContinuousAt.congr h_cont_s (Filter.EventuallyEq.symm h_ev)
    · have hneg : Complex.arg w₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) harg_ne_zero
      have h_ev : ∀ᶠ z in nhds p, angleFrom o β z =
          Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I))) + 2 * Real.pi := by
        have h_lt : ∀ᶠ z in nhds p,
            Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I))) < 0 :=
          h_cont_s.eventually (isOpen_Iio.mem_nhds (by simpa [hp_sub] using hneg))
        filter_upwards [h_lt] with z hz
        dsimp [angleFrom]
        exact if_neg (not_le.mpr hz)
      exact ContinuousAt.congr (h_cont_s.add continuousAt_const) (Filter.EventuallyEq.symm h_ev)
  have h_nhds : Metric.ball o r ∩ angleFrom o β ⁻¹' Ioo a b ∈ nhds p := by
    refine Filter.inter_mem (Metric.isOpen_ball.mem_nhds hp_ball) ?_
    exact h_cont_ang.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hp_angle ▸ hm_Ioo))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp h_nhds
  have h_sub : Metric.ball p ε ⊆ K ∩ angleFrom o β ⁻¹' Ico a b := by
    intro z hz
    have h1 := hε_sub hz
    exact ⟨hr_ball h1.1, Ioo_subset_Ico_self h1.2⟩
  have h_ball_pos : 0 < volume (Metric.ball p ε) :=
    Metric.measure_ball_pos volume p hε_pos
  have h_meas_pos : 0 < volume (K ∩ angleFrom o β ⁻¹' Ico a b) :=
    lt_of_lt_of_le h_ball_pos (measure_mono h_sub)
  have h_ne_top : volume (K ∩ angleFrom o β ⁻¹' Ico a b) ≠ ⊤ :=
    ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)
  exact ENNReal.toReal_pos h_meas_pos.ne' h_ne_top

lemma strictMonoOn_swept {K : Set ℂ} (hK : IsCompact K) {o : ℂ} (ho : o ∈ interior K) (β : ℝ) :
    StrictMonoOn (swept K o β) (Icc 0 (2 * Real.pi)) := by
  intro a ha b hb hab
  have h_pos := sectorArea_pos hK ho β ha.1 hab hb.2
  rw [sectorArea_eq_sub hK o β hab.le] at h_pos
  linarith

lemma volume_real_pos {K : Set ℂ} (hK : IsCompact K) {o : ℂ} (ho : o ∈ interior K) :
    0 < volume.real K := by
  have h_pos := sectorArea_pos hK ho 0 le_rfl (by linarith [Real.pi_pos]) le_rfl
  rw [sectorArea_eq_sub hK o 0 (by linarith [Real.pi_pos]),
    swept_eq_zero_of_le_zero K o 0 le_rfl, swept_two_pi K o 0] at h_pos
  linarith

lemma cutAtArea_eq_of_mem {K : Set ℂ} (hK : IsCompact K) {o : ℂ} (ho : o ∈ interior K) (β : ℝ)
    {t v : ℝ} (ht : t ∈ Icc 0 Real.pi) (hFt : swept K o β t = v) :
    cutAtArea (swept K o β) v = t := by
  have h_set : {s : ℝ | s ∈ Icc 0 Real.pi ∧ swept K o β s = v} = {t} := by
    ext s
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hs, hFs⟩
      have h_inj := (strictMonoOn_swept hK ho β).injOn
      exact h_inj ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
        ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩ (hFs.trans hFt.symm)
    · rintro rfl
      exact ⟨ht, hFt⟩
  dsimp [cutAtArea]
  rw [h_set, csInf_singleton]

end OMA.mo_310646

theorem OMA.solution : type_of% @OMA.S_mo_310646.main := by
  intro K hK _ o ho β A F W d
  have hd_pos : 0 < d := by
    have hA : 0 < A := OMA.mo_310646.volume_real_pos hK ho
    dsimp [d]
    linarith
  have hF0 : F 0 = 0 := OMA.mo_310646.swept_eq_zero_of_le_zero K o β le_rfl
  have hF2pi : F (2 * Real.pi) = 8 * d := by
    dsimp [F, d, A]
    rw [OMA.mo_310646.swept_two_pi]
    ring
  have hW_sub : ∀ {a b : ℝ}, a ≤ b → W a b = F b - F a :=
    fun hab => OMA.mo_310646.sectorArea_eq_sub hK o β hab
  have hF_mono : Monotone F := OMA.mo_310646.swept_mono hK o β
  have h_u_props : OMA.S_mo_310646.Eight W Real.pi d →
      ∃ u : Fin 5 → ℝ, u 0 = 0 ∧ u 4 = Real.pi ∧ StrictMono u ∧
        F Real.pi = 4 * d ∧
        (∀ i : Fin 5, F (u i) = (i : ℝ) * d) ∧
        (∀ i : Fin 5, F (Real.pi + u i) = (4 + (i : ℝ)) * d) := by
    rintro ⟨u, hu0, hu4, h_strict, h_sec⟩
    have h_diff1 : ∀ i : Fin 4, F (u i.succ) - F (u i.castSucc) = d := by
      intro i
      rw [← hW_sub (h_strict.monotone (Fin.castSucc_le_succ i))]
      exact (h_sec i).1
    have h_diff2 : ∀ i : Fin 4,
        F (Real.pi + u i.succ) - F (Real.pi + u i.castSucc) = d := by
      intro i
      rw [← hW_sub (by linarith [h_strict.monotone (Fin.castSucc_le_succ i)])]
      exact (h_sec i).2
    have h_diff1_0 : F (u 1) - F (u 0) = d := h_diff1 0
    have h_diff1_1 : F (u 2) - F (u 1) = d := h_diff1 1
    have h_diff1_2 : F (u 3) - F (u 2) = d := h_diff1 2
    have h_diff1_3 : F (u 4) - F (u 3) = d := h_diff1 3
    have h_diff2_0 : F (Real.pi + u 1) - F (Real.pi + u 0) = d := h_diff2 0
    have h_diff2_1 : F (Real.pi + u 2) - F (Real.pi + u 1) = d := h_diff2 1
    have h_diff2_2 : F (Real.pi + u 3) - F (Real.pi + u 2) = d := h_diff2 2
    have hFu0 : F (u 0) = 0 := by rw [hu0, hF0]
    have hFu1 : F (u 1) = d := by linarith
    have hFu2 : F (u 2) = 2 * d := by linarith
    have hFu3 : F (u 3) = 3 * d := by linarith
    have hFu4 : F (u 4) = 4 * d := by linarith
    have hFpi : F Real.pi = 4 * d := by rw [← hu4]; exact hFu4
    have hFpu0 : F (Real.pi + u 0) = 4 * d := by rw [hu0, add_zero]; exact hFpi
    have hFpu1 : F (Real.pi + u 1) = 5 * d := by linarith
    have hFpu2 : F (Real.pi + u 2) = 6 * d := by linarith
    have hFpu3 : F (Real.pi + u 3) = 7 * d := by linarith
    refine ⟨u, hu0, hu4, h_strict, hFpi, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> assumption
    · intro i
      fin_cases i
      · simp; exact hFpu0
      · simp; linarith
      · simp; linarith
      · simp; linarith
      · change F (Real.pi + u 4) = (4 + (4 : ℕ)) * d
        rw [hu4]
        have : Real.pi + Real.pi = 2 * Real.pi := by ring
        rw [this, hF2pi]
        ring
  constructor
  · constructor
    · intro h8
      obtain ⟨u, hu0, hu4, h_strict, hFpi, hFu, hFpu⟩ := h_u_props h8
      refine ⟨hFpi, ?_⟩
      intro v hv
      have h_mem_u : ∀ k : Fin 5, u k ∈ Set.Icc 0 Real.pi := fun k =>
        ⟨hu0 ▸ h_strict.monotone (Fin.zero_le k), hu4 ▸ h_strict.monotone (Fin.le_last k)⟩
      have h_Ioo_u : ∀ k : Fin 5, 0 < k → k < 4 → u k ∈ Set.Ioo 0 Real.pi := by
        intro k hk0 hk4
        exact ⟨hu0 ▸ h_strict hk0, hu4 ▸ h_strict hk4⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · have hFu1 : F (u 1) = d := by simpa using hFu 1
        have hcut : OMA.S_mo_310646.cutAtArea F d = u 1 :=
          OMA.mo_310646.cutAtArea_eq_of_mem hK ho β (h_mem_u 1) hFu1
        rw [hcut]
        refine ⟨h_Ioo_u 1 (by decide) (by decide), hFu1, ?_⟩
        rw [hW_sub (by linarith [Real.pi_pos])]
        have h1 := hFpu 1
        norm_num at h1
        linarith
      · have hFu2 : F (u 2) = 2 * d := by simpa using hFu 2
        have hcut : OMA.S_mo_310646.cutAtArea F (2 * d) = u 2 :=
          OMA.mo_310646.cutAtArea_eq_of_mem hK ho β (h_mem_u 2) hFu2
        rw [hcut]
        refine ⟨h_Ioo_u 2 (by decide) (by decide), hFu2, ?_⟩
        rw [hW_sub (by linarith [Real.pi_pos])]
        have h2 := hFpu 2
        norm_num at h2
        linarith
      · have hFu3 : F (u 3) = 3 * d := by simpa using hFu 3
        have hcut : OMA.S_mo_310646.cutAtArea F (3 * d) = u 3 :=
          OMA.mo_310646.cutAtArea_eq_of_mem hK ho β (h_mem_u 3) hFu3
        rw [hcut]
        refine ⟨h_Ioo_u 3 (by decide) (by decide), hFu3, ?_⟩
        rw [hW_sub (by linarith [Real.pi_pos])]
        have h3 := hFpu 3
        norm_num at h3
        linarith
    · rintro ⟨hFpi, h_cuts⟩
      obtain ⟨ht1_Ioo, hFt1, hWt1⟩ := h_cuts d (by simp)
      obtain ⟨ht2_Ioo, hFt2, hWt2⟩ := h_cuts (2 * d) (by simp)
      obtain ⟨ht3_Ioo, hFt3, hWt3⟩ := h_cuts (3 * d) (by simp)
      set t1 := OMA.S_mo_310646.cutAtArea F d
      set t2 := OMA.S_mo_310646.cutAtArea F (2 * d)
      set t3 := OMA.S_mo_310646.cutAtArea F (3 * d)
      have ht1_lt_t2 : t1 < t2 := by
        by_contra h
        have hle : t2 ≤ t1 := not_lt.mp h
        have : 2 * d ≤ d := by linarith [hF_mono hle, hFt1, hFt2]
        linarith
      have ht2_lt_t3 : t2 < t3 := by
        by_contra h
        have hle : t3 ≤ t2 := not_lt.mp h
        have : 3 * d ≤ 2 * d := by linarith [hF_mono hle, hFt2, hFt3]
        linarith
      let u : Fin 5 → ℝ := ![0, t1, t2, t3, Real.pi]
      have h_strict : StrictMono u := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        all_goals
          dsimp [u]
          linarith [ht1_Ioo.1, ht1_Ioo.2, ht2_Ioo.1, ht2_Ioo.2, ht3_Ioo.1, ht3_Ioo.2,
            ht1_lt_t2, ht2_lt_t3]
      have hFpt1 : F (Real.pi + t1) = 5 * d := by
        rw [hW_sub (by linarith [Real.pi_pos])] at hWt1
        linarith
      have hFpt2 : F (Real.pi + t2) = 6 * d := by
        rw [hW_sub (by linarith [Real.pi_pos])] at hWt2
        linarith
      have hFpt3 : F (Real.pi + t3) = 7 * d := by
        rw [hW_sub (by linarith [Real.pi_pos])] at hWt3
        linarith
      have hF2pi' : F (Real.pi + Real.pi) = 8 * d := by
        have : Real.pi + Real.pi = 2 * Real.pi := by ring
        rw [this, hF2pi]
      refine ⟨u, rfl, rfl, h_strict, ?_⟩
      intro i
      have hle1 : u i.castSucc ≤ u i.succ := h_strict.monotone (Fin.castSucc_le_succ i)
      have hle2 : Real.pi + u i.castSucc ≤ Real.pi + u i.succ := by linarith
      rw [hW_sub hle1, hW_sub hle2]
      fin_cases i <;> simp [u] <;> exact ⟨by linarith, by linarith⟩
  · intro h8 t ht
    obtain ⟨u, hu0, hu4, _, hFpi, hFu, hFpu⟩ := h_u_props h8
    have hW_eq : W t (Real.pi + t) = F (Real.pi + t) - F t :=
      hW_sub (by linarith [Real.pi_pos])
    rw [hW_eq]
    have h0 : F (u 0) = 0 := by simpa using hFu 0
    have h1 : F (u 1) = d := by simpa using hFu 1
    have h2 : F (u 2) = 2 * d := by simpa using hFu 2
    have h3 : F (u 3) = 3 * d := by simpa using hFu 3
    have h4 : F (u 4) = 4 * d := by simpa using hFu 4
    have hp0 : F (Real.pi + u 0) = 4 * d := by simpa using hFpu 0
    have hp1 : F (Real.pi + u 1) = 5 * d := by have h := hFpu 1; norm_num at h; exact h
    have hp2 : F (Real.pi + u 2) = 6 * d := by have h := hFpu 2; norm_num at h; exact h
    have hp3 : F (Real.pi + u 3) = 7 * d := by have h := hFpu 3; norm_num at h; exact h
    have hp4 : F (Real.pi + u 4) = 8 * d := by
      have := hFpu 4
      norm_num at this
      exact this
    by_cases ht1 : t ≤ u 1
    · have ha1 : F t ≤ F (u 1) := hF_mono ht1
      have ha2 : F (u 0) ≤ F t := hF_mono (hu0 ▸ ht.1)
      have hb1 : F (Real.pi + u 0) ≤ F (Real.pi + t) := hF_mono (by linarith [hu0, ht.1])
      have hb2 : F (Real.pi + t) ≤ F (Real.pi + u 1) := hF_mono (by linarith)
      constructor <;> linarith
    · by_cases ht2 : t ≤ u 2
      · have ha1 : F t ≤ F (u 2) := hF_mono ht2
        have ha2 : F (u 1) ≤ F t := hF_mono (not_le.mp ht1).le
        have hb1 : F (Real.pi + u 1) ≤ F (Real.pi + t) := hF_mono (by linarith [not_le.mp ht1])
        have hb2 : F (Real.pi + t) ≤ F (Real.pi + u 2) := hF_mono (by linarith)
        constructor <;> linarith
      · by_cases ht3 : t ≤ u 3
        · have ha1 : F t ≤ F (u 3) := hF_mono ht3
          have ha2 : F (u 2) ≤ F t := hF_mono (not_le.mp ht2).le
          have hb1 : F (Real.pi + u 2) ≤ F (Real.pi + t) := hF_mono (by linarith [not_le.mp ht2])
          have hb2 : F (Real.pi + t) ≤ F (Real.pi + u 3) := hF_mono (by linarith)
          constructor <;> linarith
        · have ha1 : F t ≤ F (u 4) := hF_mono (hu4 ▸ ht.2)
          have ha2 : F (u 3) ≤ F t := hF_mono (not_le.mp ht3).le
          have hb1 : F (Real.pi + u 3) ≤ F (Real.pi + t) := hF_mono (by linarith [not_le.mp ht3])
          have hb2 : F (Real.pi + t) ≤ F (Real.pi + u 4) := hF_mono (by linarith [hu4, ht.2])
          constructor <;> linarith
