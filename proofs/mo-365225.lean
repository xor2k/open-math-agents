import OMAStatements.S_mo_365225
open OMA.S_mo_365225
open MeasureTheory Set Filter Topology
namespace Counterexample365225

abbrev X := ℝ × ℝ

noncomputable def K : Set X := Icc 0 1 ×ˢ Icc 0 1

noncomputable def H : Set X := Ico 0 1 ×ˢ Icc 0 1

noncomputable def μ : Measure X := volume.restrict K

lemma K_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc

lemma K_meas : MeasurableSet K := K_compact.measurableSet

lemma H_sub : H ⊆ K := Set.prod_mono Ico_subset_Icc_self (Subset.rfl)

lemma vol_prod (s t : Set ℝ) :
    volume (s ×ˢ t) = volume s * volume t :=
  Measure.prod_prod s t

lemma μ_mass : μ univ = 1 := by
  rw [μ, Measure.restrict_apply_univ, K, vol_prod, Real.volume_Icc]
  norm_num

instance : IsFiniteMeasure μ := ⟨by rw [μ_mass]; exact ENNReal.one_lt_top⟩

lemma μ_eq : μ = volume.restrict H := by
  have ha : ∀ᵐ x ∂μ, x ∈ H := by
    rw [μ, ae_restrict_iff' K_meas, ae_iff]
    apply measure_mono_null (t := ({1} : Set ℝ) ×ˢ (univ : Set ℝ))
    · intro x hx
      change ¬ (x ∈ K → x ∈ H) at hx
      rw [Classical.not_imp] at hx
      rcases hx with ⟨⟨hx₁, hx₂⟩, hn⟩
      change x.1 ∈ ({1} : Set ℝ) ∧ x.2 ∈ (univ : Set ℝ)
      refine ⟨?_, mem_univ _⟩
      have hle : x.1 ≤ 1 := hx₁.2
      have hge : 1 ≤ x.1 := le_of_not_gt (fun h => hn ⟨⟨hx₁.1, h⟩, hx₂⟩)
      exact mem_singleton_iff.mpr (le_antisymm hle hge)
    · rw [vol_prod]
      simp
  have hr := Measure.restrict_eq_self_of_ae_mem ha
  have hm : MeasurableSet H := measurableSet_Ico.prod measurableSet_Icc
  rw [μ, Measure.restrict_restrict hm, inter_eq_left.mpr H_sub] at hr
  exact hr.symm

noncomputable def E (h : ℝ) : ℕ → Set ℝ
  | 0 => ∅
  | n + 1 => E h n ∪ Ico (2 * n * h) (2 * n * h + h)

noncomputable def O (h : ℝ) : ℕ → Set ℝ
  | 0 => ∅
  | n + 1 => O h n ∪ Ico (2 * n * h + h) (2 * (n + 1) * h)

lemma E_meas (h : ℝ) (m : ℕ) : MeasurableSet (E h m) := by
  induction m with
  | zero => exact MeasurableSet.empty
  | succ m ih => exact ih.union measurableSet_Ico

lemma O_meas (h : ℝ) (m : ℕ) : MeasurableSet (O h m) := by
  induction m with
  | zero => exact MeasurableSet.empty
  | succ m ih => exact ih.union measurableSet_Ico

lemma EO_union (h : ℝ) (hh : 0 ≤ h) (m : ℕ) :
    E h m ∪ O h m = Ico 0 (2 * m * h) := by
  induction m with
  | zero => simp [E, O]
  | succ m ih =>
    simp only [E, O, Nat.cast_succ]
    rw [union_union_union_comm, ih, Ico_union_Ico_eq_Ico, Ico_union_Ico_eq_Ico]
    all_goals first | positivity | linarith

lemma EO_disjoint (h : ℝ) (hh : 0 ≤ h) (m : ℕ) : Disjoint (E h m) (O h m) := by
  induction m with
  | zero => simp [E, O]
  | succ m ih =>
    have hE : E h m ⊆ Ico 0 (2 * m * h) :=
      (subset_union_left.trans (EO_union h hh m).subset)
    have hO : O h m ⊆ Ico 0 (2 * m * h) :=
      (subset_union_right.trans (EO_union h hh m).subset)
    simp only [E, O, disjoint_union_left, disjoint_union_right]
    refine ⟨⟨ih, disjoint_left.mpr ?_⟩, ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩⟩
    · intro x hx hy
      exact (not_lt_of_ge hx.1) (hO hy).2
    · intro x hx hy
      have := (hE hx).2
      have := hy.1
      linarith
    · intro x hx hy
      exact (not_lt_of_ge hy.1) hx.2

lemma EO_translate (h : ℝ) (m : ℕ) :
    (fun x : ℝ => x + h) ⁻¹' O h m = E h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [E, O, preimage_union, ih]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ico]
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

noncomputable def w (n : ℕ) : ℝ := (2 * ((n : ℝ) + 1))⁻¹

lemma w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

lemma w_le (n : ℕ) : w n ≤ 1 := by
  unfold w
  rw [inv_le_one₀ (by positivity)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma w_limit : Tendsto w atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp (h.const_mul_atTop (by norm_num))

noncomputable def A (n : ℕ) : Set X := E (w n) (n + 1) ×ˢ Icc 0 1

noncomputable def B (n : ℕ) : Set X := O (w n) (n + 1) ×ˢ Icc 0 1

noncomputable def P (n : ℕ) : Set X := Ico 0 (w n) ×ˢ Ico 0 (w n)

lemma A_meas (n : ℕ) : MeasurableSet (A n) :=
  (E_meas _ _).prod measurableSet_Icc

lemma B_meas (n : ℕ) : MeasurableSet (B n) :=
  (O_meas _ _).prod measurableSet_Icc

lemma P_meas (n : ℕ) : MeasurableSet (P n) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma AB_union (n : ℕ) : A n ∪ B n = H := by
  have hw : 2 * ((n : ℝ) + 1) * w n = 1 := by
    unfold w
    field_simp
  unfold A B H
  rw [← Set.union_prod, EO_union _ (w_pos n).le, Nat.cast_succ, hw]

lemma A_sub (n : ℕ) : A n ⊆ K :=
  subset_union_left.trans ((AB_union n).subset.trans H_sub)

lemma B_sub (n : ℕ) : B n ⊆ K :=
  subset_union_right.trans ((AB_union n).subset.trans H_sub)

lemma AB_disjoint (n : ℕ) : Disjoint (A n) (B n) := by
  exact disjoint_left.mpr (fun _ hx hy =>
    (disjoint_left.mp (EO_disjoint _ (w_pos n).le _) hx.1 hy.1))

lemma P_sub (n : ℕ) : P n ⊆ A n := by
  have hE (h : ℝ) (m : ℕ) : Ico 0 h ⊆ E h (m + 1) := by
    induction m with
    | zero => simp [E]
    | succ m ih => exact ih.trans subset_union_left
  intro x hx
  exact ⟨hE _ _ hx.1, ⟨hx.2.1, hx.2.2.le.trans (w_le n)⟩⟩

noncomputable def shift (n : ℕ) (x : X) : X := x + (w n, 0)

lemma shift_preimage (n : ℕ) : shift n ⁻¹' B n = A n := by
  ext x
  have h := Set.ext_iff.mp (EO_translate (w n) (n + 1)) x.1
  change (x.1 + w n ∈ O (w n) (n + 1) ∧ x.2 + 0 ∈ Icc 0 1) ↔
    (x.1 ∈ E (w n) (n + 1) ∧ x.2 ∈ Icc 0 1)
  rw [add_zero]
  exact and_congr_left' h

lemma shift_dist (n : ℕ) (x : X) : dist (shift n x) x = w n := by
  rw [shift, Prod.dist_eq]
  change max (dist (x.1 + w n) x.1) (dist (x.2 + 0) x.2) = w n
  rw [add_zero, dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos (w_pos n),
    max_eq_left (w_pos n).le]

noncomputable def a (n : ℕ) : Measure X := volume.restrict (A n)

noncomputable def b (n : ℕ) : Measure X := volume.restrict (B n)

lemma ab_add (n : ℕ) : a n + b n = μ := by
  rw [a, b, ← Measure.restrict_union (AB_disjoint n) (B_meas n), AB_union, μ_eq]

lemma a_le (n : ℕ) : a n ≤ μ := Measure.restrict_mono (A_sub n) le_rfl

lemma b_le (n : ℕ) : b n ≤ μ := Measure.restrict_mono (B_sub n) le_rfl

instance (n : ℕ) : IsFiniteMeasure (a n) :=
  ⟨(a_le n univ).trans_lt (measure_lt_top μ univ)⟩

instance (n : ℕ) : IsFiniteMeasure (b n) :=
  ⟨(b_le n univ).trans_lt (measure_lt_top μ univ)⟩

lemma shift_mp (n : ℕ) : MeasurePreserving (shift n) (a n) (b n) := by
  have h := (measurePreserving_add_right (volume : Measure X) (w n, 0)).restrict_preimage
    (B_meas n)
  change MeasurePreserving (shift n) (volume.restrict (shift n ⁻¹' B n)) (b n) at h
  rwa [shift_preimage] at h

lemma integral_close {ν : Measure X} [IsFiniteMeasure ν] {f g : X → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hm : ν.real univ ≤ 1)
    {e : ℝ} (he : 0 ≤ e) (hfg : ∀ᵐ x ∂ν, dist (f x) (g x) ≤ e) :
    dist (∫ x, f x ∂ν) (∫ x, g x ∂ν) ≤ e := by
  rw [Real.dist_eq, ← integral_sub hf hg, ← Real.norm_eq_abs]
  have hnorm : ∀ᵐ x ∂ν, ‖f x - g x‖ ≤ e := by
    simpa only [dist_eq_norm] using hfg
  exact (norm_integral_le_of_norm_le_const hnorm).trans
    (by simpa using mul_le_mul_of_nonneg_left hm he)

lemma strips_limit (φ : BoundedContinuousFunction X ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂a n) atTop (𝓝 ((∫ x, φ x ∂μ) / 2)) ∧
    Tendsto (fun n => ∫ x, φ x ∂b n) atTop (𝓝 ((∫ x, φ x ∂μ) / 2)) := by
  have hadd (n : ℕ) :
      (∫ x, φ x ∂a n) + (∫ x, φ x ∂b n) = ∫ x, φ x ∂μ := by
    rw [← integral_add_measure (φ.integrable _) (φ.integrable _), ab_add]
  have huv := Metric.uniformContinuousOn_iff.mp
    (K_compact.uniformContinuousOn_of_continuous φ.continuous.continuousOn)
  have hd : Tendsto (fun n => (∫ x, φ x ∂b n) - ∫ x, φ x ∂a n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨d, hd, hδ⟩ := huv (e / 2) (by linarith)
    filter_upwards [Metric.tendsto_nhds.mp w_limit d hd] with n hn
    simp only [Real.dist_eq, sub_zero, abs_of_pos (w_pos n)] at hn
    have hmp := shift_mp n
    have hi := hmp.integral_comp (MeasurableEquiv.addRight ((w n, 0) : X)).measurableEmbedding
      (⇑φ)
    have hfi : Integrable (fun x => φ (shift n x)) (a n) :=
      (hmp.integrable_comp (φ.integrable (b n)).aestronglyMeasurable).mpr (φ.integrable _)
    have hm : (a n).real univ ≤ 1 := by
      have h := ENNReal.toReal_mono (by rw [μ_mass]; exact ENNReal.one_ne_top) (a_le n univ)
      simpa only [Measure.real, μ_mass, ENNReal.toReal_one] using h
    have hdist : ∀ᵐ x ∂a n, dist (φ (shift n x)) (φ x) ≤ e / 2 := by
      filter_upwards [ae_restrict_mem (A_meas n)] with x hx
      have hs : shift n x ∈ B n := by
        change x ∈ shift n ⁻¹' B n
        rwa [shift_preimage]
      exact (hδ _ (B_sub n hs) _ (A_sub n hx) (by rwa [shift_dist])).le
    have hc := integral_close hfi (φ.integrable _) hm (by linarith) hdist
    rw [hi] at hc
    simp only [Real.dist_eq, sub_zero] at hc ⊢
    linarith
  have hca : (fun n => ∫ x, φ x ∂a n) =
      fun n => ((∫ x, φ x ∂μ) - ((∫ x, φ x ∂b n) - ∫ x, φ x ∂a n)) / 2 := by
    funext n
    linarith [hadd n]
  have hcb : (fun n => ∫ x, φ x ∂b n) =
      fun n => ((∫ x, φ x ∂μ) + ((∫ x, φ x ∂b n) - ∫ x, φ x ∂a n)) / 2 := by
    funext n
    linarith [hadd n]
  constructor
  · rw [hca]
    simpa using (tendsto_const_nhds.sub hd).div_const (2 : ℝ)
  · rw [hcb]
    simpa using (tendsto_const_nhds.add hd).div_const (2 : ℝ)

lemma vol_P (n : ℕ) : volume (P n) = ENNReal.ofReal (w n) * ENNReal.ofReal (w n) := by
  simp [P, vol_prod, Real.volume_Ico]

lemma vol_P_ne_zero (n : ℕ) : volume (P n) ≠ 0 := by
  rw [vol_P]
  exact mul_ne_zero (by simp [(w_pos n).not_ge]) (by simp [(w_pos n).not_ge])

lemma vol_P_ne_top (n : ℕ) : volume (P n) ≠ ⊤ := by
  rw [vol_P]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

noncomputable def p (n : ℕ) : Measure X :=
  (volume (P n))⁻¹ • volume.restrict (P n)

lemma p_mass (n : ℕ) : p n univ = 1 := by
  rw [p, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (vol_P_ne_zero n) (vol_P_ne_top n)]

instance (n : ℕ) : IsFiniteMeasure (p n) := ⟨by rw [p_mass]; exact ENNReal.one_lt_top⟩

noncomputable def δ : Measure X := Measure.dirac 0

instance : IsFiniteMeasure δ := by unfold δ; infer_instance

lemma spike_limit : WeaklyConverges p δ := by
  intro φ
  rw [show (∫ x, φ x ∂δ) = φ 0 from integral_dirac _ _]
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨d, hd, hδ⟩ := Metric.continuousAt_iff.mp
    (φ.continuous.continuousAt : ContinuousAt φ (0 : X)) (e / 2) (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp w_limit d hd] with n hn
  simp only [Real.dist_eq, sub_zero, abs_of_pos (w_pos n)] at hn
  have hm : (p n).real univ = 1 := by simp [Measure.real, p_mass]
  have hae : ∀ᵐ x ∂p n, x ∈ P n :=
    (ae_restrict_mem (P_meas n)).filter_mono Measure.smul_absolutelyContinuous.ae_le
  have hdist : ∀ᵐ x ∂p n, dist (φ x) (φ 0) ≤ e / 2 := by
    filter_upwards [hae] with x hx
    apply (hδ ?_).le
    rw [Prod.dist_eq]
    change max (dist x.1 0) (dist x.2 0) < d
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hx.1.1,
      abs_of_nonneg hx.2.1, max_lt_iff]
    exact ⟨hx.1.2.trans hn, hx.2.2.trans hn⟩
  have h := integral_close (φ.integrable _) (integrable_const (φ 0)) hm.le
    (by linarith) hdist
  rw [integral_const, hm, one_smul] at h
  exact h.trans_lt (by linarith)

noncomputable def spike (n : ℕ) : X → ENNReal :=
  (P n).indicator (fun _ => (volume (P n))⁻¹)

noncomputable def ξ (n : ℕ) : X → ENNReal := (fun _ => 1) + spike n

noncomputable def lam (n : ℕ) : X → ENNReal :=
  ξ n + (B n).indicator (fun _ => 2)

lemma spike_meas (n : ℕ) : Measurable (spike n) :=
  measurable_const.indicator (P_meas n)

lemma ξ_meas (n : ℕ) : Measurable (ξ n) :=
  measurable_const.add (spike_meas n)

lemma lam_meas (n : ℕ) : Measurable (lam n) :=
  (ξ_meas n).add (measurable_const.indicator (B_meas n))

lemma ξ_pos (n : ℕ) (x : X) : 0 < ξ n x := by
  change 0 < 1 + spike n x
  exact zero_lt_one.trans_le le_self_add

lemma ξ_le_lam (n : ℕ) (x : X) : ξ n x ≤ lam n x := by
  exact le_self_add

lemma lam_lt_top (n : ℕ) (x : X) : lam n x < ⊤ := by
  classical
  have hs : spike n x < ⊤ := by
    by_cases h : x ∈ P n
    · simpa only [spike, indicator_of_mem h] using
        (ENNReal.inv_ne_top.mpr (vol_P_ne_zero n)).lt_top
    · simp [spike, indicator_of_notMem h]
  have hb : (B n).indicator (fun _ => (2 : ENNReal)) x < ⊤ := by
    by_cases h : x ∈ B n <;> simp [h]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hs⟩, hb⟩

lemma wd_ind (s : Set X) (hs : MeasurableSet s) (hsub : s ⊆ K) (c : ENNReal) :
    μ.withDensity (s.indicator (fun _ => c)) = c • volume.restrict s := by
  rw [withDensity_indicator hs, withDensity_const, μ, Measure.restrict_restrict hs,
    inter_eq_left.mpr hsub]

lemma wd_ξ (n : ℕ) : μ.withDensity (ξ n) = μ + p n := by
  have h : Measurable (fun _ : X => (1 : ENNReal)) := measurable_const
  rw [ξ, withDensity_add_left h, withDensity_const, one_smul, spike,
    wd_ind _ (P_meas n) ((P_sub n).trans (A_sub n)), p]

lemma wd_lam (n : ℕ) : μ.withDensity (lam n) = (μ + p n) + (2 : ENNReal) • b n := by
  rw [lam, withDensity_add_left (ξ_meas n), wd_ξ, wd_ind _ (B_meas n) (B_sub n), b]

lemma wd_ratio (n : ℕ) : μ.withDensity (fun x => ξ n x / lam n x) =
    a n + (1 / 3 : ENNReal) • b n := by
  classical
  have h : (fun x => ξ n x / lam n x) =ᵐ[μ]
      (A n).indicator (fun _ => 1) + (B n).indicator (fun _ => 1 / 3) := by
    rw [μ_eq]
    have hm : MeasurableSet H := measurableSet_Ico.prod measurableSet_Icc
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [← AB_union n] at hx
    rcases hx with ha | hb
    · have hnb := fun hb => disjoint_left.mp (AB_disjoint n) ha hb
      have hl : lam n x = ξ n x := by simp [lam, indicator_of_notMem hnb]
      simp only [Pi.add_apply, indicator_of_mem ha, indicator_of_notMem hnb, add_zero, hl]
      exact ENNReal.div_self (ξ_pos n x).ne' ((ξ_le_lam n x).trans_lt (lam_lt_top n x)).ne
    · have hna := fun ha => disjoint_left.mp (AB_disjoint n) ha hb
      have hnp := fun hp => hna (P_sub n hp)
      simp [lam, ξ, spike, indicator_of_mem hb, indicator_of_notMem hna,
        indicator_of_notMem hnp, show (1 : ENNReal) + 2 = 3 by norm_num]
  rw [withDensity_congr_ae h,
    withDensity_add_left (measurable_const.indicator (A_meas n)),
    wd_ind _ (A_meas n) (A_sub n), wd_ind _ (B_meas n) (B_sub n), one_smul, a, b]

noncomputable def Ξ : Measure X := μ + δ

noncomputable def Λ : Measure X := (2 : ENNReal) • μ + δ

noncomputable def κ : Measure X := (2 / 3 : ENNReal) • μ

lemma finite_scale (ν : Measure X) [IsFiniteMeasure ν] {c : ENNReal} (hc : c < ⊤) :
    IsFiniteMeasure (c • ν) :=
  ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc (measure_lt_top ν univ)⟩

instance : IsFiniteMeasure Ξ := by unfold Ξ; infer_instance

instance : IsFiniteMeasure Λ := by
  rw [Λ, two_smul]
  infer_instance

instance : IsFiniteMeasure κ := finite_scale μ (ENNReal.div_lt_top (by simp) (by simp))

instance : IsFiniteMeasure ((2 : ENNReal) • μ) := finite_scale _ (by simp)

instance (n : ℕ) : IsFiniteMeasure ((2 : ENNReal) • b n) := finite_scale _ (by simp)

instance (n : ℕ) : IsFiniteMeasure ((1 / 3 : ENNReal) • b n) :=
  finite_scale _ (ENNReal.div_lt_top (by simp) (by simp))

lemma ξ_limit : WeaklyConverges (fun n => μ.withDensity (ξ n)) Ξ := by
  intro φ
  simp only [wd_ξ, Ξ, integral_add_measure (φ.integrable _) (φ.integrable _)]
  exact tendsto_const_nhds.add (spike_limit φ)

lemma lam_limit : WeaklyConverges (fun n => μ.withDensity (lam n)) Λ := by
  intro φ
  have h₂ (ν : Measure X) :
      (∫ x, φ x ∂((2 : ENNReal) • ν)) = 2 * ∫ x, φ x ∂ν := by
    rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
  simp only [wd_lam, Λ, integral_add_measure (φ.integrable _) (φ.integrable _), h₂]
  have hconst : Tendsto (fun _ : ℕ => ∫ x, φ x ∂μ) atTop (𝓝 (∫ x, φ x ∂μ)) :=
    tendsto_const_nhds
  have hl := (hconst.add (spike_limit φ)).add
    (tendsto_const_nhds.mul (strips_limit φ).2 :
      Tendsto (fun n => (2 : ℝ) * ∫ x, φ x ∂b n) atTop
        (𝓝 (2 * ((∫ x, φ x ∂μ) / 2))))
  convert hl using 2
  ring

lemma ratio_limit : WeaklyConverges (fun n => μ.withDensity (fun x => ξ n x / lam n x)) κ := by
  intro φ
  simp only [wd_ratio, κ, integral_add_measure (φ.integrable _) (φ.integrable _),
    integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  have hl := (strips_limit φ).1.add
    (tendsto_const_nhds.mul (strips_limit φ).2 :
      Tendsto (fun n => (1 / 3 : ℝ) * ∫ x, φ x ∂b n) atTop
        (𝓝 ((1 / 3) * ((∫ x, φ x ∂μ) / 2))))
  convert hl using 2
  ring

lemma zero_mem_K : (0 : X) ∈ K := by
  change (0 : ℝ) ∈ Icc 0 1 ∧ (0 : ℝ) ∈ Icc 0 1
  norm_num

lemma μ_supported : μ Kᶜ = 0 := by
  rw [μ, Measure.restrict_apply K_meas.compl, compl_inter_self, measure_empty]

lemma δ_supported : δ Kᶜ = 0 := by
  rw [δ, Measure.dirac_apply, indicator_of_notMem]
  simpa using zero_mem_K

lemma Ξ_supported : Ξ Kᶜ = 0 := by
  rw [Ξ, Measure.add_apply, μ_supported, δ_supported, add_zero]

lemma Λ_supported : Λ Kᶜ = 0 := by
  rw [Λ, Measure.add_apply, Measure.smul_apply, μ_supported, δ_supported, smul_zero, add_zero]

lemma κ_supported : κ Kᶜ = 0 := by
  rw [κ, Measure.smul_apply, μ_supported, smul_zero]

lemma μ_singleton : μ ({0} : Set X) = 0 :=
  le_antisymm
    ((Measure.restrict_le_self (μ := (volume : Measure X)) (s := K) {0}).trans_eq
      (measure_singleton (0 : X))) bot_le

lemma Λ_not_ac : ¬ Λ ≪ μ := by
  intro h
  have hh := h μ_singleton
  simp [Λ, Measure.add_apply, Measure.smul_apply, μ_singleton, δ] at hh

lemma μ_le_two : μ ≤ (2 : ENNReal) • μ := by
  rw [two_smul]
  exact Measure.le_add_right le_rfl

lemma μ_ac : μ ≪ Λ :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_right μ_le_two)

lemma Ξ_ac : Ξ ≪ Λ :=
  Measure.absolutelyContinuous_of_le (add_le_add_left μ_le_two δ)

lemma κ_ne : κ ≠ μ.withDensity (Ξ.rnDeriv Λ) := by
  intro hk
  let D : Set X := ({0} : Set X)ᶜ
  have Dm : MeasurableSet D := (measurableSet_singleton _).compl
  have hμ : μ.restrict D = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa [D] using μ_singleton
  have hδ : δ.restrict D = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [δ, Measure.dirac_apply, indicator_of_notMem]
    simp [D]
  have hΞ : Ξ.restrict D = μ := by
    rw [Ξ, Measure.restrict_add, hμ, hδ, add_zero]
  have hΛ : Λ.restrict D = (2 : ENNReal) • μ := by
    rw [Λ, Measure.restrict_add, Measure.restrict_smul, hμ, hδ, add_zero]
  have h := congrArg (fun m : Measure X => m.restrict D)
    (Measure.withDensity_rnDeriv_eq Ξ Λ Ξ_ac)
  change (Λ.withDensity (Ξ.rnDeriv Λ)).restrict D = Ξ.restrict D at h
  rw [restrict_withDensity Dm, hΛ, withDensity_smul_measure, ← hk, hΞ] at h
  have hm := congrArg (fun m : Measure X => (m univ).toReal) h
  change (((2 : ENNReal) • κ) univ).toReal = (μ univ).toReal at hm
  norm_num [κ, Measure.smul_apply, smul_eq_mul, μ_mass, ENNReal.toReal_mul, ENNReal.toReal_div] at hm

end Counterexample365225

theorem OMA.solution : type_of% @OMA.S_mo_365225.main := by
  intro h
  open Counterexample365225 in
  exact κ_ne (h K ξ lam Ξ Λ κ K_compact ξ_meas lam_meas
    (fun n x _ => ⟨ξ_pos n x, ξ_le_lam n x, lam_lt_top n x⟩)
    inferInstance inferInstance inferInstance Ξ_supported Λ_supported κ_supported
    ξ_limit lam_limit ratio_limit Λ_not_ac μ_ac Ξ_ac)
