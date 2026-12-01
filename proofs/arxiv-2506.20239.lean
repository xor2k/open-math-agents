import OMAStatements.S_arxiv_2506_20239

open MeasureTheory Set OMA.S_arxiv_2506_20239
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem scores_upper (tests : Set (Set α)) {f : α → ℝ}
    (hf : MemLp f ∞ μ) {h : ℝ} (hh : 0 < h) :
    lpNorm f ∞ μ ∈ upperBounds (scores μ tests f h) := by
  intro r hr
  rcases hr with rfl | ⟨C, _, hC, rfl⟩
  · exact lpNorm_nonneg
  · have : IsFiniteMeasure (μ.restrict C) := isFiniteMeasure_restrict.mpr hC.ne
    have hae : ∀ᵐ x ∂μ.restrict C, ‖f x‖ ≤ lpNorm f ∞ μ :=
      ae_mono Measure.restrict_le_self (ae_le_lpNorm_exponent_top hf)
    have hint : ‖∫ x in C, f x ∂μ‖ ≤ lpNorm f ∞ μ * μ.real C := by
      simpa only [measureReal_def, Measure.restrict_apply_univ] using
        norm_integral_le_of_norm_le_const hae
    apply (div_le_iff₀ (add_pos_of_nonneg_of_pos measureReal_nonneg hh)).mpr
    exact hint.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh.le) lpNorm_nonneg)

private theorem score_compare {a b h₁ h₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₁ / h₂ * (b / (a + h₁)) ≤ b / (a + h₂) ∧ b / (a + h₂) ≤ b / (a + h₁) := by
  have hh₂ := hh₁.trans_le hle
  have hd₁ := add_pos_of_nonneg_of_pos ha hh₁
  have hd₂ := add_pos_of_nonneg_of_pos ha hh₂
  refine ⟨?_, div_le_div_of_nonneg_left hb hd₁ (add_le_add_right hle a)⟩
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_div]
  apply (div_le_div_iff₀ (mul_pos hh₂ hd₁) hd₂).mpr
  have hden : h₁ * (a + h₂) ≤ h₂ * (a + h₁) := by
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hle)]
  nlinarith only [mul_le_mul_of_nonneg_left hden hb]

private theorem sSup_scores_compare (tests : Set (Set α)) {f : α → ℝ}
    (hf : MemLp f ∞ μ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₁ / h₂ * sSup (scores μ tests f h₁) ≤ sSup (scores μ tests f h₂) ∧
      sSup (scores μ tests f h₂) ≤ sSup (scores μ tests f h₁) := by
  have hh₂ := hh₁.trans_le hle
  have hzero (h : ℝ) : 0 ∈ scores μ tests f h := Or.inl rfl
  have hmem {C : Set α} (ht : C ∈ tests) (hC : μ C < ∞) (h : ℝ) :
      ‖∫ x in C, f x ∂μ‖ / (μ.real C + h) ∈ scores μ tests f h :=
    Or.inr ⟨C, ht, hC, rfl⟩
  have hbdd {h : ℝ} (hh : 0 < h) : BddAbove (scores μ tests f h) :=
    ⟨_, scores_upper tests hf hh⟩
  constructor
  · rw [mul_comm (h₁ / h₂), ← le_div_iff₀ (div_pos hh₁ hh₂)]
    refine csSup_le ⟨0, hzero h₁⟩ ?_
    intro r hr
    apply (le_div_iff₀ (div_pos hh₁ hh₂)).mpr
    rw [mul_comm]
    rcases hr with rfl | ⟨C, ht, hC, rfl⟩
    · simpa only [mul_zero] using le_csSup (hbdd hh₂) (hzero h₂)
    · exact (score_compare measureReal_nonneg (norm_nonneg _) hh₁ hle).1.trans
        (le_csSup (hbdd hh₂) (hmem ht hC h₂))
  · refine csSup_le ⟨0, hzero h₂⟩ ?_
    intro r hr
    rcases hr with rfl | ⟨C, ht, hC, rfl⟩
    · exact le_csSup (hbdd hh₁) (hzero h₁)
    · exact (score_compare measureReal_nonneg (norm_nonneg _) hh₁ hle).2.trans
        (le_csSup (hbdd hh₁) (hmem ht hC h₁))

private theorem ratios_unit (tests : Set (Set α)) (m : Set (ModelFunction μ))
    {h : ℝ} (hh : 0 < h) : ratios μ tests m h ⊆ Icc 0 1 := by
  intro r hr
  rcases hr with rfl | ⟨p, _, q, _, hpq, rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hzero : 0 ∈ scores μ tests (p.val - q.val) h := Or.inl rfl
    have hu := scores_upper tests (p.property.2.sub q.property.2) hh
    exact ⟨div_nonneg (le_csSup ⟨_, hu⟩ hzero) hpq.le,
      (div_le_one₀ hpq).mpr (csSup_le ⟨0, hzero⟩ hu)⟩

private theorem ratios_bddBelow (tests : Set (Set α)) (m : Set (ModelFunction μ))
    {h : ℝ} (hh : 0 < h) : BddBelow (ratios μ tests m h) :=
  ⟨0, fun _ hr => (ratios_unit tests m hh hr).1⟩

private theorem kappa_compare (tests : Set (Set α)) (m : Set (ModelFunction μ))
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₁ / h₂ * kappa μ tests m h₁ ≤ kappa μ tests m h₂ ∧
      kappa μ tests m h₂ ≤ kappa μ tests m h₁ := by
  have hh₂ := hh₁.trans_le hle
  have hone (h : ℝ) : 1 ∈ ratios μ tests m h := Or.inl rfl
  have hmem {p q : ModelFunction μ} (hp : p ∈ m) (hq : q ∈ m)
      (hpq : 0 < lpNorm (p.val - q.val) ∞ μ) (h : ℝ) :
      sSup (scores μ tests (p.val - q.val) h) / lpNorm (p.val - q.val) ∞ μ ∈
        ratios μ tests m h :=
    Or.inr ⟨p, hp, q, hq, hpq, rfl⟩
  constructor
  · refine le_csInf ⟨1, hone h₂⟩ ?_
    intro r hr
    rcases hr with rfl | ⟨p, hp, q, hq, hpq, rfl⟩
    · exact (mul_le_mul_of_nonneg_left (csInf_le (ratios_bddBelow tests m hh₁) (hone h₁))
        (div_nonneg hh₁.le hh₂.le)).trans (by simpa using (div_le_one₀ hh₂).mpr hle)
    · have hratio := csInf_le (ratios_bddBelow tests m hh₁) (hmem hp hq hpq h₁)
      have hscore := (sSup_scores_compare tests (p.property.2.sub q.property.2) hh₁ hle).1
      refine (mul_le_mul_of_nonneg_left hratio (div_nonneg hh₁.le hh₂.le)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hscore hpq.le
  · refine le_csInf ⟨1, hone h₁⟩ ?_
    intro r hr
    rcases hr with rfl | ⟨p, hp, q, hq, hpq, rfl⟩
    · exact csInf_le (ratios_bddBelow tests m hh₂) (hone h₂)
    · have hscore := (sSup_scores_compare tests (p.property.2.sub q.property.2) hh₁ hle).2
      exact (csInf_le (ratios_bddBelow tests m hh₂) (hmem hp hq hpq h₂)).trans
        (div_le_div_of_nonneg_right hscore hpq.le)

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _
  let κ := kappa μ tests m
  change AntitoneOn κ (Ioi 0) ∧
    (∀ h₀ > 0, 0 < κ h₀ → ∀ h > 0, 0 < κ h) ∧
    ContinuousOn κ (Ioi 0) ∧
    ∀ h₁ > 0, ∀ h₂ > 0,
      |κ h₁ - κ h₂| ≤ |1 - min h₁ h₂ / max h₁ h₂| * κ (min h₁ h₂)
  have hordered (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      |κ a - κ b| ≤ |1 - a / b| * κ a := by
    obtain ⟨hl, hu⟩ : a / b * κ a ≤ κ b ∧ κ b ≤ κ a :=
      kappa_compare tests m ha hab
    have hd := (div_le_one₀ (ha.trans_le hab)).mpr hab
    rw [abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg (sub_nonneg.mpr hd)]
    linarith only [hl]
  have hmod (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) :
      |κ a - κ b| ≤ |1 - min a b / max a b| * κ (min a b) := by
    rcases le_total a b with hab | hba
    · simpa only [min_eq_left hab, max_eq_right hab] using hordered a b ha hab
    · rw [min_eq_right hba, max_eq_left hba, abs_sub_comm (κ a) (κ b)]
      exact hordered b a hb hba
  refine ⟨fun _ ha _ _ hab => (kappa_compare tests m ha hab).2, ?_, ?_, hmod⟩
  · intro h₀ hh₀ hpos h hh
    rcases le_total h h₀ with hle | hle
    · exact hpos.trans_le (kappa_compare tests m hh hle).2
    · exact (mul_pos (div_pos hh₀ hh) hpos).trans_le (kappa_compare tests m hh₀ hle).1
  · rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε * b, mul_pos hε hb, ?_⟩
    intro a ha hdist
    rw [Real.dist_eq] at hdist ⊢
    have hmin : 0 < min a b := lt_min ha hb
    have hmax : 0 < max a b := hb.trans_le (le_max_right _ _)
    have hk : κ (min a b) ≤ 1 :=
      csInf_le (ratios_bddBelow tests m hmin) (Or.inl rfl)
    calc
      |κ a - κ b| ≤ |1 - min a b / max a b| * κ (min a b) := hmod a ha b hb
      _ ≤ |1 - min a b / max a b| := mul_le_of_le_one_right (abs_nonneg _) hk
      _ = |a - b| / max a b := by
        rw [← div_self hmax.ne', ← sub_div, abs_div, abs_of_pos hmax, max_sub_min_eq_abs,
          abs_abs, abs_sub_comm b a]
      _ ≤ |a - b| / b := div_le_div_of_nonneg_left (abs_nonneg _) hb (le_max_right _ _)
      _ < ε := (div_lt_iff₀ hb).mpr hdist
