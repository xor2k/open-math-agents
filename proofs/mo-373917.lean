import OMAStatements.S_mo_373917
import Mathlib
open OMA.S_mo_373917
open ProbabilityTheory MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_373917

lemma real_measure_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae h)

lemma gaussian_interval_bound :
    (gaussianReal 0 (1 / 20000)).real (Icc (-1 / 200) (-1 / 1000)) ≥ 1 / 500 := by
  let I : Set ℝ := Icc (-1 / 200) (-1 / 1000)
  have hpdf : ∀ x ∈ I, ENNReal.ofReal (1 / 2) ≤ gaussianPDF 0 (1 / 20000) x := by
    intro x hx
    rw [gaussianPDF_def]
    apply ENNReal.ofReal_le_ofReal
    have hx₁ : (-1 / 200 : ℝ) ≤ x := hx.1
    have hx₂ : x ≤ (-1 / 1000 : ℝ) := hx.2
    have hxq : x ^ 2 ≤ 1 / 40000 := by
      nlinarith [mul_nonneg (show 0 ≤ x + 1 / 200 by linarith)
        (show 0 ≤ 1 / 200 - x by linarith)]
    have hs : Real.sqrt (2 * π * (1 / 20000)) ≤ 1 := by
      apply (Real.sqrt_le_iff).2
      constructor
      · norm_num
      · nlinarith [Real.pi_lt_four]
    have hsp : 0 < Real.sqrt (2 * π * (1 / 20000)) :=
      Real.sqrt_pos.2 (by positivity)
    have hi : 1 ≤ (Real.sqrt (2 * π * (1 / 20000)))⁻¹ := by
      have hh := (inv_le_inv₀ (show (0 : ℝ) < 1 by norm_num) hsp).2 hs
      simpa using hh
    have hexp : (1 / 2 : ℝ) ≤ rexp (-(x ^ 2) / (2 * (1 / 20000))) := by
      apply le_trans _ (Real.add_one_le_exp (-(x ^ 2) / (2 * (1 / 20000))))
      rw [show -(x ^ 2) / (2 * (1 / 20000)) = -10000 * x ^ 2 by ring]
      linarith only [hxq]
    unfold gaussianPDFReal
    push_cast
    simp only [sub_zero]
    nlinarith [mul_nonneg (show 0 ≤ (Real.sqrt (2 * π * (1 / 20000)))⁻¹ - 1 by linarith)
      (Real.exp_nonneg (-(x ^ 2) / (2 * (1 / 20000))))]
  have hl : ENNReal.ofReal (1 / 500) ≤ gaussianReal 0 (1 / 20000) I := by
    rw [gaussianReal_apply 0 (by norm_num : (1 / 20000 : ℝ≥0) ≠ 0)]
    calc
      ENNReal.ofReal (1 / 500) = ∫⁻ x in I, ENNReal.ofReal (1 / 2) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        dsimp [I]
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with x hx
        exact hpdf x hx
  have hh := ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 (1 / 20000)) I) hl
  change (ENNReal.ofReal (1 / 500)).toReal ≤ _ at hh
  rwa [ENNReal.toReal_ofReal (by norm_num)] at hh

lemma hitTime_lower_of_safe {Ω : Type*} {Y : ℝ → Ω → ℝ} {T : ℝ} {ω : Ω}
    (h : ω ∈ safePath Y T) : ENNReal.ofReal T ≤ hitTime Y ω := by
  rcases h with ⟨d, hd, hY⟩
  apply le_sInf
  rintro _ ⟨r, hr, rfl, hYr⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! hrt
  exact (not_le_of_gt hd) ((hY r ⟨hr, hrt.le⟩).trans hYr)

lemma hitTime_pos_of_lt {Ω : Type*} {Y : ℝ → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (h : (t : ℝ≥0∞) < hitTime Y ω) : 0 < Y t ω := by
  by_contra! hY
  exact (not_le_of_gt h) (sInf_le ⟨(t : ℝ), t.coe_nonneg, ENNReal.coe_nnreal_eq t, hY⟩)

end OMA.S_mo_373917

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_373917.main := by
  intro Ω _ P _ Y W hB hRec
  classical
  have hLoss : lossTime P Y ≤ ENNReal.ofReal (1 / 10000) := by
    by_contra! h
    let t : ℝ≥0 := 1 / 20000
    have ht : (t : ℝ) = 1 / 20000 := by norm_num [t]
    have htT : (t : ℝ≥0∞) < ENNReal.ofReal (1 / 10000) := by
      rw [ENNReal.coe_nnreal_eq, ht]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    let E : Set Ω := {ω | (t : ℝ≥0∞) < hitTime Y ω}
    let p : ℝ := P.real E
    have hp : 0 < p := by
      have hsafe : P.real (safePath Y (1 / 10000)) ≠ 0 := by
        intro hz
        exact (not_le_of_gt h) (sInf_le ⟨1 / 10000, by norm_num, rfl, hz⟩)
      have hs : 0 < P.real (safePath Y (1 / 10000)) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hsafe)
      exact hs.trans_le (measureReal_mono fun _ hw => htT.trans_le (hitTime_lower_of_safe hw))
    have hlog : Real.log p ≤ 0 := Real.log_nonpos hp.le measureReal_le_one
    have hEq : ∀ᵐ ω ∂P, ω ∈ E →
        Y t ω = 1 / 10000 + (t : ℝ) + W t ω + (1 / 2) * Real.log p := by
      filter_upwards [hRec t (htT.trans h)] with ω hw hω
      have hy : 0 < Y t ω := hitTime_pos_of_lt hω
      simpa only [max_eq_left (show 0 ≤ Y t ω + 1 by linarith),
        min_eq_left (show 1 ≤ Y t ω + 1 by linarith), mul_one] using hw
    have hW : HasLaw (W t) (gaussianReal 0 t) P := hB.toIsPreBrownianReal.hasLaw_eval t
    let I : Set ℝ := Icc (-1 / 200) (-1 / 1000)
    have hI : MeasurableSet I := measurableSet_Icc
    have hsmall : p ≤ 1 - 1 / 500 := by
      have hm : p ≤ P.real {ω | W t ω ∈ Iᶜ} := by
        apply real_measure_mono_ae
        filter_upwards [hEq] with ω hw hω
        have hy : 0 < Y t ω := hitTime_pos_of_lt hω
        change W t ω ∉ I
        intro hwin
        have hb : W t ω ≤ -1 / 1000 := hwin.2
        linarith [hw hω]
      have he := hW.measure_eq (p := fun x => x ∈ Iᶜ) hI.compl
      change p ≤ (P {ω | W t ω ∈ Iᶜ}).toReal at hm
      rw [he] at hm
      change p ≤ (gaussianReal 0 t).real Iᶜ at hm
      rw [measureReal_compl hI] at hm
      have hu : (gaussianReal 0 t).real univ = 1 := by simp [Measure.real]
      rw [hu] at hm
      have hb : 1 / 500 ≤ (gaussianReal 0 t).real I := gaussian_interval_bound
      linarith
    let b : ℝ := -(1 / 10000 + (t : ℝ) + (1 / 2) * Real.log p)
    have htail : p ≤ P.real {ω | b ≤ W t ω} := by
      apply real_measure_mono_ae
      filter_upwards [hEq] with ω hw hω
      have hy : 0 < Y t ω := hitTime_pos_of_lt hω
      change b ≤ W t ω
      dsimp [b]
      linarith [hw hω]
    have hi : Integrable (fun ω => rexp (4 * W t ω)) P := by
      have hg := integrable_exp_mul_gaussianReal (μ := 0) (v := t) 4
      rw [← hW.map_eq] at hg
      exact (integrable_map_measure hg.aestronglyMeasurable hW.aemeasurable).mp hg
    have hm := htail.trans (measure_ge_le_exp_mul_mgf (X := W t)
      b (show (0 : ℝ) ≤ 4 by norm_num) hi)
    rw [mgf_gaussianReal hW.map_eq, ← Real.exp_add] at hm
    have hl := (Real.log_le_iff_le_exp hp).2 hm
    have hlog' := Real.log_le_sub_one_of_pos hp
    dsimp [b] at hl
    linarith
  have hzero : ∃ T : ℝ, 0 ≤ T ∧ P.real (safePath Y T) = 0 := by
    by_contra! hn
    have he : {u : ℝ≥0∞ | ∃ T : ℝ, 0 ≤ T ∧
        u = ENNReal.ofReal T ∧ P.real (safePath Y T) = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨T, hT, _, hz⟩
      exact hn T hT hz
    unfold lossTime at hLoss
    rw [he, _root_.sInf_empty] at hLoss
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hLoss)
  obtain ⟨T, hT, hz⟩ := hzero
  refine ⟨hLoss, ?_, ?_⟩
  · have hm := measureReal_mono (μ := P) (s₁ := {ω | ∀ t : ℝ, 0 ≤ t → ω ∈ safePath Y t})
        (s₂ := safePath Y T) (fun _ hw => hw T hT)
    exact le_antisymm (hm.trans_eq hz) measureReal_nonneg
  · intro hsc
    have hm : P.real {ω | hitTime Y ω = ⊤} ≤ P.real (safePath Y T) := by
      apply real_measure_mono_ae
      filter_upwards [hsc] with ω hω hhit
      have hn : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
      obtain ⟨r, hr, hmin⟩ :=
        (hω hhit T hT).exists_isMinOn hn isCompact_Icc
      have hp : 0 < Y r ω := by
        by_contra! hy
        have hh : hitTime Y ω ≤ ENNReal.ofReal r := sInf_le ⟨r, hr.1, rfl, hy⟩
        rw [show hitTime Y ω = ⊤ from hhit] at hh
        exact ENNReal.ofReal_ne_top (top_le_iff.mp hh)
      exact ⟨Y r ω, hp, fun q hq => hmin hq⟩
    exact le_antisymm (hm.trans_eq hz) measureReal_nonneg
