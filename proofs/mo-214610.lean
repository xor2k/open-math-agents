import OMAStatements.S_mo_214610

open MeasureTheory Set Function
open scoped ENNReal

namespace OMA.S_mo_214610

noncomputable section

private abbrev ShiftSpace := ℕ → Fin 2
private abbrev Circle := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure (volume : Measure Circle) := ⟨by simp⟩

private def angle : ℝ := Real.sqrt 2 - 1

private lemma angle_pos : 0 < angle := by
  unfold angle
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private lemma angle_lt_one : angle < 1 := by
  unfold angle
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private lemma angle_irrational : Irrational angle := by
  simpa [angle] using (irrational_sqrt_two.sub_ratCast (1 : ℚ))

private def rotate (x : Circle) : Circle := x + (angle : Circle)

private lemma ergodic_rotate : Ergodic rotate (volume : Measure Circle) := by
  apply AddCircle.ergodic_add_right.mpr
  rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact angle_irrational

private def representative (x : Circle) : ℝ := AddCircle.equivIco (1 : ℝ) 0 x

private lemma measurable_representative : Measurable representative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

private lemma representative_mem (x : Circle) : representative x ∈ Ico (0 : ℝ) 1 := by
  simpa [representative] using (AddCircle.equivIco (1 : ℝ) 0 x).property

private lemma representative_coe (r : ℝ) : representative (r : Circle) = Int.fract r := by
  simp [representative]

private def digit (x : Circle) : Fin 2 := if 1 ≤ representative x + angle then 1 else 0

private lemma measurable_digit : Measurable digit := by
  exact Measurable.ite (measurableSet_le measurable_const
    (measurable_representative.add_const angle)) measurable_const measurable_const

private def itinerary (x : Circle) : ShiftSpace := fun n => digit (rotate^[n] x)

private lemma measurable_itinerary : Measurable itinerary :=
  measurable_pi_lambda _ fun n => measurable_digit.comp (ergodic_rotate.measurable.iterate n)

private lemma itinerary_semiconj : Semiconj itinerary rotate shift := by
  intro x
  funext n
  exact congrArg digit (Function.iterate_succ_apply rotate n x).symm

private def baseMeasure : Measure ShiftSpace := (volume : Measure Circle).map itinerary

private instance : IsProbabilityMeasure baseMeasure :=
  Measure.isProbabilityMeasure_map measurable_itinerary.aemeasurable

/-- adapted from `continuous_symbolicShift` in Erdos656.erdos_656.lean -/
private lemma measurable_shift : Measurable (shift : ShiftSpace → ShiftSpace) :=
  measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)

private lemma ergodic_shift : Ergodic shift baseMeasure :=
  (measurable_itinerary.measurePreserving volume).ergodic_of_ergodic_semiconj
    ergodic_rotate measurable_shift itinerary_semiconj

private def roof (a : ShiftSpace) : ℝ := if a 0 = 0 then 1 else 2

private lemma roof_ge_one (a : ShiftSpace) : 1 ≤ roof a := by
  unfold roof
  split <;> norm_num

private lemma holder_roof : IsHolder roof := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro a b n hab
  cases n with
  | zero =>
      simp only [pow_zero, mul_one, roof]
      split <;> split <;> norm_num
  | succ n =>
      have h := hab 0 (Nat.zero_lt_succ n)
      rw [show roof a = roof b by simp [roof, h], sub_self, abs_zero]
      positivity

private lemma roof_itinerary (x : Circle) :
    roof (itinerary x) = 1 + angle + representative x - representative (rotate x) := by
  have hx := representative_mem x
  have hrotate : rotate x = ((representative x + angle : ℝ) : Circle) := by
    simp [rotate, representative]
  rw [hrotate, representative_coe]
  have h₀ : 0 ≤ representative x + angle := add_nonneg hx.1 angle_pos.le
  have h₂ : representative x + angle < 2 := by linarith [hx.2, angle_lt_one]
  simp only [roof, itinerary, Function.iterate_zero_apply, digit]
  by_cases h : 1 ≤ representative x + angle
  · have hf : ⌊representative x + angle⌋ = (1 : ℤ) := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast h, by exact_mod_cast h₂⟩
    simp [Int.fract, hf, h]
    ring
  · have hf : ⌊representative x + angle⌋ = (0 : ℤ) := Int.floor_eq_zero_iff.mpr
      ⟨h₀, lt_of_not_ge h⟩
    simp [Int.fract, hf, h]
    ring

/-- A finite invariant measure rules out almost-sure strict increase of a real observable. -/
private lemma not_ae_increase {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {w : X → ℝ} (hw : Measurable w) : ¬ ∀ᵐ x ∂μ, w x < w (T x) := by
  intro h
  let b (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.arctan r + Real.pi / 2)
  have hb : Measurable b := (Real.measurable_arctan.add_const _).ennreal_ofReal
  have hbmono : StrictMono b := by
    intro r s hrs
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith [Real.neg_pi_div_two_lt_arctan s])).2
    exact add_lt_add_of_lt_of_le (Real.arctan_strictMono hrs) le_rfl
  let g := b ∘ w
  have hg : Measurable g := hb.comp hw
  have hfinite : (∫⁻ x, g x ∂μ) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∫⁻ x, g x ∂μ) ≤ ∫⁻ _ : X, ENNReal.ofReal Real.pi ∂μ := by
        apply lintegral_mono
        intro x
        exact ENNReal.ofReal_le_ofReal (by linarith [Real.arctan_lt_pi_div_two (w x)])
      _ < ∞ := by simp
  have hlt : (∫⁻ x, g x ∂μ) < ∫⁻ x, g (T x) ∂μ :=
    lintegral_strict_mono (IsProbabilityMeasure.ne_zero μ)
      (hg.comp hT.measurable).aemeasurable hfinite
      (h.mono fun _ hx => hbmono hx)
  rw [hT.lintegral_comp hg] at hlt
  exact (lt_irrefl _) hlt

private lemma no_rational_cohomology : ¬ ∃ c : ℚ, CohomologousToConst baseMeasure roof c := by
  rintro ⟨c, u, hu, h⟩
  have hpull := ae_of_ae_map measurable_itinerary.aemeasurable h
  let w : Circle → ℝ := fun x => u (itinerary x) + representative x
  have hw : Measurable w := (hu.comp measurable_itinerary).add measurable_representative
  have hdiff : ∀ᵐ x ∂(volume : Measure Circle), w (rotate x) - w x = 1 + angle - c := by
    filter_upwards [hpull] with x hx
    rw [roof_itinerary, ← itinerary_semiconj x] at hx
    dsimp [w]
    linarith
  have hc : (c : ℝ) = 1 + angle := by
    rcases lt_trichotomy (c : ℝ) (1 + angle) with hlt | heq | hgt
    · exfalso
      apply not_ae_increase ergodic_rotate.toMeasurePreserving hw
      filter_upwards [hdiff] with x hx
      linarith
    · exact heq
    · exfalso
      apply not_ae_increase ergodic_rotate.toMeasurePreserving hw.neg
      filter_upwards [hdiff] with x hx
      change -w x < -w (rotate x)
      linarith
  exact irrational_sqrt_two ⟨c, by linarith [hc, show angle = Real.sqrt 2 - 1 from rfl]⟩

private def roofInt (a : ShiftSpace) : ℤ := if a 0 = 0 then 1 else 2

private lemma roof_eq_int (a : ShiftSpace) : roof a = (roofInt a : ℝ) := by
  unfold roof roofInt
  split <;> norm_num

private lemma fract_timeOne (p : ShiftSpace × ℝ) :
    Int.fract (timeOne roof p).2 = Int.fract p.2 := by
  classical
  unfold timeOne
  split
  · rename_i h
    change Int.fract (p.2 + 1 - birkhoffS roof (Nat.find h) p.1) = Int.fract p.2
    rw [birkhoffS, Finset.sum_congr rfl (fun i _ => roof_eq_int (shift^[i] p.1)),
      ← Int.cast_sum, Int.fract_sub_intCast, Int.fract_add_one]
  · rfl

/-- The fractional part of the height gives a nontrivial invariant set. -/
private lemma not_ergodic_suspension : ¬ Ergodic (timeOne roof) (suspMeasure baseMeasure roof) := by
  intro h
  let s : Set (ShiftSpace × ℝ) := {p | Int.fract p.2 < 1 / 2}
  have hs : MeasurableSet s := measurableSet_lt measurable_snd.fract measurable_const
  have hinv : timeOne roof ⁻¹' s = s := by
    ext p
    change Int.fract (timeOne roof p).2 < 1 / 2 ↔ Int.fract p.2 < 1 / 2
    rw [fract_timeOne]
  have rectangle (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
      0 < suspMeasure baseMeasure roof ((univ : Set ShiftSpace) ×ˢ Ioo a b) := by
    have hsub : (univ : Set ShiftSpace) ×ˢ Ioo a b ⊆ suspSet roof := by
      rintro ⟨x, t⟩ ht
      exact ⟨ha.trans ht.2.1.le, ht.2.2.le.trans (hb.trans (roof_ge_one x))⟩
    rw [suspMeasure, Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Ioo),
      inter_eq_left.mpr hsub, Measure.prod_prod, measure_univ, one_mul, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hspos : 0 < suspMeasure baseMeasure roof s := by
    refine (rectangle 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)).trans_le
      (measure_mono ?_)
    rintro ⟨x, t⟩ ht
    change Int.fract t < 1 / 2
    rw [Int.fract_eq_self.mpr ⟨ht.2.1.le, ht.2.2.trans (by norm_num)⟩]
    exact ht.2.2
  have hcpos : 0 < suspMeasure baseMeasure roof sᶜ := by
    refine (rectangle (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)).trans_le
      (measure_mono ?_)
    rintro ⟨x, t⟩ ht
    change ¬ Int.fract t < 1 / 2
    rw [Int.fract_eq_self.mpr ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.2.1.le, ht.2.2⟩]
    exact not_lt_of_ge ht.2.1.le
  exact (h.toPreErgodic.measure_self_or_compl_eq_zero hs hinv).elim hspos.ne' hcpos.ne'

end

end OMA.S_mo_214610

open OMA.S_mo_214610 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214610.main) := by
  intro h
  exact not_ergodic_suspension (h 2 baseMeasure roof inferInstance ergodic_shift holder_roof
    (fun a => zero_lt_one.trans_le (roof_ge_one a)) no_rational_cohomology)
