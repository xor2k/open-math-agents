import OMAStatements.S_mo_233437
import Mathlib
open MeasureTheory Set


namespace H233437

lemma diffb {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (k b : ℝ)
    (h1 : μ.real {ω | X ω < b ∧ b ≤ Y ω} ≤ k * μ.real {ω | X ω < b})
    (h2 : μ.real {ω | Y ω < b ∧ b ≤ X ω} ≤ k * μ.real {ω | b ≤ X ω}) (hk : 0 ≤ k) :
    |μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω}| ≤ k := by
  have mA : MeasurableSet {ω | b ≤ X ω ∧ b ≤ Y ω} :=
    (measurableSet_le measurable_const hX).inter (measurableSet_le measurable_const hY)
  have e1 : μ.real {ω | b ≤ Y ω} = μ.real {ω | X ω < b ∧ b ≤ Y ω} + μ.real {ω | b ≤ X ω ∧ b ≤ Y ω} := by
    rw [← measureReal_union _ mA]
    · congr 1; ext ω; simp only [mem_setOf_eq, mem_union]; constructor
      · intro h; by_cases hx : X ω < b
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨not_lt.1 hx, h⟩
      · rintro (h | h) <;> exact h.2
    · rw [Set.disjoint_left]; rintro ω ⟨h, -⟩ ⟨h', -⟩; linarith
  have e2 : μ.real {ω | b ≤ X ω} = μ.real {ω | Y ω < b ∧ b ≤ X ω} + μ.real {ω | b ≤ X ω ∧ b ≤ Y ω} := by
    rw [← measureReal_union _ mA]
    · congr 1; ext ω; simp only [mem_setOf_eq, mem_union]; constructor
      · intro h; by_cases hy : Y ω < b
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨h, not_lt.1 hy⟩
      · rintro (h | h)
        · exact h.2
        · exact h.1
    · rw [Set.disjoint_left]; rintro ω ⟨h, -⟩ ⟨-, h'⟩; linarith
  have p1 : μ.real {ω | X ω < b} ≤ 1 := measureReal_le_one
  have p2 : μ.real {ω | b ≤ X ω} ≤ 1 := measureReal_le_one
  have q1 : 0 ≤ μ.real {ω | X ω < b ∧ b ≤ Y ω} := measureReal_nonneg
  have q2 : 0 ≤ μ.real {ω | Y ω < b ∧ b ≤ X ω} := measureReal_nonneg
  rw [e1, e2, abs_le]
  constructor <;> nlinarith

lemma anti {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    Antitone (fun t : ℝ => μ.real {a | t ≤ f a}) := by
  intro s t hst
  exact measureReal_mono (fun a (h : t ≤ f a) => (le_trans hst h : s ≤ f a))

lemma gen {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (M k : ℝ) (hk : 0 ≤ k)
    (hM : 0 < M)
    (hae : ∀ᵐ ω ∂μ, X ω ∈ Ioc 0 M ∧ Y ω ∈ Ioc 0 M)
    (hb : ∀ b ∈ Ioc 0 M, |μ.real {ω | b ≤ Y ω} - μ.real {ω | b ≤ X ω}| ≤ k)
    (G : ℝ → ℝ) (hG : Measurable G) (hc : ContinuousOn G (Icc 0 M)) (hs : StrictMonoOn G (Icc 0 M))
    (h0 : G 0 = 0) :
    |(∫ ω, G (Y ω) ∂μ) - (∫ ω, G (X ω) ∂μ)| ≤ k * G M := by
  have bnd : ∀ Z : Ω → ℝ, Measurable Z → (∀ᵐ ω ∂μ, Z ω ∈ Ioc 0 M) →
      Integrable (fun ω => G (Z ω)) μ ∧ 0 ≤ᵐ[μ] (fun ω => G (Z ω)) ∧
      (fun ω => G (Z ω)) ≤ᵐ[μ] (fun _ => G M) := by
    intro Z hZ hZae
    have h1 : ∀ᵐ ω ∂μ, 0 ≤ G (Z ω) ∧ G (Z ω) ≤ G M := by
      filter_upwards [hZae] with ω hω
      have a : (0:ℝ) ∈ Icc 0 M := ⟨le_rfl, hM.le⟩
      have b : Z ω ∈ Icc 0 M := Ioc_subset_Icc_self hω
      have c : M ∈ Icc 0 M := ⟨hM.le, le_rfl⟩
      exact ⟨h0 ▸ hs.monotoneOn a b hω.1.le, hs.monotoneOn b c hω.2⟩
    refine ⟨?_, ?_, ?_⟩
    · refine Integrable.of_bound (C := G M) (hG.comp hZ).aestronglyMeasurable ?_
      filter_upwards [h1] with ω hω
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2]
    · filter_upwards [h1] with ω hω using hω.1
    · filter_upwards [h1] with ω hω using hω.2
  obtain ⟨iY, nY, uY⟩ := bnd Y hY (by filter_upwards [hae] with ω h using h.2)
  obtain ⟨iX, nX, uX⟩ := bnd X hX (by filter_upwards [hae] with ω h using h.1)
  rw [iY.integral_eq_integral_Ioc_meas_le nY uY, iX.integral_eq_integral_Ioc_meas_le nX uX]
  have int : ∀ f : Ω → ℝ, IntegrableOn (fun t : ℝ => μ.real {a | t ≤ f a}) (Ioc 0 (G M)) := by
    intro f
    exact (AntitoneOn.integrableOn_isCompact isCompact_Icc ((anti μ f).antitoneOn _)).mono_set Ioc_subset_Icc_self
  rw [← integral_sub (int _) (int _)]
  have hGM : 0 ≤ G M := h0 ▸ hs.monotoneOn ⟨le_rfl, hM.le⟩ ⟨hM.le, le_rfl⟩ hM.le
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (G M)) (C := k)
    (f := fun t => μ.real {a | t ≤ G (Y a)} - μ.real {a | t ≤ G (X a)}) measure_Ioc_lt_top ?_
  · rw [Real.volume_real_Ioc_of_le hGM, sub_zero] at this
    rw [Real.norm_eq_abs] at this
    linarith
  intro t ht
  obtain ⟨b, hbI, hbt⟩ : t ∈ G '' Icc 0 M := by
    apply intermediate_value_Icc hM.le hc
    rw [h0]; exact Ioc_subset_Icc_self ht
  have hb0 : b ≠ 0 := by rintro rfl; rw [h0] at hbt; linarith [ht.1]
  have hbI' : b ∈ Ioc 0 M := ⟨lt_of_le_of_ne hbI.1 (Ne.symm hb0), hbI.2⟩
  have conv : ∀ Z : Ω → ℝ, (∀ᵐ ω ∂μ, Z ω ∈ Ioc 0 M) →
      μ.real {a | t ≤ G (Z a)} = μ.real {a | b ≤ Z a} := by
    intro Z hZ
    apply measureReal_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hZ] with ω hω
    show t ≤ G (Z ω) ↔ b ≤ Z ω
    rw [← hbt]
    exact hs.le_iff_le hbI (Ioc_subset_Icc_self hω)
  rw [conv Y (by filter_upwards [hae] with ω h using h.2),
    conv X (by filter_upwards [hae] with ω h using h.1), Real.norm_eq_abs]
  exact hb b hbI'

lemma bnds {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (M : ℝ) (hZ : ∀ᵐ ω ∂μ, Z ω ∈ Ioc 0 M) :
    0 ≤ ∫ ω, Real.log (1 + Z ω) ∂μ ∧ ∫ ω, Real.log (1 + Z ω) ∂μ ≤ Real.log (1 + M) := by
  have h1 : ∀ᵐ ω ∂μ, 0 ≤ Real.log (1 + Z ω) ∧ Real.log (1 + Z ω) ≤ Real.log (1 + M) := by
    filter_upwards [hZ] with ω hω
    exact ⟨Real.log_nonneg (by linarith [hω.1]),
      Real.log_le_log (by linarith [hω.1]) (by linarith [hω.2])⟩
  constructor
  · exact integral_nonneg_of_ae (by filter_upwards [h1] with ω h using h.1)
  · have := norm_integral_le_of_norm_le_const (μ := μ) (C := Real.log (1 + M))
      (f := fun ω => Real.log (1 + Z ω)) (by
        filter_upwards [h1] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this

end H233437

open H233437 in
theorem OMA.solution : type_of% @OMA.S_mo_233437.main := by
  intro Ω _ μ _ X Y M k hM hk _ hX hY hae hH
  have hb := fun b (h : b ∈ Ioc 0 M) => diffb μ X Y hX hY k b (hH b h).1 (hH b h).2 hk.le
  have hc1 : ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Icc 0 M) := by
    apply ContinuousOn.log (by fun_prop)
    intro x hx; have := hx.1; linarith
  have hs1 : StrictMonoOn (fun x : ℝ => Real.log (1 + x)) (Icc 0 M) := by
    intro x hx y _ hxy
    exact Real.log_lt_log (by linarith [hx.1]) (by linarith)
  have m1 := gen μ X Y hX hY M k hk.le hM hae hb (fun x : ℝ => Real.log (1 + x))
    (by fun_prop) hc1 hs1 (by simp)
  have m2 := gen μ X Y hX hY M k hk.le hM hae hb (fun x : ℝ => (Real.log (1 + x)) ^ 2)
    (by fun_prop) (hc1.pow 2) (by
      intro x hx y hy hxy
      have h0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
      have := hs1 hx hy hxy
      simp only at this ⊢
      nlinarith) (by simp)
  obtain ⟨a0, a1⟩ := bnds μ Y M (by filter_upwards [hae] with ω h using h.2)
  obtain ⟨c0, c1⟩ := bnds μ X M (by filter_upwards [hae] with ω h using h.1)
  simp only [OMA.S_mo_233437.variance, OMA.S_mo_233437.logTransform, Function.comp] at m1 m2 ⊢
  refine ⟨m1, ?_⟩
  set a := ∫ ω, Real.log (1 + Y ω) ∂μ
  set c := ∫ ω, Real.log (1 + X ω) ∂μ
  set L := Real.log (1 + M)
  have e : |a ^ 2 - c ^ 2| ≤ k * L * (2 * L) := by
    rw [show a ^ 2 - c ^ 2 = (a - c) * (a + c) by ring, abs_mul]
    apply mul_le_mul m1 _ (abs_nonneg _) (by nlinarith [abs_nonneg (a - c), m1])
    rw [abs_of_nonneg (by linarith)]; linarith
  calc _ = |((∫ ω, Real.log (1 + Y ω) ^ 2 ∂μ) - ∫ ω, Real.log (1 + X ω) ^ 2 ∂μ) - (a ^ 2 - c ^ 2)| := by ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by nlinarith
