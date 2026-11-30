import OMAStatements.S_mo_478744
import Mathlib

namespace H478744

open MeasureTheory OMA.S_mo_478744

lemma project_meas {d : ℕ} : Measurable (project : (Fin d → ℝ) → Space d) :=
  measurable_pi_lambda _ fun i => ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).measurable

lemma nu_eq {d : ℕ} (r : ℝ) :
    (volume.restrict (Set.Ioo 0 r ×ˢ Set.univ) : Measure (ℝ × Space d)) =
      (volume.restrict (Set.Ioo 0 r)).prod (volume : Measure (Space d)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

lemma map_shift {d : ℕ} (r : ℝ) (y : Fin d → ℝ) :
    Measure.map (fun z : ℝ × Space d => (z.1, z.2 - project y))
      (volume.restrict (Set.Ioo 0 r ×ˢ Set.univ)) =
      volume.restrict (Set.Ioo 0 r ×ˢ Set.univ) := by
  rw [nu_eq]
  exact ((MeasurePreserving.id (volume.restrict (Set.Ioo 0 r))).prod
    (measurePreserving_sub_right (volume : Measure (Space d)) (project y))).map_eq

lemma meas_comp {d : ℕ} (r : ℝ) (F : ℝ → Space d → ℝ)
    (hF : AEStronglyMeasurable (fun z : ℝ × Space d => F z.1 z.2)
      (volume.restrict (Set.Ioo 0 r ×ˢ Set.univ))) :
    AEStronglyMeasurable (fun p : (Fin d → ℝ) × (ℝ × Space d) => F p.2.1 (p.2.2 - project p.1))
      ((volume : Measure (Fin d → ℝ)).prod (volume.restrict (Set.Ioo 0 r ×ˢ Set.univ))) := by
  have hm : Measurable (Function.uncurry fun (y : Fin d → ℝ) (z : ℝ × Space d) =>
      (z.1, z.2 - project y)) := by
    apply Measurable.prodMk
    · exact measurable_snd.fst
    · exact measurable_snd.snd.sub (project_meas.comp measurable_fst)
  have Θ := MeasurePreserving.skew_product (μc := volume.restrict (Set.Ioo 0 r ×ˢ Set.univ))
    (MeasurePreserving.id (volume : Measure (Fin d → ℝ))) hm
    (Filter.Eventually.of_forall fun y => map_shift r y)
  exact hF.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd.comp Θ.quasiMeasurePreserving)

noncomputable def K {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : ℝ :=
  ∏ i, Real.exp (-(y i ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

lemma k1_eq (t z : ℝ) : Real.exp (-(z ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) =
    Real.exp (-(1 / (4 * t)) * z ^ 2) / Real.sqrt (4 * Real.pi * t) := by
  congr 2; ring

lemma k1_int {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : ℝ => Real.exp (-(z ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)) := by
  simp_rw [k1_eq]
  exact (integrable_exp_neg_mul_sq (by positivity)).div_const _

lemma k1_integral {t : ℝ} (ht : 0 < t) :
    ∫ z : ℝ, Real.exp (-(z ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) = 1 := by
  simp_rw [k1_eq]
  rw [integral_div, integral_gaussian]
  have : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [this, div_self]
  positivity

lemma K_integrable {d : ℕ} {t : ℝ} (ht : 0 < t) : Integrable (K (d := d) t) := by
  unfold K
  rw [volume_pi]
  exact Integrable.fintype_prod (fun _ => k1_int ht)

lemma K_integral {d : ℕ} {t : ℝ} (ht : 0 < t) : ∫ y, K (d := d) t y = 1 := by
  unfold K
  rw [integral_fintype_prod_volume_eq_pow (fun z : ℝ =>
    Real.exp (-(z ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)), k1_integral ht, one_pow]

lemma K_nonneg {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : 0 ≤ K t y := by
  unfold K
  exact Finset.prod_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

lemma K_neg {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : K t (-y) = K t y := by
  unfold K
  simp

lemma K_meas {d : ℕ} : Measurable (fun p : ℝ × (Fin d → ℝ) => K p.1 p.2) := by
  unfold K
  fun_prop


lemma test_cont {d : ℕ} {g : Space d → ℝ} (hg : SmoothTest g) : Continuous g := by
  have hq : Topology.IsQuotientMap (project : (Fin d → ℝ) → Space d) :=
    (IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap
  exact hq.continuous_iff.mpr hg.continuous

lemma test_bdd {d : ℕ} {g : Space d → ℝ} (hg : SmoothTest g) : ∃ C, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image (test_cont hg)).isBounded.exists_norm_le
  exact ⟨C, fun x => hC _ ⟨x, trivial, rfl⟩⟩


lemma G_int {d : ℕ} (r : ℝ) (F : ℝ → Space d → ℝ)
    (hF : Integrable (fun z : ℝ × Space d => F z.1 z.2)
      (volume.restrict (Set.Ioo 0 r ×ˢ Set.univ))) :
    Integrable (fun p : (Fin d → ℝ) × (ℝ × Space d) => K (r - p.2.1) p.1 * ‖F p.2.1 p.2.2‖)
      ((volume : Measure (Fin d → ℝ)).prod (volume.restrict (Set.Ioo 0 r ×ˢ Set.univ))) := by
  have hKm : Measurable (fun p : (Fin d → ℝ) × (ℝ × Space d) => K (r - p.2.1) p.1) :=
    (K_meas (d := d)).comp (f := fun p : (Fin d → ℝ) × (ℝ × Space d) => (r - p.2.1, p.1))
      (by fun_prop)
  have hm : AEStronglyMeasurable
      (fun p : (Fin d → ℝ) × (ℝ × Space d) => K (r - p.2.1) p.1 * ‖F p.2.1 p.2.2‖)
      ((volume : Measure (Fin d → ℝ)).prod (volume.restrict (Set.Ioo 0 r ×ˢ Set.univ))) :=
    hKm.aestronglyMeasurable.mul
      (hF.1.norm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [integrable_prod_iff' hm]
  have hmem : ∀ᵐ z ∂(volume.restrict (Set.Ioo 0 r ×ˢ Set.univ) : Measure (ℝ × Space d)),
      z ∈ Set.Ioo 0 r ×ˢ (Set.univ : Set (Space d)) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  constructor
  · filter_upwards [hmem] with z hz
    have ht : 0 < r - z.1 := by have := hz.1.2; linarith
    exact (K_integrable ht).mul_const _
  · refine hF.norm.congr ?_
    filter_upwards [hmem] with z hz
    have ht : 0 < r - z.1 := by have := hz.1.2; linarith
    simp only [norm_mul, norm_norm]
    rw [integral_mul_const]
    have : ∫ y, ‖K (d := d) (r - z.1) y‖ = 1 := by
      rw [← K_integral ht]
      congr 1; funext y; exact Real.norm_of_nonneg (K_nonneg _ _)
    rw [this, one_mul]

lemma project_neg {d : ℕ} (y : Fin d → ℝ) : project (-y) = -project y := by
  funext i
  simp [project]

lemma key {d : ℕ} (r : ℝ) (F : ℝ → Space d → ℝ)
    (hF : IntegrableOn (fun z : ℝ × Space d => F z.1 z.2) (Set.Ioc 0 r ×ˢ Set.univ))
    (g : Space d → ℝ) (hg : SmoothTest g) :
    Integrable (fun x => (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x) ∧
    ∫ x, (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x =
      ∫ q in Set.Ioc 0 r, pairing (F q) (heat (r - q) g) := by
  set ν : Measure (ℝ × Space d) := volume.restrict (Set.Ioo 0 r ×ˢ Set.univ) with hν
  set μ : Measure ((Fin d → ℝ) × (ℝ × Space d)) := (volume : Measure (Fin d → ℝ)).prod ν with hμ
  have hF' : Integrable (fun z : ℝ × Space d => F z.1 z.2) ν :=
    hF.mono_set (Set.prod_mono Set.Ioo_subset_Ioc_self subset_rfl)
  obtain ⟨C, hC⟩ := test_bdd hg
  have gc := test_cont hg
  have hsm : Measurable (Function.uncurry fun (y : Fin d → ℝ) (z : ℝ × Space d) =>
      (z.1, z.2 - project y)) := by
    apply Measurable.prodMk
    · exact measurable_snd.fst
    · exact measurable_snd.snd.sub (project_meas.comp measurable_fst)
  have Θ : MeasurePreserving (fun p : (Fin d → ℝ) × (ℝ × Space d) =>
      (p.1, (p.2.1, p.2.2 - project p.1))) μ μ :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) hsm
      (Filter.Eventually.of_forall fun y => map_shift r y)
  have Θ2 : MeasurePreserving (fun p : (Fin d → ℝ) × (ℝ × Space d) =>
      (-p.1, (p.2.1, p.2.2 - project p.1))) μ μ :=
    MeasurePreserving.skew_product (Measure.measurePreserving_neg _) hsm
      (Filter.Eventually.of_forall fun y => map_shift r y)
  set Ψ : (Fin d → ℝ) × (ℝ × Space d) → ℝ :=
    fun p => K (r - p.2.1) p.1 * F p.2.1 (p.2.2 - project p.1) * g p.2.2 with hΨdef
  set Ψ' : (Fin d → ℝ) × (ℝ × Space d) → ℝ :=
    fun p => K (r - p.2.1) p.1 * F p.2.1 p.2.2 * g (p.2.2 - project p.1) with hΨ'def
  have hKm : Measurable (fun p : (Fin d → ℝ) × (ℝ × Space d) => K (r - p.2.1) p.1) :=
    (K_meas (d := d)).comp (f := fun p : (Fin d → ℝ) × (ℝ × Space d) => (r - p.2.1, p.1))
      (by fun_prop)
  have hΨ'm : AEStronglyMeasurable Ψ' μ :=
    (hKm.aestronglyMeasurable.mul
      (hF'.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
      (gc.measurable.comp (measurable_snd.snd.sub (project_meas.comp measurable_fst))).aestronglyMeasurable
  have hΨeq : Ψ = Ψ' ∘ (fun p : (Fin d → ℝ) × (ℝ × Space d) =>
      (-p.1, (p.2.1, p.2.2 - project p.1))) := by
    funext p
    simp only [Ψ, Ψ', Function.comp_apply, K_neg, project_neg, sub_neg_eq_add, sub_add_cancel]
  have hΨm : AEStronglyMeasurable Ψ μ := by
    rw [hΨeq]; exact hΨ'm.comp_measurePreserving Θ2
  have hG0 : Integrable (fun p : (Fin d → ℝ) × (ℝ × Space d) =>
      K (r - p.2.1) p.1 * ‖F p.2.1 p.2.2‖) μ := G_int r F hF'
  rw [← Θ.map_eq] at hG0
  have hG := hG0.comp_measurable Θ.measurable
  have hΨi : Integrable Ψ μ := by
    refine Integrable.mono' (hG.const_mul C) hΨm (Filter.Eventually.of_forall fun p => ?_)
    simp only [Ψ, Function.comp_apply, norm_mul, Real.norm_of_nonneg (K_nonneg _ _)]
    have := hC p.2.2
    have h0 : 0 ≤ K (r - p.2.1) p.1 * ‖F p.2.1 (p.2.2 - project p.1)‖ :=
      mul_nonneg (K_nonneg _ _) (norm_nonneg _)
    nlinarith
  have hΨ'i : Integrable Ψ' μ := by
    rw [← Θ2.map_eq] at hΨ'm ⊢
    rw [integrable_map_measure hΨ'm Θ2.measurable.aemeasurable, ← hΨeq]
    exact hΨi
  have hmem : ∀ q ∈ Set.Ioo (0 : ℝ) r, ¬ (r - q ≤ 0) := fun q hq => by
    have := hq.2; linarith
  have hI1 : Integrable (fun z : ℝ × Space d => ∫ y, Ψ (y, z))
      ((volume.restrict (Set.Ioo 0 r)).prod volume) := by
    rw [← nu_eq r]; exact hΨi.integral_prod_right
  have hL : ∀ x, (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x =
      ∫ q in Set.Ioo 0 r, ∫ y, Ψ (y, (q, x)) := by
    intro x
    rw [integral_Ioc_eq_integral_Ioo, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo (fun q hq => ?_)
    simp only [heat, if_neg (hmem q hq)]
    rw [← integral_mul_const]
    rfl
  have hcomp : ∀ z ∈ Set.Ioo (0 : ℝ) r ×ˢ (Set.univ : Set (Space d)),
      ∫ y, Ψ' (y, z) = F z.1 z.2 * heat (r - z.1) g z.2 := by
    intro z hz
    simp only [heat, if_neg (hmem z.1 hz.1), Ψ']
    rw [← integral_const_mul]
    congr 1; funext y; unfold K; ring
  have hmemae : ∀ᵐ z ∂ν, z ∈ Set.Ioo (0 : ℝ) r ×ˢ (Set.univ : Set (Space d)) :=
    ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hI2 : Integrable (fun z : ℝ × Space d => F z.1 z.2 * heat (r - z.1) g z.2)
      ((volume.restrict (Set.Ioo 0 r)).prod volume) := by
    rw [← nu_eq r]
    refine hΨ'i.integral_prod_right.congr ?_
    filter_upwards [hmemae] with z hz
    exact hcomp z hz
  refine ⟨hI1.integral_prod_right.congr (Filter.Eventually.of_forall fun x => (hL x).symm), ?_⟩
  calc ∫ x, (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x
      = ∫ x, ∫ q in Set.Ioo 0 r, ∫ y, Ψ (y, (q, x)) := by simp_rw [hL]
    _ = ∫ z, (∫ y, Ψ (y, z)) ∂((volume.restrict (Set.Ioo 0 r)).prod volume) :=
        (integral_prod_symm _ hI1).symm
    _ = ∫ z, (∫ y, Ψ (y, z)) ∂ν := by rw [hν, nu_eq]
    _ = ∫ p, Ψ p ∂μ := (integral_prod_symm Ψ hΨi).symm
    _ = ∫ p, Ψ' p ∂μ := by
        rw [hΨeq]
        have := integral_map (μ := μ) Θ2.measurable.aemeasurable (f := Ψ')
          (by rw [Θ2.map_eq]; exact hΨ'm)
        rw [Θ2.map_eq] at this
        exact this.symm
    _ = ∫ z, (∫ y, Ψ' (y, z)) ∂ν := integral_prod_symm Ψ' hΨ'i
    _ = ∫ z, F z.1 z.2 * heat (r - z.1) g z.2 ∂ν := by
        apply integral_congr_ae
        filter_upwards [hmemae] with z hz
        exact hcomp z hz
    _ = ∫ q in Set.Ioo 0 r, ∫ x, F q x * heat (r - q) g x := by
        rw [hν, nu_eq]; exact integral_prod _ hI2
    _ = ∫ q in Set.Ioc 0 r, pairing (F q) (heat (r - q) g) := by
        rw [integral_Ioc_eq_integral_Ioo]; rfl

end H478744

open H478744 OMA.S_mo_478744 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_478744.main := by
  intro d r hr h H u X c φ F hH hX hF hu
  have hsplit : ∀ q, (fun y => splitCubic (u q y) (X q y) (c q)) = F q := by
    intro q; funext y
    simp only [F, φ, splitCubic, wickSquare, wickCube]
    ring
  have h1 : ∀ x, φ r x = H x - (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) + X r x := by
    intro x
    simp only [φ]
    rw [hu x]
    simp only [hsplit]
  refine ⟨h1, fun g hg => ?_⟩
  obtain ⟨C, hC⟩ := test_bdd hg
  have gm : AEStronglyMeasurable g volume := (test_cont hg).aestronglyMeasurable
  have iH : Integrable (fun x => H x * g x) := hH.1.mul_bdd gm (Filter.Eventually.of_forall hC)
  have iX : Integrable (fun x => X r x * g x) := hX.mul_bdd gm (Filter.Eventually.of_forall hC)
  obtain ⟨iI, hI⟩ := key r F hF g hg
  have e1 : pairing (φ r) g = ∫ x, (H x * g x - (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x
      + X r x * g x) := by
    unfold pairing
    congr 1
    funext x
    rw [h1 x]
    ring
  have i3 : Integrable (fun x => H x * g x - (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x) :=
    iH.sub iI
  rw [e1, integral_add i3 iX, integral_sub iH iI, hI, ← hH.2 g hg]
  rfl

