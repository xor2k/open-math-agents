import OMAStatements.S_mo_248765

open CategoryTheory CategoryTheory.MonoidalCategory MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_248765

local instance : MonoidalCategory (Discrete ℝ) := Discrete.addMonoidal ℝ

noncomputable def chartEquiv (x : ℝ) : ℝ ≃ᵐ Fiber x where
  toFun := chart x
  invFun z := z.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a, b, ⟨⟨⟩, ⟨⟩⟩, h⟩
    obtain rfl : a = x - b := by linarith
    rfl
  measurable_toFun := by
    rintro _ ⟨t, ht, rfl⟩
    exact (show Measurable (fun y : ℝ => (x - y, y)) by fun_prop) ht
  measurable_invFun := measurable_snd.comp (comap_measurable inputGrades)

lemma chart_emb (x : ℝ) : MeasurableEmbedding (chart x) := (chartEquiv x).measurableEmbedding

lemma part2a (f g : ℝ → ℝ) (x : ℝ) :
    Integrable (weight f g (x := x)) (fiberMeasure x) ↔
        ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  rw [fiberMeasure, (chart_emb x).integrable_map_iff]
  unfold ConvolutionExistsAt
  simp only [ContinuousLinearMap.mul_apply']
  constructor
  · intro h
    have := h.comp_sub_left x
    simpa [Function.comp, weight, chart, inputGrades] using this
  · intro h
    have := h.comp_sub_left x
    simp only [sub_sub_cancel] at this
    exact this

lemma part2b (f g : ℝ → ℝ) (x : ℝ) :
    (∫ z, weight f g z ∂fiberMeasure x) = ∫ y, f (x - y) * g y := by
  rw [fiberMeasure, (chart_emb x).integral_map]
  rfl

lemma part3 (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) :
      ∀ᵐ x ∂(volume : Measure ℝ), Integrable (weight f g (x := x)) (fiberMeasure x) := by
  filter_upwards [hf.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hg] with x hx
  exact (part2a f g x).2 hx

lemma fiber_lint (f g : ℝ → ℝ≥0∞) (x : ℝ) :
    ∫⁻ z, positiveWeight f g z ∂fiberMeasure x = ∫⁻ y, f (x - y) * g y := by
  rw [fiberMeasure, (chart_emb x).lintegral_map]
  rfl

lemma meas_fst : Measurable (fun z : Total => z.1) := by
  have : (fun z : Total => z.1) = (fun p : ℝ × ℝ => p.1 + p.2) ∘ unpack := by
    funext ⟨x, a, b, w, h⟩
    exact h.symm
  rw [this]
  exact (measurable_fst.add measurable_snd).comp (comap_measurable unpack)

lemma meas_pack : Measurable pack := by
  rintro _ ⟨t, ht, rfl⟩
  exact ht

lemma conv_meas (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((volume.withDensity f).prod (volume.withDensity g)) =
      volume.withDensity (fun x => ∫⁻ y, f (x - y) * g y) := by
  rw [prod_withDensity₀ hf.aemeasurable hg.aemeasurable]
  ext s hs
  have hs' : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s) := measurable_add hs
  rw [Measure.map_apply measurable_add hs, withDensity_apply _ hs', withDensity_apply _ hs,
    ← lintegral_indicator hs', ← lintegral_indicator hs]
  rw [lintegral_prod_symm _ (by
    exact ((Measurable.indicator (by fun_prop) hs')).aemeasurable)]
  have h1 : ∀ b : ℝ, ∫⁻ a, ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' s).indicator
      (fun z : ℝ × ℝ => f z.1 * g z.2) (a, b) =
      ∫⁻ x, s.indicator (fun x => f (x - b) * g b) x := by
    intro b
    rw [← lintegral_add_right_eq_self (μ := volume)
      (fun x => s.indicator (fun x => f (x - b) * g b) x) b]
    congr 1
    funext a
    by_cases h : a + b ∈ s <;> simp [Set.indicator, h]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by
    apply Measurable.aemeasurable
    apply Measurable.indicator _ (measurable_snd hs)
    fun_prop)]
  congr 1
  funext x
  by_cases h : x ∈ s <;> simp [Set.indicator, h]

lemma part4 (f g : ℝ → ℝ≥0∞) (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    Measure.map (fun z : Total => z.1)
          (dayMeasure (volume.withDensity f) (volume.withDensity g)) =
        volume.withDensity (fun x => ∫⁻ z, positiveWeight f g z ∂fiberMeasure x) := by
  rw [dayMeasure, Measure.map_map meas_fst meas_pack, withDensity_congr_ae hf.ae_eq_mk,
    withDensity_congr_ae hg.ae_eq_mk]
  refine (conv_meas _ _ hf.measurable_mk hg.measurable_mk).trans ?_
  congr 1
  funext x
  rw [fiber_lint]
  apply lintegral_congr_ae
  have qf := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq hf.ae_eq_mk
  filter_upwards [qf, hg.ae_eq_mk] with y h1 h2
  simp only [Function.comp] at h1
  rw [h1, h2]

theorem part1 (F G : ℝ → Type) : Nonempty {D : DayConvolution (graded F) (graded G) //
        D.convolution = graded (dayFamily F G)} := by
  let u : externalProduct (graded F) (graded G) ⟶ tensor (Discrete ℝ) ⋙ graded (dayFamily F G) :=
    { app := fun p => TypeCat.ofHom (fun z => (⟨p.1.as, p.2.as, z, rfl⟩ : dayFamily F G (p.1.as + p.2.as)))
      naturality := by
        rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨a'⟩, ⟨b'⟩⟩ ⟨⟨⟨ha⟩⟩, ⟨⟨hb⟩⟩⟩
        dsimp at ha hb
        subst ha hb
        ext z
        rfl }
  have hu : (Functor.LeftExtension.mk (graded (dayFamily F G)) u).IsPointwiseLeftKanExtension := by
    rintro ⟨y⟩
    exact
    { desc := fun s => TypeCat.ofHom (fun w => s.ι.app
          (CostructuredArrow.mk (Y := ((⟨w.1⟩ : Discrete ℝ), (⟨w.2.1⟩ : Discrete ℝ))) ⟨⟨w.2.2.2⟩⟩) w.2.2.1)
      fac := by
        rintro s ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟨⟩⟩, ⟨⟨h⟩⟩⟩
        dsimp at h
        subst h
        ext z
        rfl
      uniq := by
        intro s m hm
        ext ⟨a, b, z, h⟩
        dsimp at h
        subst h
        have := hm (CostructuredArrow.mk (Y := ((⟨a⟩ : Discrete ℝ), (⟨b⟩ : Discrete ℝ))) ⟨⟨rfl⟩⟩)
        exact ConcreteCategory.congr_hom this z }
  exact ⟨⟨⟨graded (dayFamily F G), u, hu⟩, rfl⟩⟩

end OMA.S_mo_248765

theorem OMA.solution : type_of% @OMA.S_mo_248765.main :=
  ⟨OMA.S_mo_248765.part1, fun f g x => ⟨OMA.S_mo_248765.part2a f g x,
    fun _ => OMA.S_mo_248765.part2b f g x⟩, OMA.S_mo_248765.part3, OMA.S_mo_248765.part4⟩
