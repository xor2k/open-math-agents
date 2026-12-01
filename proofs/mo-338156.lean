import OMAStatements.S_mo_338156

open MeasureTheory ProbabilityTheory Set Metric
open scoped BigOperators ENNReal InnerProductSpace

local instance matrixMeasurable (ι κ : Type*) : MeasurableSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → κ → ℝ))

namespace OMA.QR
open OMA.S_mo_338156

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev G (n : ℕ) := stdGaussian (E n)
private abbrev g : Measure ℝ := gaussianReal 0 1
private abbrev V (n : ℕ) := Measure.pi (fun _ : Fin n => g)

private def rad (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ n * Real.exp (-(r ^ 2) / 2))

private lemma rad_meas (n : ℕ) : Measurable (rad n) := by
  unfold rad
  fun_prop

private lemma map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} {μ : Measure A} (hf : Measurable f) {w : B → ℝ≥0∞}
    (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs, lintegral_map (hw.indicator hs) hf]
  rfl

private lemma gaussian_density_pi (n : ℕ) :
    V n = (volume : Measure (Fin n → ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro i _
      change _ = gaussianReal 0 1 (s i)
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i), gaussianPDF_def,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal _ _).integrableOn]
      exact ae_of_all _ (gaussianPDFReal_nonneg _ _)
    · exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)
  · rw [volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun _ => (integrable_gaussianPDFReal _ _).integrableOn)
  · exact ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _

private lemma gaussian_density (n : ℕ) :
    G n = (volume : Measure (E n)).withDensity (fun x => rad n ‖x‖) := by
  change stdGaussian (E n) = _
  rw [← map_pi_eq_stdGaussian]
  change (V n).map _ = _
  rw [gaussian_density_pi]
  change ((volume : Measure (Fin n → ℝ)).withDensity _).map
    (WithLp.toLp 2 : (Fin n → ℝ) → E n) = _
  have hw : Measurable (fun x : E n => rad n ‖x‖) := (rad_meas n).comp measurable_norm
  rw [show (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) =
      (fun x : E n => rad n ‖x‖) ∘ WithLp.toLp 2 from ?_,
    map_density (by fun_prop) hw,
    (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  ext x : 1
  simp only [Function.comp_apply, rad, EuclideanSpace.real_norm_sq_eq, gaussianPDFReal,
    sub_zero, NNReal.coe_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, one_div]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

private def direction {n : ℕ} (x : E n) : E n := ‖x‖⁻¹ • x

private lemma direction_meas (n : ℕ) : Measurable (@direction n) := by
  unfold direction
  fun_prop

private lemma norm_law (n : ℕ) : (G n).map norm = chi n := by
  change (stdGaussian (E n)).map norm = _
  rw [← map_pi_eq_stdGaussian, Measure.map_map measurable_norm (by fun_prop)]
  congr 1
  funext x
  change ‖WithLp.toLp 2 x‖ = _
  rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

private lemma gaussian_ae_ne_zero (n : ℕ) : ∀ᵐ x ∂G (n+1), x ≠ 0 := by
  rw [gaussian_density]
  exact (withDensity_absolutelyContinuous _ _).ae_le ((volume : Measure (E (n+1))).ae_ne 0)

/-- The Gaussian density in polar coordinates depends only on the radius. -/
private lemma polar_law (n : ℕ) :
    (G (n+1)).map (fun x => (direction x, ‖x‖)) =
      ((G (n+1)).map direction).prod (chi (n+1)) := by
  let A := E (n+1)
  let e := homeomorphUnitSphereProd A
  let α := (volume : Measure A).toSphere
  let β := Measure.volumeIoiPow (Module.finrank ℝ A - 1)
  let ν := β.withDensity (fun r => rad (n+1) r.1)
  let f : Metric.sphere (0 : A) 1 × Ioi (0 : ℝ) → A :=
    Subtype.val ∘ e.symm
  have hf : Measurable f := measurable_subtype_coe.comp e.symm.measurable
  have hvol : (α.prod β).map f = volume := by
    have h := ((Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure A)).symm
      e.toMeasurableEquiv).map_eq
    change (α.prod β).map e.symm = (volume : Measure A).comap Subtype.val at h
    change (α.prod β).map (Subtype.val ∘ e.symm) = volume
    rw [← Measure.map_map measurable_subtype_coe e.symm.measurable, h,
      map_comap_subtype_coe (measurableSet_singleton _).compl, Measure.restrict_eq_self_of_ae_mem]
    exact (volume : Measure A).ae_ne 0
  have hnorm (p : Metric.sphere (0 : A) 1 × Ioi (0 : ℝ)) : ‖f p‖ = p.2.1 := by
    simp [f, e, homeomorphUnitSphereProd_symm_apply_coe, norm_smul, abs_of_pos (mem_Ioi.mp p.2.2),
      mem_sphere_zero_iff_norm.mp p.1.2]
  have hdir (p : Metric.sphere (0 : A) 1 × Ioi (0 : ℝ)) : direction (f p) = p.1.1 := by
    rw [direction, hnorm]
    simp [f, e, homeomorphUnitSphereProd_symm_apply_coe,
      smul_smul, inv_mul_cancel₀ (mem_Ioi.mp p.2.2).ne']
  have hμ : (α.prod ν).map f = G (n+1) := by
    have hw : Measurable (fun x : A => rad (n+1) ‖x‖) := (rad_meas _).comp measurable_norm
    change (α.prod (β.withDensity (fun r => rad (n+1) r.1))).map f = _
    have hrad : Measurable (fun r : Ioi (0 : ℝ) => rad (n+1) r.1) :=
      (rad_meas _).comp measurable_subtype_coe
    rw [prod_withDensity_right hrad,
      show (fun p : Metric.sphere (0 : A) 1 × Ioi (0 : ℝ) => rad (n+1) p.2.1) =
        (fun x : A => rad (n+1) ‖x‖) ∘ f from funext (fun p => by simp [hnorm]),
      map_density hf hw, hvol, gaussian_density]
  let : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let μ₁ := α.map (Subtype.val : Metric.sphere (0 : A) 1 → A)
  let μ₂ := ν.map (Subtype.val : Ioi (0 : ℝ) → ℝ)
  have hMw : Measurable (fun x : A => (direction x, ‖x‖)) :=
    (direction_meas _).prodMk measurable_norm
  have hpair : (G (n+1)).map (fun x => (direction x, ‖x‖)) = μ₁.prod μ₂ := by
    change _ = (α.map Subtype.val).prod (ν.map Subtype.val)
    rw [← hμ, Measure.map_map hMw hf, Measure.map_prod_map _ _
      measurable_subtype_coe measurable_subtype_coe]
    congr 1
    funext p
    exact Prod.ext (hdir p) (hnorm p)
  have hfst : (G (n+1)).map direction = μ₂ univ • μ₁ := by
    have hh := congrArg (Measure.map Prod.fst) hpair
    rw [Measure.map_map measurable_fst hMw, Measure.map_fst_prod] at hh
    exact hh
  have hsnd : chi (n+1) = μ₁ univ • μ₂ := by
    rw [← norm_law]
    have hh := congrArg (Measure.map Prod.snd) hpair
    rw [Measure.map_map measurable_snd hMw, Measure.map_snd_prod] at hh
    exact hh
  have hmass : μ₁ univ * μ₂ univ = 1 := by
    rw [← Measure.prod_prod, univ_prod_univ, ← hpair, Measure.map_apply hMw MeasurableSet.univ]
    simp
  rw [hpair, hfst, hsnd, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, mul_comm, hmass, one_smul]

private abbrev Col (n k : ℕ) := Fin k → E n
private abbrev CG (n k : ℕ) : Measure (Col n k) := Measure.pi fun _ => G n

private def prepend {n : ℕ} (a : ℝ) (x : E n) : E (n+1) :=
  WithLp.toLp 2 (Fin.cons a x.ofLp)

private def headTail {n : ℕ} (x : E (n+1)) : ℝ × E n :=
  (x.ofLp 0, WithLp.toLp 2 (fun i => x.ofLp i.succ))

private lemma measurable_prepend (n : ℕ) :
    Measurable (fun p : ℝ × E n => prepend p.1 p.2) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : ℝ × E n → ℝ))
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd)

private lemma measurable_headTail (n : ℕ) : Measurable (@headTail n) := by
  unfold headTail
  fun_prop

@[simp] private lemma prepend_headTail {n : ℕ} (x : E (n+1)) :
    prepend (headTail x).1 (headTail x).2 = x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [prepend, headTail]

private lemma headTail_law (n : ℕ) :
    (G (n+1)).map headTail = g.prod (G n) := by
  change (stdGaussian (E (n+1))).map headTail = g.prod (stdGaussian (E n))
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (measurable_headTail n) (WithLp.measurable_toLp 2 _)]
  let d := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hd : (V (n+1)).map d = g.prod (V n) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => g) 0).map_eq
  have hm := Measure.map_prod_map g (V n) measurable_id
    (WithLp.measurable_toLp 2 (Fin n → ℝ))
  rw [Measure.map_id, ← hd,
    Measure.map_map (measurable_id.prodMap (WithLp.measurable_toLp 2 _)) d.measurable] at hm
  exact hm.symm

private def firstAxis (n : ℕ) : E (n+1) := prepend 1 0

private lemma firstAxis_norm (n : ℕ) : ‖firstAxis n‖ = 1 := by
  have h : ‖firstAxis n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [firstAxis, prepend]
  nlinarith [norm_nonneg (firstAxis n)]

/-- Reflection in the line through the sum of the first axis and the given direction. -/
private def reflect {n : ℕ} (u : E (n+1)) : E (n+1) ≃ₗᵢ[ℝ] E (n+1) :=
  (ℝ ∙ (u + firstAxis n)).reflection

private lemma reflect_meas (n : ℕ) :
    Measurable (fun p : E (n+1) × E (n+1) => reflect p.1 p.2) := by
  simp only [reflect, Submodule.reflection_singleton_apply, two_nsmul]
  let w : E (n+1) × E (n+1) → E (n+1) := fun p => p.1 + firstAxis n
  have hw : Measurable w := measurable_fst.add measurable_const
  have ha : Measurable (fun p : E (n+1) × E (n+1) => ⟪w p, p.2⟫_ℝ / ‖w p‖ ^ 2) :=
    (hw.inner measurable_snd).div (hw.norm.pow_const _)
  have hv := ha.smul hw
  exact (hv.add hv).sub measurable_snd

private lemma reflect_firstAxis {n : ℕ} (u : E (n+1)) (hu : ‖u‖ = 1) :
    reflect u (firstAxis n) = u := by
  let e := firstAxis n
  change reflect u e = u
  have he : ‖e‖ = 1 := firstAxis_norm n
  rw [reflect, Submodule.reflection_singleton_apply]
  change 2 • (⟪u + e, e⟫_ℝ / ‖u + e‖ ^ 2) • (u + e) - e = u
  by_cases h : u + e = 0
  · simp [h]
    exact (eq_neg_of_add_eq_zero_left h).symm
  · have hc : 2 * ⟪u + e, e⟫_ℝ = ‖u + e‖ ^ 2 := by
      rw [inner_add_left, real_inner_self_eq_norm_sq, norm_add_sq_real, he, hu]
      ring
    rw [two_nsmul, ← add_smul, ← two_mul, ← mul_div_assoc, hc,
      div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr h)), one_smul, add_sub_cancel_right]

@[simp] private lemma reflect_reflect {n : ℕ} (u v : E (n+1)) :
    reflect u (reflect u v) = v :=
  Submodule.reflection_involutive _ v

private def rotate {n k : ℕ} (u : E (n+1)) (x : Col (n+1) k) : Col (n+1) k :=
  fun i => reflect u (x i)

private lemma rotate_meas (n k : ℕ) :
    Measurable (fun p : E (n+1) × Col (n+1) k => rotate p.1 p.2) := by
  unfold rotate
  apply measurable_pi_lambda
  intro i
  have hm : Measurable (fun p : E (n+1) × Col (n+1) k => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hp : Measurable (fun p : E (n+1) × Col (n+1) k => (p.1, p.2 i)) :=
    measurable_fst.prodMk hm
  have h := (reflect_meas n).comp hp
  exact h

private lemma rotate_law {n k : ℕ} (u : E (n+1)) :
    (CG (n+1) k).map (rotate u) = CG (n+1) k := by
  change (Measure.pi fun _ : Fin k => G (n+1)).map
    (fun x i => reflect u (x i)) = _
  rw [Measure.pi_map_pi (fun _ => (reflect u).continuous.measurable.aemeasurable)]
  simp only [G, stdGaussian_map, CG]

private def splitRows {n k : ℕ} (x : Col (n+1) k) : (Fin k → ℝ) × Col n k :=
  (fun j => (headTail (x j)).1, fun j => (headTail (x j)).2)

private lemma splitRows_meas (n k : ℕ) : Measurable (@splitRows n k) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ fun j =>
      measurable_fst.comp ((measurable_headTail n).comp (measurable_pi_apply j))
  · exact measurable_pi_lambda _ fun j =>
      measurable_snd.comp ((measurable_headTail n).comp (measurable_pi_apply j))

private lemma splitRows_law (n k : ℕ) :
    (CG (n+1) k).map splitRows = (V k).prod (CG n k) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ (E n) (Fin k)
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ (E n) (Fin k)
    (fun _ => g) (fun _ => G n)).map_eq
  change (CG (n+1) k).map (e ∘ fun x i => headTail (x i)) = _
  have hm : Measurable (fun (x : Col (n+1) k) i => headTail (x i)) :=
    measurable_pi_lambda _ fun i => (measurable_headTail n).comp (measurable_pi_apply i)
  rw [← Measure.map_map e.measurable hm]
  change ((Measure.pi fun _ : Fin k => G (n+1)).map _).map e = _
  rw [Measure.pi_map_pi (fun _ => (measurable_headTail n).aemeasurable)]
  simp_rw [headTail_law]
  exact he

private instance chi_probability (n : ℕ) : IsProbabilityMeasure (chi n) := by
  rw [← norm_law]
  exact Measure.isProbabilityMeasure_map measurable_norm.aemeasurable

private instance triangular_probability (n k : ℕ) : IsProbabilityMeasure (triangularLaw n k) := by
  unfold triangularLaw
  let : ∀ ij : Upper k, IsProbabilityMeasure
    (if ij.val.1 = ij.val.2 then chi (n - ij.val.1.val) else g) := fun ij => by
      split <;> infer_instance
  infer_instance

private abbrev Step (n k : ℕ) := (E (n+1) × ℝ) × ((Fin k → ℝ) × Col n k)

/-- Separate the first column and split the reflected remaining columns into their head and tail. -/
private def prepare {n k : ℕ} (x : Col (n+1) (k+1)) : Step n k :=
  let u := direction (x 0)
  ((u, ‖x 0‖), splitRows (rotate u (fun j => x j.succ)))

private lemma sfinite_of_probability {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] : SFinite μ := inferInstance

private lemma prepare_preserving (n k : ℕ) :
    MeasurePreserving (@prepare n k) (CG (n+1) (k+1))
      ((((G (n+1)).map direction).prod (chi (n+1))).prod ((V k).prod (CG n k))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => E (n+1)) 0
  let μ := ((G (n+1)).map direction).prod (chi (n+1))
  have hp : MeasurePreserving (fun x : E (n+1) => (direction x, ‖x‖)) (G (n+1)) μ :=
    ⟨(direction_meas _).prodMk measurable_norm, polar_law n⟩
  have he : MeasurePreserving e (CG (n+1) (k+1)) ((G (n+1)).prod (CG (n+1) k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => G (n+1)) 0
  have hr : MeasurePreserving (fun p : (E (n+1) × ℝ) × Col (n+1) k =>
      (p.1, rotate p.1.1 p.2)) (μ.prod (CG (n+1) k)) (μ.prod (CG (n+1) k)) := by
    have hm : Measurable (fun p : (E (n+1) × ℝ) × Col (n+1) k => (p.1.1, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hm' := (rotate_meas n k).comp hm
    have hg : Measurable (Function.uncurry (fun (a : E (n+1) × ℝ) b => rotate a.1 b)) := hm'
    exact (MeasurePreserving.id μ).skew_product hg (ae_of_all _ fun p => rotate_law p.1)
  have ht : MeasurePreserving (@splitRows n k) (CG (n+1) k) ((V k).prod (CG n k)) :=
    ⟨splitRows_meas n k, splitRows_law n k⟩
  let : SFinite (CG (n+1) k) := @sfinite_of_probability _ _ _
    (Measure.pi.instIsProbabilityMeasure (fun _ : Fin k => G (n+1)))
  have hfirst := (hp.prod (MeasurePreserving.id (CG (n+1) k))).comp he
  have h := ((MeasurePreserving.id μ).prod ht).comp (hr.comp hfirst)
  have hsplit (x : Col (n+1) (k+1)) : e x = (x 0, fun j => x j.succ) := by
    change (x 0, fun j => x ((0 : Fin (k+1)).succAbove j)) = _
    simp only [Fin.zero_succAbove]
  convert h using 1
  funext x
  simp only [Function.comp_apply, Prod.map_apply', id_eq, hsplit, prepare]

private lemma regroup {A B C D F : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace F] (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    (f : Measure F) [SFinite a] [SFinite b] [SFinite c] [SFinite d] [SFinite f] :
    MeasurePreserving (fun p : (A × B) × (C × (D × F)) =>
      ((p.1.1, p.2.2.1), (p.1.2, (p.2.1, p.2.2.2))))
      ((a.prod b).prod (c.prod (d.prod f))) ((a.prod d).prod (b.prod (c.prod f))) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod (d.prod f))
  have h₂ := measurePreserving_prodAssoc b c (d.prod f)
  have h₃ := measurePreserving_prodAssoc (b.prod c) d f
  have h₄ := Measure.measurePreserving_swap (μ := b.prod c) (ν := d)
  have h₅ := measurePreserving_prodAssoc d (b.prod c) f
  have h₆ := measurePreserving_prodAssoc b c f
  have h₇ := measurePreserving_prodAssoc a d (b.prod (c.prod f))
  exact (h₇.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id a).prod
      (((MeasurePreserving.id d).prod h₆).comp
        (h₅.comp ((h₄.prod (MeasurePreserving.id f)).comp
          ((h₃.symm MeasurableEquiv.prodAssoc).comp (h₂.symm MeasurableEquiv.prodAssoc)))))).comp h₁)

private def upperFirst {k : ℕ} (j : Fin (k+1)) : Upper (k+1) :=
  ⟨(0, j), Fin.zero_le _⟩

private def upperTail {k : ℕ} (ij : Upper k) : Upper (k+1) :=
  ⟨(ij.val.1.succ, ij.val.2.succ), Fin.succ_le_succ_iff.mpr ij.property⟩

private def upperIndex (k : ℕ) : Fin (k+1) ⊕ Upper k ≃ Upper (k+1) :=
  Equiv.ofBijective (Sum.elim upperFirst upperTail) (by
    constructor
    · intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          simpa [upperFirst, upperTail, Subtype.ext_iff] using h
        | inr j =>
          exact (Fin.succ_ne_zero _ (congrArg (fun z : Upper (k+1) => z.val.1) h).symm).elim
      | inr i =>
        cases b with
        | inl j =>
          exact (Fin.succ_ne_zero _ (congrArg (fun z : Upper (k+1) => z.val.1) h)).elim
        | inr j =>
          have h₁ := Fin.succ_inj.mp (congrArg (fun z : Upper (k+1) => z.val.1) h)
          have h₂ := Fin.succ_inj.mp (congrArg (fun z : Upper (k+1) => z.val.2) h)
          exact congrArg Sum.inr (Subtype.ext (Prod.ext h₁ h₂))
    · rintro ⟨⟨i,j⟩, hij⟩
      change i ≤ j at hij
      revert hij
      refine Fin.cases (fun _ => ⟨Sum.inl j, rfl⟩) (fun i => ?_) i
      refine Fin.cases (fun h => ?_) (fun j h => ?_) j
      · have hi : 0 < i.succ := Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero i)
        exact (not_le_of_gt hi h).elim
      · exact ⟨Sum.inr ⟨(i,j), Fin.succ_le_succ_iff.mp h⟩, rfl⟩)

@[simp] private lemma upperIndex_inl {k : ℕ} (j : Fin (k+1)) :
    upperIndex k (.inl j) = upperFirst j := rfl

@[simp] private lemma upperIndex_inr {k : ℕ} (ij : Upper k) :
    upperIndex k (.inr ij) = upperTail ij := rfl

private def packUpper {k : ℕ} (p : ℝ × ((Fin k → ℝ) × (Upper k → ℝ))) :
    Upper (k+1) → ℝ :=
  fun ij => Sum.elim (Fin.cons p.1 p.2.1) p.2.2 ((upperIndex k).symm ij)

private lemma packUpper_meas (k : ℕ) : Measurable (@packUpper k) := by
  apply measurable_pi_lambda
  intro i
  unfold packUpper
  cases (upperIndex k).symm i with
  | inl j =>
    refine Fin.cases ?_ (fun j => ?_) j
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  | inr j => exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)

private lemma packUpper_preserving (n k : ℕ) :
    MeasurePreserving (@packUpper k) ((chi (n+1)).prod ((V k).prod (triangularLaw n k)))
      (triangularLaw (n+1) (k+1)) := by
  refine ⟨packUpper_meas k, ?_⟩
  unfold triangularLaw
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (packUpper_meas k) (MeasurableSet.univ_pi hs)]
  have hpre : packUpper ⁻¹' (univ.pi s) =
      s (upperFirst 0) ×ˢ
        ((univ.pi fun j : Fin k => s (upperFirst j.succ)) ×ˢ
          (univ.pi fun ij : Upper k => s (upperTail ij))) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    rw [(upperIndex k).surjective.forall, Sum.forall]
    simp only [packUpper, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [upperIndex_inl, upperIndex_inr, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, and_assoc]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← (upperIndex k).prod_comp, Fintype.prod_sum_type, Fin.prod_univ_succ]
  have hne (j : Fin k) : (0 : Fin (k+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp [upperFirst, upperTail, Nat.succ_sub_succ_eq_sub, mul_assoc, hne]

private def liftR {k : ℕ} (r : ℝ) (a : Fin k → ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons r a) (fun i => Fin.cons 0 (R i)))

private lemma liftR_meas (k : ℕ) :
    Measurable (fun p : ℝ × ((Fin k → ℝ) × Matrix (Fin k) (Fin k) ℝ) =>
      liftR p.1 p.2.1 p.2.2) := by
  change Measurable (fun (p : ℝ × ((Fin k → ℝ) × (Fin k → Fin k → ℝ))) i j =>
    Fin.cons (α := fun _ => Fin (k+1) → ℝ)
      (Fin.cons p.1 p.2.1) (fun i => Fin.cons 0 (p.2.2 i)) i j)
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact measurable_fst
  · rename_i j
    change Measurable (fun (p : ℝ × ((Fin k → ℝ) × (Fin k → Fin k → ℝ))) => p.2.1 j)
    fun_prop
  · exact measurable_const
  · rename_i i j
    change Measurable (fun (p : ℝ × ((Fin k → ℝ) × (Fin k → Fin k → ℝ))) => p.2.2 i j)
    fun_prop

private lemma upper_meas (k : ℕ) : Measurable (@upperEntries k) := by
  change Measurable (fun (R : Fin k → Fin k → ℝ) (ij : Upper k) => R ij.val.1 ij.val.2)
  fun_prop

private lemma upper_liftR {k : ℕ} (r : ℝ) (a : Fin k → ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) :
    upperEntries (liftR r a R) = packUpper (r, (a, upperEntries R)) := by
  funext ij
  obtain ⟨s, rfl⟩ := (upperIndex k).surjective ij
  simp only [packUpper, Equiv.symm_apply_apply]
  cases s <;> rfl

private def Factors {n k : ℕ} (x q : Col n k) (R : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ i j, ⟪q i, q j⟫_ℝ = if i = j then 1 else 0) ∧
  (∀ j, ∑ i, R i j • q i = x j) ∧
  (∀ i j, j < i → R i j = 0) ∧ (∀ i, 0 < R i i)

private lemma inner_coords {n : ℕ} (x y : E n) :
    ⟪x, y⟫_ℝ = ∑ i, x.ofLp i * y.ofLp i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma inner_prepend {n : ℕ} (a b : ℝ) (x y : E n) :
    ⟪prepend a x, prepend b y⟫_ℝ = a * b + ⟪x, y⟫_ℝ := by
  simp [inner_coords, prepend, Fin.sum_univ_succ]

private lemma coords_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E n) (i : Fin n) :
    (∑ j ∈ s, f j).ofLp i = ∑ j ∈ s, (f j).ofLp i := by
  change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) (∑ j ∈ s, f j)) i = _
  rw [map_sum, Finset.sum_apply]
  rfl

private lemma sum_prepend_zero {n k : ℕ} (r : Fin k → ℝ) (q : Col n k) :
    (∑ i, r i • prepend 0 (q i)) = prepend 0 (∑ i, r i • q i) := by
  ext i
  induction i using Fin.cases <;> simp [coords_sum, prepend]

private lemma firstAxis_add_prepend {n : ℕ} (a : ℝ) (x : E n) :
    a • firstAxis n + prepend 0 x = prepend a x := by
  ext i
  induction i using Fin.cases <;> simp [firstAxis, prepend]

private def blockQ {n k : ℕ} (q : Col n k) : Col (n+1) (k+1) :=
  Fin.cons (firstAxis n) (fun j => prepend 0 (q j))

private def liftQ {n k : ℕ} (u : E (n+1)) (q : Col n k) : Col (n+1) (k+1) :=
  rotate u (blockQ q)

private lemma liftQ_meas (n k : ℕ) :
    Measurable (fun p : E (n+1) × Col n k => liftQ p.1 p.2) := by
  have hb : Measurable (fun p : E (n+1) × Col n k => blockQ p.2) := by
    apply measurable_pi_lambda
    intro j
    induction j using Fin.cases with
    | zero => exact measurable_const
    | succ j =>
      have hm : Measurable (fun p : E (n+1) × Col n k => ((0 : ℝ), p.2 j)) :=
        measurable_const.prodMk ((measurable_pi_apply j).comp measurable_snd)
      have h := (measurable_prepend n).comp hm
      exact h
  have hp : Measurable (fun p : E (n+1) × Col n k => (p.1, blockQ p.2)) :=
    measurable_fst.prodMk hb
  have h := (rotate_meas n (k+1)).comp hp
  exact h

private lemma direction_unit {n : ℕ} {x : E n} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  have hp := norm_pos_iff.mpr hx
  simp [direction, norm_smul, hp.ne']

private lemma norm_smul_direction {n : ℕ} {x : E n} (hx : x ≠ 0) :
    ‖x‖ • direction x = x := by
  rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma liftFactors {n k : ℕ} (x : Col (n+1) (k+1)) (q : Col n k)
    (R : Matrix (Fin k) (Fin k) ℝ) (hx : x 0 ≠ 0)
    (h : Factors (prepare x).2.2 q R) :
    Factors x (liftQ (prepare x).1.1 q) (liftR (prepare x).1.2 (prepare x).2.1 R) := by
  let u := direction (x 0)
  let r := ‖x 0‖
  let z : Col (n+1) k := rotate u (fun j => x j.succ)
  let a := (splitRows z).1
  let y := (splitRows z).2
  change Factors y q R at h
  change Factors x (liftQ u q) (liftR r a R)
  obtain ⟨ho, hm, ht, hd⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [liftQ, rotate, LinearIsometryEquiv.inner_map_map]
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [blockQ, Fin.cons_zero, Fin.cons_succ]
    · simp [firstAxis_norm]
    · rename_i j
      simp [firstAxis, inner_prepend, (Fin.succ_ne_zero j).symm]
    · simp [firstAxis, inner_prepend]
    · simp [inner_prepend, ho]
  · intro j
    induction j using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      simp only [liftR, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_smul,
        Finset.sum_const_zero, add_zero, liftQ, rotate, blockQ]
      rw [reflect_firstAxis u (direction_unit hx)]
      exact norm_smul_direction hx
    | succ j =>
      apply (reflect u).injective
      rw [map_sum, Fin.sum_univ_succ]
      simp only [liftQ, rotate, LinearIsometryEquiv.map_smul, reflect_reflect, blockQ,
        liftR, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, sum_prepend_zero, hm,
        firstAxis_add_prepend]
      exact prepend_headTail (z j)
  · intro i j hij
    induction i using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact ht i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    induction i using Fin.cases with
    | zero => exact norm_pos_iff.mpr hx
    | succ i => exact hd i

private theorem columnQR (n k : ℕ) (hkn : k ≤ n) :
    ∃ (Q : Col n k → Col n k) (R : Col n k → Matrix (Fin k) (Fin k) ℝ),
      Measurable Q ∧ Measurable R ∧
      (∀ᵐ x ∂CG n k, Factors x (Q x) (R x)) ∧
      (CG n k).map (fun x => (Q x, upperEntries (R x))) =
        ((CG n k).map Q).prod (triangularLaw n k) := by
  induction k generalizing n with
  | zero =>
    let R : Matrix (Fin 0) (Fin 0) ℝ := 0
    refine ⟨id, fun _ => R, measurable_id, measurable_const, ae_of_all _ ?_, ?_⟩
    · intro x
      exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · have hEmpty : IsEmpty (Upper 0) := ⟨fun ij => Fin.elim0 ij.val.1⟩
      have hR : triangularLaw n 0 = Measure.dirac (upperEntries R) :=
        Measure.pi_of_empty _ _
      rw [hR, Measure.map_id, Measure.prod_dirac]
      rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨Q, R, hQ, hR, hQR, hLaw⟩ := ih n (Nat.le_of_succ_le_succ hkn)
      let p := @prepare n k
      let μ := (G (n+1)).map direction
      let ν := (CG n k).map Q
      let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map
        (direction_meas _).aemeasurable
      let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hQ.aemeasurable
      have he := prepare_preserving n k
      have hp : Measurable p := he.measurable
      let Q' : Col (n+1) (k+1) → Col (n+1) (k+1) :=
        fun x => liftQ (p x).1.1 (Q (p x).2.2)
      let R' : Col (n+1) (k+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
        fun x => liftR (p x).1.2 (p x).2.1 (R (p x).2.2)
      have hy : Measurable (fun x => (p x).2.2) := by fun_prop
      have hqArg : Measurable (fun x => ((p x).1.1, Q ((p x).2.2))) := by fun_prop
      have hrArg : Measurable (fun x => ((p x).1.2, ((p x).2.1, R ((p x).2.2)))) := by fun_prop
      have hQ' : Measurable Q' := by
        have h := (liftQ_meas n k).comp hqArg
        exact h
      have hR' : Measurable R' := by
        have h := (liftR_meas k).comp hrArg
        exact h
      refine ⟨Q', R', hQ', hR', ?_, ?_⟩
      · have hb := measurePreserving_eval (μ := fun _ : Fin (k+1) => G (n+1)) 0
        have h₀ : ∀ᵐ x ∂CG (n+1) (k+1), x 0 ≠ 0 :=
          hb.quasiMeasurePreserving.ae (gaussian_ae_ne_zero n)
        have ht := MeasureTheory.QuasiMeasurePreserving.snd
          (MeasureTheory.QuasiMeasurePreserving.snd he.quasiMeasurePreserving)
        have h₁ : ∀ᵐ x ∂CG (n+1) (k+1), Factors (p x).2.2 (Q (p x).2.2) (R (p x).2.2) :=
          ht.ae hQR
        filter_upwards [h₀, h₁] with x hx h
        exact liftFactors x _ _ hx h
      · have hrec : MeasurePreserving (fun x => (Q x, upperEntries (R x))) (CG n k)
            (ν.prod (triangularLaw n k)) :=
          ⟨hQ.prodMk ((upper_meas k).comp hR), hLaw⟩
        have hmid := ((MeasurePreserving.id (μ.prod (chi (n+1)))).prod
          ((MeasurePreserving.id (V k)).prod hrec)).comp he
        have hs := (regroup μ (chi (n+1)) (V k) ν (triangularLaw n k)).comp hmid
        have hf : MeasurePreserving (fun z : E (n+1) × Col n k => liftQ z.1 z.2)
            (μ.prod ν) ((μ.prod ν).map (fun z => liftQ z.1 z.2)) :=
          ⟨liftQ_meas n k, rfl⟩
        have hfinal := (hf.prod (packUpper_preserving n k)).comp hs
        have heq : (CG (n+1) (k+1)).map (fun x => (Q' x, upperEntries (R' x))) =
            ((μ.prod ν).map (fun z => liftQ z.1 z.2)).prod (triangularLaw (n+1) (k+1)) := by
          simpa only [Function.comp_def, Prod.map_apply', id_eq, upper_liftR, Q', R', p] using
            hfinal.map_eq
        have hu : Measurable (fun x => upperEntries (R' x)) := (upper_meas _).comp hR'
        have hfst := congrArg Measure.fst heq
        rw [Measure.fst_map_prodMk hu, Measure.fst_prod] at hfst
        exact heq.trans (congrArg (fun m => m.prod (triangularLaw (n+1) (k+1))) hfst.symm)

private lemma flat_preserving (I J : Type*) [Fintype I] [Fintype J] :
    MeasurePreserving (MeasurableEquiv.curry I J ℝ).symm
      (Measure.pi fun _ : I => Measure.pi fun _ : J => g) (Measure.pi fun _ : I × J => g) := by
  refine ⟨(MeasurableEquiv.curry I J ℝ).symm.measurable, ?_⟩
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have he : (MeasurableEquiv.curry I J ℝ).symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi fun j => s (i, j)) := by
    ext x
    simp [MeasurableEquiv.coe_curry_symm, Function.uncurry, Prod.forall]
  rw [he, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  simpa only [Finset.univ_product_univ] using
    (Finset.prod_product Finset.univ Finset.univ (fun ij => g (s ij))).symm

private def toColumns {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Col n k :=
  fun j => WithLp.toLp 2 (fun i => X i j)

private def toMatrix {n k : ℕ} (q : Col n k) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of (fun i j => (q j).ofLp i)

private lemma toMatrix_meas (n k : ℕ) : Measurable (@toMatrix n k) := by
  change Measurable (fun (q : Col n k) (i : Fin n) (j : Fin k) => (q j).ofLp i)
  fun_prop

private abbrev rowGaussian (n k : ℕ) : Measure (Matrix (Fin n) (Fin k) ℝ) :=
  Measure.pi fun _ : Fin n => V k

private lemma toColumns_preserving (n k : ℕ) :
    MeasurePreserving (@toColumns n k) (rowGaussian n k) (CG n k) := by
  have h₁ := flat_preserving (Fin n) (Fin k)
  have h₂ := measurePreserving_piCongrLeft (fun _ : Fin k × Fin n => g)
    (Equiv.prodComm (Fin n) (Fin k))
  have h₃ := (flat_preserving (Fin k) (Fin n)).symm (MeasurableEquiv.curry _ _ _).symm
  have h₄ : MeasurePreserving (fun (x : Fin k → Fin n → ℝ) j => WithLp.toLp 2 (x j))
      (Measure.pi fun _ : Fin k => V n) (CG n k) := by
    have hm : Measurable (fun (x : Fin k → Fin n → ℝ) j => WithLp.toLp 2 (x j)) := by fun_prop
    refine ⟨hm, ?_⟩
    rw [Measure.pi_map_pi (fun j => (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable)]
    exact congrArg (fun m => Measure.pi fun _ : Fin k => m) map_pi_eq_stdGaussian
  exact h₄.comp (h₃.comp (h₂.comp h₁))

private lemma isQR_of_factors {n k : ℕ} {x q : Col n k}
    {R : Matrix (Fin k) (Fin k) ℝ} (h : Factors x q R) :
    IsQR (toMatrix x) (toMatrix q) R := by
  obtain ⟨ho, hm, ht, hd⟩ := h
  refine ⟨?_, ?_, ht, hd⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [inner_coords, Matrix.transpose_apply, toMatrix, Matrix.of_apply, dotProduct] using ho i j
  · ext i j
    have hj := congrArg (fun y : E n => y.ofLp i) (hm j)
    rw [coords_sum] at hj
    simpa [Matrix.mul_apply, toMatrix, mul_comm] using hj

private theorem matrixQR (n k : ℕ) (h : k ≤ n) :
    ∃ (Q : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ)
      (R : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ),
      Measurable Q ∧ Measurable R ∧
      (∀ᵐ X ∂rowGaussian n k, IsQR X (Q X) (R X)) ∧
      (rowGaussian n k).map (fun X => (Q X, upperEntries (R X))) =
        ((rowGaussian n k).map Q).prod (triangularLaw n k) := by
  obtain ⟨Q, R, hQ, hR, hqr, hLaw⟩ := columnQR n k h
  have hc := toColumns_preserving n k
  let Q' := toMatrix ∘ Q ∘ toColumns
  let R' := R ∘ toColumns
  refine ⟨Q', R', (toMatrix_meas n k).comp (hQ.comp hc.measurable),
    hR.comp hc.measurable, ?_, ?_⟩
  · filter_upwards [hc.quasiMeasurePreserving.ae hqr] with X hX
    exact isQR_of_factors hX
  · have hm : Measurable (fun x => (Q x, upperEntries (R x))) :=
      hQ.prodMk ((upper_meas k).comp hR)
    have hmap := (toMatrix_meas n k).prodMap
      (measurable_id : Measurable (id : (Upper k → ℝ) → (Upper k → ℝ)))
    change (rowGaussian n k).map
      (Prod.map toMatrix id ∘ (fun x => (Q x, upperEntries (R x))) ∘ toColumns) = _
    rw [← Measure.map_map hmap (hm.comp hc.measurable), ← Measure.map_map hm hc.measurable,
      hc.map_eq, hLaw, ← Measure.map_prod_map _ _ (toMatrix_meas n k) measurable_id,
      Measure.map_id, Measure.map_map (toMatrix_meas n k) hQ,
      ← hc.map_eq, Measure.map_map ((toMatrix_meas n k).comp hQ) hc.measurable]
    rfl

end
end OMA.QR

theorem OMA.solution : type_of% @OMA.S_mo_338156.main := by
  intro n k h
  exact OMA.QR.matrixQR n k h
