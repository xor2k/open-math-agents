import OMAStatements.S_mo_425441

open MeasureTheory Set OMA.S_mo_425441
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Jump

def E : ℝ ≃ₗᵢ[ℝ] Space 1 where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm.toLinearEquiv
  norm_map' x := by
    have h : (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm x =
        PiLp.single 2 (0 : Fin 1) x := by
      ext i
      fin_cases i
      simp [PiLp.equivOfUnique]
    change ‖(PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm x‖ = _
    rw [h, PiLp.norm_single]

lemma coord (x : ℝ) : E x 0 = x := rfl

lemma changeVar (F : Space 1 → ℝ) :
    (∫ x, F x) = ∫ t : ℝ, F (E t) :=
  (E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding F).symm

def f := (E '' Icc (-1) 1).indicator (fun _ => (1 : ℝ))
def g := (E '' Ioc 0 1).indicator (fun _ => E 1)

lemma gv (x : ℝ) : g (E x) = if x ∈ Ioc (0 : ℝ) 1 then E 1 else 0 := by
  simp [g, Set.indicator, E.injective.mem_set_image]

lemma gi : Integrable g := by
  unfold g
  refine IntegrableOn.integrable_indicator ?_ (E.toHomeomorph.measurableEmbedding.measurableSet_image' measurableSet_Ioc)
  refine integrableOn_const ?_
  exact lt_top_iff_ne_top.mp ((measure_mono (image_mono Ioc_subset_Icc_self)).trans_lt
    (isCompact_Icc.image E.continuous).measure_lt_top)

lemma tv : totalVariation g ≤ 2 := by
  apply iSup_le
  intro φ
  let F := fun t : ℝ => φ.val 0 0 (E t)
  have hc := (φ.property.1 0 0).1
  have hd : ContDiff ℝ 1 F := (hc.comp E.contDiff).of_le (by simp)
  have hder (t : ℝ) : HasDerivAt F (fderiv ℝ (φ.val 0 0) (E t) (E 1)) t :=
    (hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (E.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt)
  have b (t : ℝ) : F t ^ 2 ≤ 1 := by
    simpa [F, Fin.sum_univ_one] using φ.property.2 (E t)
  rw [changeVar]
  have e : E 1 = PiLp.single 2 0 1 := by
    ext i
    fin_cases i
    simp [coord]
  have eq : (fun t : ℝ => ∑ i, g (E t) i * ∑ j, fderiv ℝ (φ.val i j) (E t)
      (PiLp.single 2 j 1)) = (Ioc 0 1).indicator (deriv F) := by
    funext t
    rw [Fin.sum_univ_one, Fin.sum_univ_one, gv, Set.indicator]
    split
    · rw [coord, one_mul, (hder t).deriv, e]
    · simp
  rw [eq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hder t).deriv.symm ▸ hder t)
      (hd.continuous_deriv le_rfl |>.intervalIntegrable _ _)]
  have l : F 1 - F 0 ≤ 2 := by nlinarith [b 1, b 0, sq_nonneg (F 1 - 1), sq_nonneg (F 0 + 1)]
  exact (ENNReal.ofReal_le_ofReal l).trans (by norm_num)

def A := (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
def B := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))

def K (r x y : ℝ) :=
  if r ≤ |x-y| ∧ |x-y| ≤ 1/2 then
    A x * A y * ((B x - B y) * (x-y)) / |x-y| ^ 3
  else 0

lemma scalar (r x y : ℝ) : kernel f g r (E x) (E y) = K r x y := by
  have ha (z : ℝ) : f (E z) = A z := by
    simp [f, A, Set.indicator, E.injective.mem_set_image]
  have hb (z : ℝ) : g (E z) = E (B z) := by
    rw [gv, B, Set.indicator]
    split <;> simp
  unfold kernel K
  rw [ha, ha, hb, hb, ← map_sub, ← map_sub, E.norm_map, Real.norm_eq_abs,
    E.inner_map_map, Real.inner_apply]

lemma bounds {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    0 ≤ K r x y ∧ K r x y ≤ (A x * (1 / r^3)) * A y := by
  unfold K A B Set.indicator
  simp only [mem_Icc, mem_Ioc]
  split_ifs with h hx hy h1 h2 <;> simp_all only [zero_mul, mul_zero, zero_div,
    one_mul, mul_one, sub_self, sub_zero, zero_sub, neg_mul, le_refl, true_and, and_true]
    <;> try positivity
  all_goals
    have d := abs_le.mp h.2
    have p : 0 < |x-y| := hr.trans_le h.1
    constructor
    · apply div_nonneg _ (by positivity)
      linarith
    · exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (pow_le_pow_left₀ hr.le h.1 3)

lemma km (r : ℝ) : Measurable (fun z : ℝ × ℝ => K r z.1 z.2) := by
  have ha : Measurable A := measurable_const.indicator measurableSet_Icc
  have hb : Measurable B := measurable_const.indicator measurableSet_Ioc
  unfold K
  apply Measurable.ite
  · have m : Measurable (fun z : ℝ × ℝ => |z.1-z.2|) := by fun_prop
    exact (measurableSet_le measurable_const m).inter (measurableSet_le m measurable_const)
  · fun_prop
  · exact measurable_const

lemma ai : Integrable A := by
  exact (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

lemma ki {r : ℝ} (hr : 0 < r) (x : ℝ) : Integrable (K r x) := by
  refine (ai.const_mul (A x * (1/r^3))).mono'
    ((km r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (bounds hr x y).1]
  exact (bounds hr x y).2

lemma outer {r : ℝ} (hr : 0 < r) : Integrable (fun x => ∫ y, K r x y) := by
  have hi : Integrable (fun z : ℝ × ℝ => K r z.1 z.2) (volume.prod volume) := by
    refine ((ai.mul_const (1/r^3)).mul_prod ai).mono' (km r).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (bounds hr z.1 z.2).1]
    exact (bounds hr z.1 z.2).2
  exact hi.integral_prod_left

lemma lower {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioc r (1/4 : ℝ)) :
    1/4 * x⁻¹ ≤ ∫ y, K r x y := by
  have xp := hr.trans hx.1
  calc
    _ = ∫ _y in Ioc (-x) 0, (1 : ℝ) / (2*x)^2 := by
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul]
      field_simp
      ring
    _ ≤ ∫ y in Ioc (-x) 0, K r x y := by
      refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
        (ki hr x).integrableOn measurableSet_Ioc ?_
      intro y hy
      obtain ⟨h1,h2⟩ := hx
      obtain ⟨h3,h4⟩ := hy
      have d : 0 < x-y := by linarith
      have ax : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have ay : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have bx : x ∈ Ioc (0 : ℝ) 1 := ⟨xp, ax.2⟩
      have by' : y ∉ Ioc (0 : ℝ) 1 := fun h => h.1.not_ge h4
      rw [K, abs_of_pos d, if_pos (show r ≤ x-y ∧ x-y ≤ 1/2 from ⟨by linarith, by linarith⟩)]
      simp only [A, B, indicator_of_mem ax, indicator_of_mem ay, indicator_of_mem bx,
        indicator_of_notMem by', sub_zero, one_mul]
      calc
        _ ≤ 1 / (x-y)^2 := one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ d.le (by linarith) 2)
        _ = _ := by field_simp
    _ ≤ _ := setIntegral_le_integral (ki hr x) (Filter.Eventually.of_forall fun y => (bounds hr x y).1)

lemma estimate {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    1/4 * Real.log ((1/4)/r) ≤ truncatedIntegral f g r := by
  have eq : truncatedIntegral f g r = ∫ x, ∫ y, K r x y := by
    unfold truncatedIntegral
    rw [changeVar]
    apply integral_congr_ae
    filter_upwards with x
    rw [changeVar]
    simp_rw [scalar]
  rw [eq]
  calc
    _ = ∫ x in Ioc r (1/4 : ℝ), 1/4 * x⁻¹ := by
      rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hr (by norm_num)]
    _ ≤ ∫ x in Ioc r (1/4 : ℝ), ∫ y, K r x y := by
      refine setIntegral_mono_on ?_ (outer hr).integrableOn measurableSet_Ioc
        (fun _ hx => lower hr hx)
      apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
      apply ContinuousOn.integrableOn_Icc
      exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (hr.trans_le hx.1).ne')
    _ ≤ _ := setIntegral_le_integral (outer hr) (Filter.Eventually.of_forall fun x =>
      integral_nonneg fun y => (bounds hr x y).1)

end Jump

open Jump

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425441.main) := by
  intro h
  have hk : IsCompact (E '' Icc (-1) 1) := isCompact_Icc.image E.continuous
  have hf : MemLp f ∞ volume := (memLp_top_const (1 : ℝ)).indicator hk.measurableSet
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hk Set.support_indicator_subset
  obtain ⟨C, hC, bound⟩ := h 1 Nat.one_pos f hf hc
  have hg : IsBV g := ⟨gi, tv.trans_lt (by simp)⟩
  let t := 4 * (C * (totalVariation g).toReal + 1)
  have ht : 0 < t := by unfold t; positivity
  let r := (1/4) / Real.exp t
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ 1/4 := div_le_self (by norm_num) (Real.one_le_exp_iff.mpr ht.le)
  have bad := (estimate hr hs).trans (bound r hr g hg)
  have he : (1/4)/r = Real.exp t := by unfold r; field_simp
  rw [he, Real.log_exp] at bad
  unfold t at bad
  linarith
