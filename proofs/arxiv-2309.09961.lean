import OMAStatements.S_arxiv_2309_09961

/-!
# Tight bounds on straightforward stepsize patterns (arXiv 2309.09961)

We use the quadratic and Huber objectives from Propositions 3.4–3.6
of Grimmer, Shu and Wang, *Accelerated Gradient Descent via Long Steps*.
-/

open OMA.S_arxiv_2309_09961

namespace OMA.Proof_arxiv_2309_09961

private noncomputable def e0 : E 1 := EuclideanSpace.single 0 1

private lemma norm_smul_e0 (r : ℝ) : ‖r • e0‖ = |r| := by
  simp [e0, norm_smul, Real.norm_eq_abs]

private lemma smul_e0_apply (r : ℝ) : (r • e0) 0 = r := by
  simp [e0]

/-- Coordinate projection `E 1 →L[ℝ] ℝ`. -/
private noncomputable def proj0 : E 1 →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

private lemma proj0_apply (x : E 1) : proj0 x = x 0 := rfl

private lemma hasGradientAt_of_hasDerivAt {φ : ℝ → ℝ} {φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (x : E 1) :
    HasGradientAt (fun y : E 1 => φ (y 0)) ((φ' (x 0)) • e0) x := by
  have h1 := ((hφ (x 0)).hasFDerivAt).comp x proj0.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  suffices InnerProductSpace.toDual ℝ (E 1) (φ' (x 0) • e0) =
      (ContinuousLinearMap.toSpanSingleton ℝ (φ' (x 0))) ∘L proj0 by
    rw [this]
    exact h1
  apply ContinuousLinearMap.ext
  intro y
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, e0,
    EuclideanSpace.inner_single_left]
  simp [proj0_apply, mul_comm]

private lemma isSmoothConvex_of_hasDerivAt {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hmono : Monotone φ')
    (hlip : LipschitzWith 1 φ') :
    IsSmoothConvex 1 (fun y : E 1 => φ (y 0)) := by
  have hdiff : Differentiable ℝ (fun y : E 1 => φ (y 0)) := fun y =>
    (hasGradientAt_of_hasDerivAt hφ y).differentiableAt
  have hgrad : ∀ y : E 1, gradient (fun z : E 1 => φ (z 0)) y = (φ' (y 0)) • e0 := fun y =>
    (hasGradientAt_of_hasDerivAt hφ y).gradient
  refine ⟨?_, hdiff, ?_⟩
  · have hconv1 : ConvexOn ℝ Set.univ φ := by
      apply Monotone.convexOn_univ_of_deriv (fun t => (hφ t).differentiableAt)
      have hderiv : deriv φ = φ' := funext fun t => (hφ t).deriv
      rwa [hderiv]
    exact hconv1.comp_linearMap proj0.toLinearMap
  · intro x y
    rw [hgrad x, hgrad y, ← sub_smul, norm_smul_e0, one_mul]
    have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) (0 : Fin 1)
    have h := hlip.dist_le_mul (x 0) (y 0)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact h.trans hxy

/-- Enlarging the radius bound places any positive initial gap in the allowed interval. -/
private lemma strictDescent {n t : ℕ} {h : Fin t → ℝ} (hS : Straightforward h)
    (hsum : 0 < ∑ i, h i) {f : E n → ℝ} (hf : IsSmoothConvex 1 f) {x₀ xs : E n}
    (hxs : gradient f xs = 0) (hgap : f xs < f x₀) :
    f (gdIter f 1 h x₀ t) < f x₀ := by
  obtain ⟨Δ, hΔ, hSW⟩ := hS
  let δ := f x₀ - f xs
  have hδ : 0 < δ := sub_pos.mpr hgap
  let D := max 1 (max ‖x₀ - xs‖ (δ / Δ))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hdist : ‖x₀ - xs‖ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hdiv : δ / Δ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hδD : δ ≤ D * Δ := (div_le_iff₀ hΔ).mp hdiv
  have hDsq : D ≤ D ^ 2 := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hD1)]
  have hδrange : δ ∈ Set.Icc (0 : ℝ) (1 * D ^ 2 * Δ) := by
    rw [one_mul]
    exact ⟨hδ.le, hδD.trans (mul_le_mul_of_nonneg_right hDsq hΔ.le)⟩
  have hbound := hSW 1 D zero_lt_one hD δ hδrange n f x₀ xs hf hdist le_rfl hxs
  have hpos : 0 < (∑ i, h i) / (1 * D ^ 2) * δ ^ 2 := by positivity
  have hdesc : f (gdIter f 1 h x₀ t) - f xs < f x₀ - f xs :=
    hbound.trans_lt (sub_lt_self _ hpos)
  linarith only [hdesc]

private lemma gdIter_coord_succ {t k : ℕ} {h : Fin t → ℝ} {φ g : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (g x) x) (x₀ : E 1) (hk : k < t) :
    (gdIter (fun y : E 1 => φ (y 0)) 1 h x₀ (k + 1)) 0 =
      (gdIter (fun y : E 1 => φ (y 0)) 1 h x₀ k) 0 -
        h ⟨k, hk⟩ * g ((gdIter (fun y : E 1 => φ (y 0)) 1 h x₀ k) 0) := by
  rw [gdIter, dif_pos hk, div_one, (hasGradientAt_of_hasDerivAt hφ _).gradient, smul_smul]
  change _ - ((h ⟨k, hk⟩ * g _) • e0) 0 = _
  rw [smul_e0_apply]
  rfl

private lemma scalarDescent {t : ℕ} {h : Fin t → ℝ} (hS : Straightforward h)
    (hsum : 0 < ∑ i, h i) {φ g : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (g x) x)
    (hmono : Monotone g) (hlip : LipschitzWith 1 g) (hg0 : g 0 = 0)
    {x : ℝ} (hx : φ 0 < φ x) :
    φ ((gdIter (fun y : E 1 => φ (y 0)) 1 h (x • e0) t) 0) < φ x := by
  have hgrad : gradient (fun y : E 1 => φ (y 0)) 0 = 0 := by
    rw [(hasGradientAt_of_hasDerivAt hφ _).gradient]
    change g 0 • e0 = 0
    rw [hg0, zero_smul]
  have hstart : (fun y : E 1 => φ (y 0)) 0 < (fun y : E 1 => φ (y 0)) (x • e0) := by
    change φ 0 < φ ((x • e0) 0)
    simpa only [smul_e0_apply] using hx
  simpa only [smul_e0_apply] using
    strictDescent hS hsum (isSmoothConvex_of_hasDerivAt hφ hmono hlip) hgrad hstart

private def scalarStep (g : ℝ → ℝ) (s x : ℝ) : ℝ := x - s * g x

private lemma gdIter_coord_one {h : Fin 1 → ℝ} {φ g : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (g x) x) (x : ℝ) :
    (gdIter (fun y : E 1 => φ (y 0)) 1 h (x • e0) 1) 0 = scalarStep g (h 0) x := by
  rw [gdIter_coord_succ hφ _ (by decide : 0 < 1)]
  change scalarStep g (h 0) ((x • e0) 0) = _
  rw [smul_e0_apply]

private lemma gdIter_coord_three {φ g : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (g x) x) (a b x : ℝ) :
    (gdIter (fun y : E 1 => φ (y 0)) 1 ![a, b, a] (x • e0) 3) 0 =
      scalarStep g a (scalarStep g b (scalarStep g a x)) := by
  rw [gdIter_coord_succ hφ _ (by decide : 2 < 3), gdIter_coord_succ hφ _ (by decide : 1 < 3),
    gdIter_coord_succ hφ _ (by decide : 0 < 3)]
  change scalarStep g a (scalarStep g b (scalarStep g a ((x • e0) 0))) = _
  rw [smul_e0_apply]

private lemma sum_symmetric (a b : ℝ) : (∑ i : Fin 3, ![a, b, a] i) = 2 * a + b := by
  simp [Fin.sum_univ_three]
  ring

private lemma scalarDescent_three {a b : ℝ} (hS : Straightforward ![a, b, a])
    (hsum : 0 < 2 * a + b) {φ g : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (g x) x)
    (hmono : Monotone g) (hlip : LipschitzWith 1 g) (hg0 : g 0 = 0)
    {x : ℝ} (hx : φ 0 < φ x) :
    φ (scalarStep g a (scalarStep g b (scalarStep g a x))) < φ x := by
  simpa only [gdIter_coord_three hφ] using
    scalarDescent hS (by rwa [sum_symmetric]) hφ hmono hlip hg0 hx

private noncomputable def quadratic (x : ℝ) : ℝ := x ^ 2 / 2

private lemma quadratic_hasDerivAt (x : ℝ) : HasDerivAt quadratic x x := by
  refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
  norm_num

private lemma one_step_bound (h : Fin 1 → ℝ) (hS : Straightforward h) : ∑ i, h i < 2 := by
  by_contra! hlarge
  have hsum : 0 < ∑ i, h i := (by norm_num : (0 : ℝ) < 2).trans_le hlarge
  rw [Fin.sum_univ_one] at hlarge
  have hd := scalarDescent hS hsum (g := id) quadratic_hasDerivAt monotone_id
    LipschitzWith.id rfl (x := 1) (by norm_num [quadratic])
  rw [gdIter_coord_one (g := id) quadratic_hasDerivAt] at hd
  have hsq : (1 - h 0) ^ 2 < (1 : ℝ) ^ 2 :=
    (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp
      (by simpa only [quadratic, scalarStep, id_eq, mul_one] using hd)
  have habs : |1 - h 0| < 1 := by simpa using sq_lt_sq.mp hsq
  linarith [(abs_lt.mp habs).1]

private lemma quadratic_test_three {a b : ℝ} (hS : Straightforward ![a, b, a])
    (hsum : 0 < 2 * a + b) : |(a - 1) ^ 2 * (b - 1)| < 1 := by
  have hd := scalarDescent_three hS hsum (g := id) quadratic_hasDerivAt monotone_id
    LipschitzWith.id rfl (x := 1) (by norm_num [quadratic])
  have hstep : scalarStep id a (scalarStep id b (scalarStep id a 1)) =
      -((a - 1) ^ 2 * (b - 1)) := by
    simp only [scalarStep, id_eq]
    ring
  rw [hstep] at hd
  have hsq : ((a - 1) ^ 2 * (b - 1)) ^ 2 < (1 : ℝ) ^ 2 :=
    (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp (by simpa [quadratic] using hd)
  simpa using sq_lt_sq.mp hsq

private noncomputable def upperHuber (x : ℝ) : ℝ :=
  if x ≤ 1 then quadratic x else x - 1 / 2

private lemma upperHuber_of_le {x : ℝ} (hx : x ≤ 1) : upperHuber x = quadratic x :=
  if_pos hx

private lemma upperHuber_of_ge {x : ℝ} (hx : 1 ≤ x) : upperHuber x = x - 1 / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num [upperHuber, quadratic]
  · exact if_neg hx.not_ge

private lemma upperHuber_hasDerivAt (x : ℝ) : HasDerivAt upperHuber (min x 1) x := by
  have hlinear (y : ℝ) : HasDerivAt (fun z : ℝ => z - 1 / 2) 1 y :=
    (hasDerivAt_id y).sub_const _
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · rw [min_eq_left hx.le]
    refine (quadratic_hasDerivAt x).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact upperHuber_of_le hy.le
  · rw [min_self, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
    have hleft : HasDerivWithinAt upperHuber 1 (Set.Iic 1) 1 :=
      (quadratic_hasDerivAt 1).hasDerivWithinAt.congr_of_mem (fun _ hy => upperHuber_of_le hy)
        (by simp)
    have hright : HasDerivWithinAt upperHuber 1 (Set.Ici 1) 1 :=
      (hlinear 1).hasDerivWithinAt.congr_of_mem (fun _ hy => upperHuber_of_ge hy) (by simp)
    exact hleft.union hright
  · rw [min_eq_right hx.le]
    refine (hlinear x).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact upperHuber_of_ge hy.le

private noncomputable def huber (x : ℝ) : ℝ := upperHuber x + upperHuber (-x) - quadratic x

private def huberGrad (x : ℝ) : ℝ := max (-1) (min x 1)

private lemma huber_hasDerivAt (x : ℝ) : HasDerivAt huber (huberGrad x) x := by
  have hneg := (upperHuber_hasDerivAt (-x)).comp x (hasDerivAt_id x).neg
  have h := ((upperHuber_hasDerivAt x).add hneg).sub (quadratic_hasDerivAt x)
  refine h.congr_deriv ?_
  change min x 1 + min (-x) 1 * (-1) - x = max (-1) (min x 1)
  rcases le_total x (-1) with hx | hx
  · rw [min_eq_left (show x ≤ 1 by linarith), min_eq_right (show 1 ≤ -x by linarith), max_eq_left hx]
    ring
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left hx1, min_eq_left (show -x ≤ 1 by linarith), max_eq_right hx]
      ring
    · rw [min_eq_right hx1, min_eq_left (show -x ≤ 1 by linarith),
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      ring

private lemma huber_of_le {x : ℝ} (hx : x ≤ -1) : huber x = -x - 1 / 2 := by
  rw [huber, upperHuber_of_le (show x ≤ 1 by linarith), upperHuber_of_ge (show 1 ≤ -x by linarith)]
  ring

private lemma huber_of_ge {x : ℝ} (hx : 1 ≤ x) : huber x = x - 1 / 2 := by
  rw [huber, upperHuber_of_ge hx, upperHuber_of_le (show -x ≤ 1 by linarith)]
  simp [quadratic]

private lemma huberGrad_of_le {x : ℝ} (hx : x ≤ -1) : huberGrad x = -1 := by
  rw [huberGrad, min_eq_left (show x ≤ 1 by linarith), max_eq_left hx]

private lemma huberGrad_of_ge {x : ℝ} (hx : 1 ≤ x) : huberGrad x = 1 := by
  rw [huberGrad, min_eq_right hx, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma huberGrad_monotone : Monotone huberGrad :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

private lemma huberGrad_lipschitz : LipschitzWith 1 huberGrad :=
  (LipschitzWith.id.min_const (1 : ℝ)).const_max (-1)

private lemma huber_test_three {a b : ℝ} (hS : Straightforward ![a, b, a])
    (hsum : 0 < 2 * a + b) (ha : 0 < a) : b < 2 * a + 2 := by
  by_contra! hlarge
  have hx₀ : -a - 1 ≤ -1 := by linarith
  have hx₂ : 1 ≤ b - 1 := by linarith
  have hx₃ : 1 ≤ b - 1 - a := by linarith
  have hfirst : scalarStep huberGrad a (-a - 1) = -1 := by
    rw [scalarStep, huberGrad_of_le hx₀]
    ring
  have hsecond : scalarStep huberGrad b (-1) = b - 1 := by
    rw [scalarStep, huberGrad_of_le le_rfl]
    ring
  have hlast : scalarStep huberGrad a (b - 1) = b - 1 - a := by
    simp [scalarStep, huberGrad_of_ge hx₂]
  have hgap : huber 0 < huber (-a - 1) := by
    have hzero : huber 0 = 0 := by norm_num [huber, upperHuber, quadratic]
    rw [hzero, huber_of_le hx₀]
    linarith
  have hd := scalarDescent_three hS hsum huber_hasDerivAt huberGrad_monotone huberGrad_lipschitz
    (by norm_num [huberGrad]) hgap
  rw [hfirst, hsecond, hlast, huber_of_ge hx₃, huber_of_le hx₀] at hd
  linarith

/-- When `(a - 1) ^ 2 ≥ b + 1`, the one-sided Huber objective has a three-step
cycle through `r - a`, `r + b`, and `r`, where `r = a - 1 - b / a`. -/
private lemma upperHuber_test_three {a b : ℝ} (hS : Straightforward ![a, b, a])
    (hsum : 0 < 2 * a + b) (ha : 0 < a) (hb : 0 ≤ b) : (a - 1) ^ 2 < b + 1 := by
  by_contra! hlarge
  let r := a - 1 - b / a
  have hr : 1 ≤ r := by
    have hdiv : b / a ≤ a - 2 := (div_le_iff₀ ha).2 (by nlinarith only [hlarge])
    dsimp [r]
    linarith
  have hx₀ : r - a < 0 := by
    dsimp [r]
    linarith [div_nonneg hb ha.le]
  have hx₀' : r - a ≤ 1 := hx₀.le.trans zero_le_one
  have hfirst : scalarStep (fun x => min x 1) a (r - a) = r + b := by
    simp only [scalarStep, min_eq_left hx₀']
    dsimp [r]
    field_simp [ha.ne']
    ring
  have hsecond : scalarStep (fun x => min x 1) b (r + b) = r := by
    have hx₁ : 1 ≤ r + b := by linarith
    simp [scalarStep, min_eq_right hx₁]
  have hlast : scalarStep (fun x => min x 1) a r = r - a := by
    simp [scalarStep, min_eq_right hr]
  have hgap : upperHuber 0 < upperHuber (r - a) := by
    rw [upperHuber_of_le zero_le_one, upperHuber_of_le hx₀']
    have hsq : 0 < (r - a) ^ 2 := sq_pos_of_ne_zero hx₀.ne
    simpa [quadratic] using div_pos hsq (by norm_num : (0 : ℝ) < 2)
  have hd := scalarDescent_three hS hsum upperHuber_hasDerivAt
    (fun _ _ h => min_le_min h le_rfl) (LipschitzWith.id.min_const (1 : ℝ)) (by norm_num) hgap
  rw [hfirst, hsecond, hlast] at hd
  exact lt_irrefl _ hd

private lemma steps_positive_of_large {a b : ℝ} (hlarge : 8 ≤ 2 * a + b)
    (hquad : |(a - 1) ^ 2 * (b - 1)| < 1) : 0 < a ∧ 0 < b := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hquad
  constructor
  · by_contra! ha
    have hb : 1 ≤ b - 1 := by linarith
    have hsquare : 1 ≤ (a - 1) ^ 2 := by nlinarith [sq_nonneg a]
    have hbad : 1 ≤ (a - 1) ^ 2 * (b - 1) :=
      hb.trans (le_mul_of_one_le_left (zero_le_one.trans hb) hsquare)
    exact (not_lt_of_ge hbad) hu
  · by_contra! hb
    have ha : 4 ≤ a := by linarith
    have hsquare : 1 ≤ (a - 1) ^ 2 := by nlinarith [sq_nonneg (a - 2)]
    have hbad : (a - 1) ^ 2 * (b - 1) ≤ -1 := calc
      _ ≤ (a - 1) ^ 2 * (-1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ -1 := by linarith
    exact (not_lt_of_ge hbad) hl

private lemma symmetric_three_step_bound (a b : ℝ) (hS : Straightforward ![a, b, a]) :
    2 * a + b < 8 := by
  by_contra! hlarge
  have hsum : 0 < 2 * a + b := by linarith
  have hquad := quadratic_test_three hS hsum
  obtain ⟨ha, hb⟩ := steps_positive_of_large hlarge hquad
  have hmiddle := huber_test_three hS hsum ha
  by_cases hb₂ : 2 ≤ b
  · have hprod := (abs_lt.mp hquad).2
    have ha₂ : a < 2 := by
      by_contra! ha₂
      have hsquare : 1 ≤ (a - 1) ^ 2 := by nlinarith [sq_nonneg (a - 2)]
      have hb₁ : 1 ≤ b - 1 := by linarith
      have hbad : 1 ≤ (a - 1) ^ 2 * (b - 1) :=
        hb₁.trans (le_mul_of_one_le_left (zero_le_one.trans hb₁) hsquare)
      exact (not_lt_of_ge hbad) hprod
    have ha₁ : 3 / 2 < a := by linarith
    have hfactor : 0 ≤ 2 - (a - 2) ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ 3 - a by linarith)]
    -- The product below equals `(a - 1) ^ 2 * (7 - 2 * a) - 1`.
    have hpoly := mul_nonneg (show 0 ≤ 2 * a - 3 by linarith) hfactor
    have hlower := mul_le_mul_of_nonneg_left (show 7 - 2 * a ≤ b - 1 by linarith) (sq_nonneg (a - 1))
    nlinarith only [hprod, hpoly, hlower]
  · have ha₃ : 3 < a := by linarith
    have hupper := upperHuber_test_three hS hsum ha hb.le
    have hnonneg := mul_nonneg (show 0 ≤ a - 3 by linarith) (show 0 ≤ a + 1 by linarith)
    nlinarith only [hupper, hnonneg, hb₂]

end OMA.Proof_arxiv_2309_09961

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961.main := by
  exact ⟨OMA.Proof_arxiv_2309_09961.one_step_bound,
    OMA.Proof_arxiv_2309_09961.symmetric_three_step_bound⟩
