import OMAStatements.S_mo_495119

open OMA.S_mo_495119 Real Filter Set

namespace OMA_Helpers
noncomputable section

def q (r t : ℝ) : Plane := (r * cos t, r * sin t)

lemma dx (r : ℝ) : deriv (fun s => (q r s).1) = fun t => r * -sin t := by
  funext t
  exact ((hasDerivAt_cos t).const_mul r).deriv

lemma dy (r : ℝ) : deriv (fun s => (q r s).2) = fun t => r * cos t := by
  funext t
  exact ((hasDerivAt_sin t).const_mul r).deriv

lemma sp {r : ℝ} (hr : 0 < r) (t : ℝ) : speed (q r) t = r := by
  rw [speed, dx, dy]
  simp only [mul_pow, neg_sq, ← mul_add, sin_sq_add_cos_sq, mul_one, sqrt_sq hr.le]

lemma curv {r : ℝ} (hr : 0 < r) : curvature (q r) = fun _ => 1 / r := by
  funext t
  rw [curvature, sp hr, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, dx, dy,
    ((hasDerivAt_cos t).const_mul r).deriv,
    show deriv (fun u => r * -sin u) t = r * -cos t from
      ((hasDerivAt_sin t).neg.const_mul r).deriv]
  field_simp
  nlinarith [sin_sq_add_cos_sq t]

lemma strip {r : ℝ} (hr : r ∈ Ioo (1/2 : ℝ) 1) (t : ℝ) :
    r * cos t ∈ Ico (-1 : ℝ) (-1 + 2) := by
  have := hr.1
  have := hr.2
  constructor <;> nlinarith [neg_one_le_cos t, cos_le_one t]

lemma good {r : ℝ} (hr : r ∈ Ioo (1/2 : ℝ) 1) :
    EmbeddedCurve (q r) ∧ CurvatureBound (q r) (1/2) (1/2) 3 3 ∧
    OMA.S_mo_495119.length (q r) ≤ 2 * π := by
  have hl := hr.1
  have hu := hr.2
  let inst : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  have hp : 0 < r := by linarith
  refine ⟨⟨by unfold q; fun_prop, fun t => by rw [sp hp]; exact hp, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    simp [q, cos_add_two_pi, sin_add_two_pi]
  · intro s t e
    have ex := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (2 : ℝ))
      (strip hr s) (strip hr t)).mp (congrArg Prod.fst e)
    exact Real.Angle.cos_sin_inj (mul_left_cancel₀ hp.ne' ex)
      (mul_left_cancel₀ hp.ne' (show r * sin s = r * sin t from congrArg Prod.snd e))
  · have h : 1 / r < 3 := (div_lt_iff₀ hp).mpr (by linarith)
    have l : 1/2 < 1 / r := (lt_div_iff₀ hp).mpr (by linarith)
    simp only [CurvatureBound, arcDerivCurvature, curv hp, deriv_const', zero_div,
      sub_self, abs_zero, abs_of_pos (show 0 < 1/r by positivity)]
    exact ⟨fun _ => ⟨l,h,h.le,by norm_num⟩, fun s t => by
      apply mul_nonneg (by norm_num)
      apply Real.rpow_nonneg
      exact Real.sInf_nonneg fun x ⟨k,hk⟩ => hk ▸ abs_nonneg _⟩
  · simp only [OMA.S_mo_495119.length, sp hp, intervalIntegral.integral_const,
      smul_eq_mul, startAngle, endAngle]
    nlinarith [Real.pi_pos]

def L (t : ℝ) : Plane := (sin t ^ 2 - cos t ^ 2, -(2 * sin t * cos t))

def F (φ : C(Bundle, ℝ)) (r t : ℝ) := φ (project (q r t), L t) * r

lemma cont (φ : C(Bundle, ℝ)) : Continuous (Function.uncurry (F φ)) := by
  unfold Function.uncurry F project q L
  fun_prop

lemma integral {r : ℝ} (hr : 0 < r) (φ : C(Bundle, ℝ)) :
    induced (q r) φ = ∫ t in startAngle..endAngle, F φ r t := by
  have he (t : ℝ) : line (q r) t = L t := by
    unfold line L
    rw [dx, dy, sp hr]
    apply Prod.ext <;> dsimp <;> field_simp
  simp only [induced, OMA.S_mo_495119.curveIntegral, he, sp hr, F]

lemma support : ((1,0) : Plane) ∈ liftedSupport (induced (q 1)) := by
  intro ε hε
  rw [integral one_pos]
  let f := F (tent (project (1,0)) ε) 1
  have hc : Continuous f := (cont _).comp (continuous_const.prodMk continuous_id)
  have hn : ∀ t, 0 ≤ f t := by
    intro t
    simp only [f, F, tent, ContinuousMap.coe_mk, mul_one]
    exact mul_nonneg (le_max_left ..) (le_max_left ..)
  have hz : f 0 ≠ 0 := by
    norm_num [f, F, tent, q, L, Prod.norm_def, max_eq_right hε.le, hε.ne']
  have ha : startAngle < 0 := by unfold startAngle; linarith [pi_pos]
  have hb : 0 < endAngle := by unfold endAngle; positivity
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hn) (hc.intervalIntegrable _ _)).mpr
  refine ⟨ha.trans hb, ?_⟩
  apply lt_of_lt_of_le _ (MeasureTheory.measure_mono
    (inter_subset_inter_right (Function.support f) Ioo_subset_Ioc_self))
  exact ((isOpen_ne_fun hc continuous_const).inter isOpen_Ioo).measure_pos _
    ⟨0,hz,ha,hb⟩

lemma impossible {r a b δ η : ℝ} {h : ℝ → ℝ}
    (hr : r ∈ Ioo (1/2 : ℝ) 1) (hab : a^2 + b^2 = 1)
    (ht : a * (r-1) ∈ Ioo (-δ) δ) (hz : -b * (r-1) ∈ Ioo (-η) η)
    (hg : HasGraph (project ⁻¹' Set.range (project ∘ q r)) (1,0) a b δ η h) :
    False := by
  let f := fun t => 1 + (a*t - b*h t)
  have hc : ContinuousOn f (Ioo (-δ) δ) :=
    continuousOn_const.add ((continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.mul hg.1.continuousOn))
  have hit (x : ℝ) (tx : a*x ∈ Ioo (-δ) δ) (zx : -b*x ∈ Ioo (-η) η)
      (hx : project (1+x,0) ∈ Set.range (project ∘ q r)) : f (a*x) = 1+x := by
    have e : chart (1,0) a b (a*x) (-b*x) = (1+x,0) := by
      apply Prod.ext <;> simp only [chart]
      · linear_combination x * hab
      · ring
    have eq := (hg.2.2 _ tx _ zx).mp (by rw [e]; exact hx)
    exact congrArg Prod.fst
      (show chart (1,0) a b (a*x) (h (a*x)) = (1+x,0) by rw [← eq, e])
  have left := hit (r-1) ht hz ⟨0, by simp [q]⟩
  have ht' : a * (1-r) ∈ Ioo (-δ) δ := by
    constructor <;> linarith [ht.1, ht.2]
  have hz' : -b * (1-r) ∈ Ioo (-η) η := by
    constructor <;> linarith [hz.1, hz.2]
  have right := hit (1-r) ht' hz' ⟨π, by
    rw [show 1 + (1-r) = -r + 2 by ring]
    simp only [Function.comp_apply, q, cos_pi, sin_pi, mul_neg_one, mul_zero,
      project, AddCircle.coe_add_period]⟩
  obtain ⟨t,tm,te⟩ := isPreconnected_Ioo.intermediate_value ht ht' hc
    (show (1 : ℝ) ∈ Icc (f (a*(r-1))) (f (a*(1-r))) by
      rw [left,right]; constructor <;> linarith [hr.2])
  obtain ⟨u,eu⟩ := (hg.2.2 t tm _ (hg.2.1 t tm)).mpr rfl
  have ex : (↑(r * cos u) : AddCircle (2 : ℝ)) = ↑(f t) := congrArg Prod.fst eu
  rw [te, show (1 : ℝ) = -1 + 2 by norm_num, AddCircle.coe_add_period] at ex
  let inst : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (2 : ℝ)) (strip hr u)
    (show (-1 : ℝ) ∈ Ico (-1) (-1+2) by constructor <;> norm_num)).mp ex
  nlinarith [hr.1, hr.2, neg_one_le_cos u]

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495119.main) := by
  intro H
  obtain ⟨r, _, hr, lim⟩ := exists_seq_strictMono_tendsto' (show (1/2 : ℝ) < 1 by norm_num)
  have hw : WeakLimit (fun n => q (r n)) (induced (q 1)) := by
    intro φ _
    have hc : Continuous (fun x => ∫ t in startAngle..endAngle, F φ x t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cont φ) _ _
    have hp (n : ℕ) : 0 < r n := by linarith [(hr n).1]
    simp only [integral (hp _), integral one_pos]
    exact (hc.tendsto 1).comp lim
  obtain ⟨a,b,δ,η,g,hab,hd,he,_,_,_,_,_,h,hg,_⟩ :=
    H _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (fun n => good (hr n)) hw (1,0) OMA_Helpers.support
  have near (x d : ℝ) (hd : 0 < d) :
      ∀ᶠ n in atTop, x * (r n - 1) ∈ Ioo (-d) d := by
    have ht : Tendsto (fun n => x * (r n - 1)) atTop (nhds (x * (1 - 1))) :=
      tendsto_const_nhds.mul (lim.sub tendsto_const_nhds)
    exact ht.eventually (Ioo_mem_nhds (by simpa using hd) (by simpa using hd))
  obtain ⟨n, hn, ht, hz⟩ := (hg.and ((near a δ hd).and (near (-b) η he))).exists
  exact impossible (hr n) hab ht hz hn
