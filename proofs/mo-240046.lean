import OMAStatements.S_mo_240046

namespace OMA.Proof_mo_240046

open OMA.S_mo_240046
open Set Filter MeasureTheory Metric
open scoped ContDiff Interval Topology

noncomputable section

private abbrev X := Fin 3 → ℝ

private def e (i : Fin 3) : X := Pi.single i 1

private def D (i : Fin 3) (f : X → ℝ) (x : X) : ℝ := fderiv ℝ f x (e i)

private def coord (i : Fin 3) : X →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma D_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (D i f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private lemma D_sub {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (x : X) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  change D i (f - g) x = _
  rw [D, fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private lemma D_neg {f : X → ℝ} (i : Fin 3) (x : X) :
    D i (fun y => -f y) x = -D i f x := by
  change D i (-f) x = _
  rw [D, fderiv_neg]
  rfl

private lemma D_mul {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (x : X) :
    D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x := by
  change D i (f * g) x = _
  rw [D, fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp [D, mul_comm, add_comm]

private lemma D_comm {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : X) :
    D i (D j f) x = D j (D i f) x := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x
  have h (k : Fin 3) :
      fderiv ℝ (D k f) x =
        (ContinuousLinearMap.apply ℝ ℝ (e k)).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  simp only [D, h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  refine hf.contDiffAt.isSymmSndFDerivAt ?_ (e i) (e j)
  simp only [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

private lemma pd_eq_D {v : X → X} (hv : ContDiff ℝ ∞ v) (i j : Fin 3) (x : X) :
    pd i j v x = D i (fun y => v y j) x := by
  have h := (coord j).hasFDerivAt.comp x (hv.differentiable (by simp) x).hasFDerivAt
  change pd i j v x = D i ((coord j) ∘ v) x
  rw [D, h.fderiv]
  rfl

private lemma contDiff_component {v : X → X} (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => v x i) :=
  (coord i).contDiff.comp hv

private lemma contDiff_vector {f g h : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun x => ![f x, g x, h x]) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  exacts [hf, hg, hh]

private lemma curl_smooth {v : X → X} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fieldCurl v) := by
  unfold fieldCurl
  simp_rw [pd_eq_D hv]
  exact contDiff_vector
    ((D_smooth (contDiff_component hv 2) 1).sub (D_smooth (contDiff_component hv 1) 2))
    ((D_smooth (contDiff_component hv 0) 2).sub (D_smooth (contDiff_component hv 2) 0))
    ((D_smooth (contDiff_component hv 1) 0).sub (D_smooth (contDiff_component hv 0) 1))

private lemma curl_compact {v : X → X} (hv : HasCompactSupport v) :
    HasCompactSupport (fieldCurl v) := by
  apply hv.mono'
  intro x hx
  by_contra hn
  have hd : fderiv ℝ v x = 0 := fderiv_of_notMem_tsupport ℝ hn
  apply hx
  ext i
  fin_cases i <;> simp [fieldCurl, pd, hd]

private lemma div_curl {v : X → X} (hv : ContDiff ℝ ∞ v) (x : X) :
    pd 0 0 (fieldCurl v) x + pd 1 1 (fieldCurl v) x + pd 2 2 (fieldCurl v) x = 0 := by
  simp only [pd_eq_D (curl_smooth hv), fieldCurl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, pd_eq_D hv]
  rw [D_sub (D_smooth (contDiff_component hv 2) 1) (D_smooth (contDiff_component hv 1) 2),
    D_sub (D_smooth (contDiff_component hv 0) 2) (D_smooth (contDiff_component hv 2) 0),
    D_sub (D_smooth (contDiff_component hv 1) 0) (D_smooth (contDiff_component hv 0) 1),
    D_comm (contDiff_component hv 2) 0 1, D_comm (contDiff_component hv 1) 0 2,
    D_comm (contDiff_component hv 0) 1 2]
  ring

section Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E × ℝ → ℝ}

private def parameterDerivative (F : E × ℝ → ℝ) (p : E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)

private lemma parameterDerivative_smooth (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterDerivative F) :=
  (contDiff_infty_iff_fderiv.mp hF).2.clm_comp contDiff_const

variable [ProperSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma integral_parameter_hasFDerivAt (hF : ContDiff ℝ ∞ F) (a b : ℝ) (x : E) :
    HasFDerivAt (fun y => ∫ t in a..b, F (y, t))
      (∫ t in a..b, parameterDerivative F (x, t)) x := by
  have hc := (parameterDerivative_smooth hF).continuous
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hc.continuousOn
  have hFx (y : E) : Continuous (fun t => F (y, t)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous (fun t => parameterDerivative F (x, t)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume)
    (F := fun y t => F (y, t)) (F' := fun y t => parameterDerivative F (y, t))
    (a := a) (b := b) (s := ball x 1) (bound := fun _ => C) (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun y => (hFx y).aestronglyMeasurable) ((hFx x).intervalIntegrable a b)
    hc'.aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_uIoc (a := a) (b := b))]
      with t ht y hy
    exact hC (y, t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t y _ =>
      ((hF.differentiable (by simp) (y, t)).hasFDerivAt.comp y
        (hasFDerivAt_id y |>.prodMk (hasFDerivAt_const t y)))

omit [FiniteDimensional ℝ E] in
private lemma integral_parameter_fderiv_apply (hF : ContDiff ℝ ∞ F) (a b : ℝ) (x v : E) :
    fderiv ℝ (fun y => ∫ t in a..b, F (y, t)) x v =
      ∫ t in a..b, fderiv ℝ F (x, t) (v, 0) := by
  rw [(integral_parameter_hasFDerivAt hF a b x).fderiv]
  have hc : Continuous (fun t => parameterDerivative F (x, t)) :=
    (parameterDerivative_smooth hF).continuous.comp (continuous_const.prodMk continuous_id)
  exact ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable a b) v

private lemma integral_parameter_smooth (hF : ContDiff ℝ ∞ F) (a b : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b, F (y, t)) := by
  have hd {G : E × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
      Differentiable ℝ (fun y => ∫ t in a..b, G (y, t)) :=
    fun x => (integral_parameter_hasFDerivAt hG a b x).differentiableAt
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (hd hF).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨hd hF, by simp, fun v => ?_⟩
    simp_rw [integral_parameter_fderiv_apply hF]
    exact ih ((contDiff_infty_iff_fderiv.mp hF).2.clm_apply contDiff_const)

end Integration

open Function (update)

private def replacement (i : Fin 3) : (X × ℝ) →L[ℝ] X :=
  ContinuousLinearMap.pi fun k =>
    if k = i then ContinuousLinearMap.snd ℝ X ℝ
    else (coord k).comp (ContinuousLinearMap.fst ℝ X ℝ)

private lemma replacement_apply (i : Fin 3) (x : X) (t : ℝ) :
    replacement i (x, t) = update x i t := by
  ext k
  by_cases hk : k = i <;> simp [replacement, coord, hk]

private lemma replacement_basis {i j : Fin 3} (h : j ≠ i) :
    replacement i (e j, 0) = e j := by
  rw [replacement_apply]
  apply Function.update_eq_self_iff.mpr
  simp [e, Pi.single_eq_of_ne h.symm]

private lemma line_hasDerivAt (x : X) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => update x i s) (e i) t := by
  have heq : (fun s : ℝ => x + (s - x i) • e i) = fun s => update x i s := by
    funext s k
    by_cases hk : k = i
    · subst k
      simp [e]
    · simp [e, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [← heq]
  simpa only [one_smul, id_eq] using (((hasDerivAt_id t).sub_const (x i)).smul_const (e i)).const_add x

private lemma line_comp_hasDerivAt {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : X) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => f (update x i s)) (D i f (update x i t)) t :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt x i t)

private lemma line_continuous (x : X) (i : Fin 3) :
    Continuous (fun t => update x i t) :=
  (show Differentiable ℝ (fun t => update x i t) from
    fun t => (line_hasDerivAt x i t).differentiableAt).continuous

private lemma D_eq_line_deriv {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : X) :
    D i f x = deriv (fun s => f (update x i s)) (x i) := by
  simpa using (line_comp_hasDerivAt hf x i (x i)).deriv.symm

private lemma D_of_independent {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    {i : Fin 3} (hi : ∀ x t, f (update x i t) = f x) (x : X) :
    D i f x = 0 := by
  rw [D_eq_line_deriv hf, show (fun t => f (update x i t)) = fun _ => f x from funext (hi x)]
  simp

private def T (i : Fin 3) (a b : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ t in a..b, f (update x i t)

private def J (i : Fin 3) (a : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  T i a (x i) f x

private lemma T_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (a b : ℝ) :
    ContDiff ℝ ∞ (T i a b f) := by
  unfold T
  simpa only [Function.comp_apply, replacement_apply] using
    integral_parameter_smooth (hf.comp (replacement i).contDiff) a b

private lemma J_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (a : ℝ) :
    ContDiff ℝ ∞ (J i a f) := by
  have hL : ContDiff ℝ ∞ (fun p : X × ℝ => (p.1, (p.1 i - a) * p.2 + a)) :=
    contDiff_fst.prodMk (((((coord i).contDiff.comp contDiff_fst).sub contDiff_const).mul
      contDiff_snd).add contDiff_const)
  have hc := integral_parameter_smooth (hf.comp ((replacement i).contDiff.comp hL)) 0 1
  have hm := ((coord i).contDiff.sub (contDiff_const (c := a))).smul hc
  convert hm using 1
  funext x
  simpa only [J, T, Function.comp_apply, replacement_apply, zero_mul, mul_zero, zero_add,
    mul_one, sub_add_cancel, Pi.smul_apply', coord, ContinuousLinearMap.proj_apply] using
    (intervalIntegral.smul_integral_comp_mul_add
      (a := 0) (b := 1) (fun t => f (update x i t)) (x i - a) a).symm

private lemma D_T_other {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    {i j : Fin 3} (h : j ≠ i) (a b : ℝ) (x : X) :
    D j (T i a b f) x = T i a b (D j f) x := by
  have hF := hf.comp (replacement i).contDiff
  have hT : T i a b f = fun y => ∫ t in a..b, (f ∘ replacement i) (y, t) := by
    unfold T
    simp only [Function.comp_apply, replacement_apply]
  rw [D, hT, integral_parameter_fderiv_apply hF]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [fderiv_comp _ (hf.differentiable (by simp) _)
    (replacement i).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, replacement_basis h, replacement_apply]
  rfl

private lemma T_independent {f : X → ℝ} (i : Fin 3) (a b : ℝ) (x : X) (t : ℝ) :
    T i a b f (update x i t) = T i a b f x := by
  simp only [T, Function.update_idem]

private lemma D_T_self {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (a b : ℝ) (x : X) :
    D i (T i a b f) x = 0 :=
  D_of_independent (T_smooth hf i a b) (T_independent i a b) x

private lemma D_J_self {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (a : ℝ) (x : X) :
    D i (J i a f) x = f x := by
  rw [D_eq_line_deriv (J_smooth hf i a)]
  simp only [J, Function.update_self, T_independent]
  have hc := hf.continuous.comp (line_continuous x i)
  simpa [T] using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a (x i))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).deriv

private lemma D_J_other {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    {i j : Fin 3} (h : j ≠ i) (a : ℝ) (x : X) :
    D j (J i a f) x = J i a (D j f) x := by
  rw [D_eq_line_deriv (J_smooth hf i a)]
  simp only [J, Function.update_of_ne h.symm]
  rw [← D_eq_line_deriv (T_smooth hf i a (x i)), D_T_other hf h]

private lemma T_D_self {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) (a b : ℝ) (x : X) :
    T i a b (D i f) x = f (update x i b) - f (update x i a) := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => line_comp_hasDerivAt hf x i t)
    (((D_smooth hf i).continuous.comp (line_continuous x i)).intervalIntegrable a b)

private lemma T_zero {f : X → ℝ} {i : Fin 3} {a b : ℝ} {x : X}
    (h : ∀ t ∈ uIcc a b, f (update x i t) = 0) :
    T i a b f x = 0 := by
  rw [T, intervalIntegral.integral_congr (g := fun _ => 0) h, intervalIntegral.integral_zero]

private lemma T_add {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (a b : ℝ) (x : X) :
    T i a b (fun y => f y + g y) x = T i a b f x + T i a b g x :=
  intervalIntegral.integral_add
    ((hf.continuous.comp (line_continuous x i)).intervalIntegrable a b)
    ((hg.continuous.comp (line_continuous x i)).intervalIntegrable a b)

private lemma J_eq_T_of_le {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    {i : Fin 3} {a b : ℝ} {x : X} (hx : b ≤ x i)
    (h : ∀ t ≥ b, f (update x i t) = 0) :
    J i a f x = T i a b f x := by
  have hz : T i b (x i) f x = 0 :=
    T_zero fun t ht => h t ((uIcc_of_le hx ▸ ht).1)
  have hc := hf.continuous.comp (line_continuous x i)
  have heq := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a b) (hc.intervalIntegrable b (x i))
  change T i a b f x + T i b (x i) f x = J i a f x at heq
  rw [hz, add_zero] at heq
  exact heq.symm

private def VanishesOutside (R : ℝ) (i : Fin 3) (f : X → ℝ) : Prop :=
  ∀ x, x i ≤ -R ∨ R ≤ x i → f x = 0

private lemma T_vanishes_transverse {R a b : ℝ} {i j : Fin 3} {f : X → ℝ}
    (h : j ≠ i) (hf : VanishesOutside R j f) :
    VanishesOutside R j (T i a b f) := by
  intro x hx
  exact T_zero fun t _ => hf _ (by simpa only [Function.update_of_ne h] using hx)

private lemma J_vanishes_transverse {R a : ℝ} {i j : Fin 3} {f : X → ℝ}
    (h : j ≠ i) (hf : VanishesOutside R j f) :
    VanishesOutside R j (J i a f) :=
  fun x hx => T_vanishes_transverse h hf x hx

private lemma J_zero_below {R : ℝ} {i : Fin 3} {f : X → ℝ}
    (hf : VanishesOutside R i f) {x : X} (hx : x i ≤ -R) :
    J i (-R) f x = 0 :=
  T_zero fun t ht => hf _ (Or.inl (by
    rw [Function.update_self]
    exact (uIcc_of_ge hx ▸ ht).2))

private lemma J_eq_total_above {R : ℝ} {i : Fin 3} {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : VanishesOutside R i f) {x : X} (hx : R ≤ x i) :
    J i (-R) f x = T i (-R) R f x :=
  J_eq_T_of_le hf hx fun t ht => hs _ (Or.inr (by rwa [Function.update_self]))

private lemma D_zero_on_line {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : X) (i : Fin 3) (h : ∀ t, D i f (update x i t) = 0) (t : ℝ) :
    f x = f (update x i t) := by
  have hd (s : ℝ) : HasDerivAt (fun z => f (update x i z)) 0 s :=
    h s ▸ line_comp_hasDerivAt hf x i s
  simpa only [Function.update_eq_self] using
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) (x i) t

private def cutoff (x : X) : ℝ := Real.smoothTransition (x 0)

private lemma cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (coord 0).contDiff

private lemma D_cutoff_other {i : Fin 3} (hi : i ≠ 0) (x : X) :
    D i cutoff x = 0 :=
  D_of_independent cutoff_smooth
    (fun y t => by simp only [cutoff, Function.update_of_ne hi.symm]) x

private lemma D_cutoff_eq (x : X) :
    D 0 cutoff x = deriv Real.smoothTransition (x 0) := by
  rw [D_eq_line_deriv cutoff_smooth]
  simp only [cutoff, Function.update_self]

private lemma D_D_cutoff_other {i : Fin 3} (hi : i ≠ 0) (x : X) :
    D i (D 0 cutoff) x = 0 :=
  D_of_independent (D_smooth cutoff_smooth 0) (fun y t => by
    simp only [D_cutoff_eq, Function.update_of_ne hi.symm]) x

private lemma D_cutoff_zero {R : ℝ} (hR : 1 < R) :
    VanishesOutside R 0 (D 0 cutoff) := by
  intro x hx
  rw [D_cutoff_eq]
  rcases hx with hx | hx
  · have hh : ∀ᶠ t : ℝ in 𝓝 (x 0), t < 0 := gt_mem_nhds (by linarith)
    exact ((hasDerivAt_const (x 0) (0 : ℝ)).congr_of_eventuallyEq
      (hh.mono fun t ht => Real.smoothTransition.zero_of_nonpos ht.le)).deriv
  · have hh : ∀ᶠ t : ℝ in 𝓝 (x 0), 1 < t := lt_mem_nhds (hR.trans_le hx)
    exact ((hasDerivAt_const (x 0) (1 : ℝ)).congr_of_eventuallyEq
      (hh.mono fun t ht => Real.smoothTransition.one_of_one_le ht.le)).deriv

private lemma exists_curl {u : X → X} (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0) :
    ∃ v, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ fieldCurl v = u := by
  let f (i : Fin 3) (x : X) := u x i
  have hf (i : Fin 3) : ContDiff ℝ ∞ (f i) := contDiff_component hu i
  have hdiv' (x : X) : D 0 (f 0) x + D 1 (f 1) x + D 2 (f 2) x = 0 := by
    simpa only [pd_eq_D hu] using hdiv x
  obtain ⟨M, hM, hbound⟩ := hcu.isBounded.exists_pos_norm_le
  let R := M + 2
  have hR : 1 < R := by dsimp [R]; linarith
  have hfzero (i j : Fin 3) : VanishesOutside R j (f i) := by
    intro x hx
    by_cases h : x ∈ tsupport u
    · have hnorm := (norm_le_pi_norm x j).trans (hbound x h)
      rw [Real.norm_eq_abs, abs_le] at hnorm
      change x j ≤ -(M + 2) ∨ M + 2 ≤ x j at hx
      rcases hx with hx | hx <;> linarith [hnorm.1, hnorm.2]
    · have hz := image_eq_zero_of_notMem_tsupport h
      simp [f, hz]

  -- Integrating the divergence equation gives the curl of the uncut primitive
  -- and the compatibility equation for its values on the upper face.
  have integral_div (b : ℝ) (x : X) :
      T 0 (-R) b (D 0 (f 0)) x +
        (T 0 (-R) b (D 1 (f 1)) x + T 0 (-R) b (D 2 (f 2)) x) = 0 := by
    rw [← T_add (D_smooth (hf 1) 1) (D_smooth (hf 2) 2),
      ← T_add (D_smooth (hf 0) 0) ((D_smooth (hf 1) 1).add (D_smooth (hf 2) 2))]
    exact T_zero fun t _ => by simpa only [add_assoc] using hdiv' (update x 0 t)
  have f0_lower (x : X) : f 0 (update x 0 (-R)) = 0 :=
    hfzero 0 0 _ (Or.inl (by rw [Function.update_self]))
  have raw_div (x : X) :
      J 0 (-R) (D 1 (f 1)) x + J 0 (-R) (D 2 (f 2)) x = -f 0 x := by
    have h := integral_div (x 0) x
    rw [T_D_self (hf 0), Function.update_eq_self, f0_lower, sub_zero] at h
    change f 0 x + (J 0 (-R) (D 1 (f 1)) x + J 0 (-R) (D 2 (f 2)) x) = 0 at h
    linarith

  let a := T 0 (-R) R (f 1)
  let b := T 0 (-R) R (f 2)
  have ha : ContDiff ℝ ∞ a := T_smooth (hf 1) 0 (-R) R
  have hb : ContDiff ℝ ∞ b := T_smooth (hf 2) 0 (-R) R
  have tail_div (x : X) : D 1 a x + D 2 b x = 0 := by
    dsimp only [a, b]
    rw [D_T_other (hf 1) (by decide : (1 : Fin 3) ≠ 0),
      D_T_other (hf 2) (by decide : (2 : Fin 3) ≠ 0)]
    have h := integral_div R x
    rw [T_D_self (hf 0), f0_lower, hfzero 0 0 _ (Or.inr (by rw [Function.update_self])),
      sub_zero, zero_add] at h
    exact h
  have haz {j : Fin 3} (hj : j ≠ 0) : VanishesOutside R j a :=
    T_vanishes_transverse hj (hfzero 1 j)
  have hbz {j : Fin 3} (hj : j ≠ 0) : VanishesOutside R j b :=
    T_vanishes_transverse hj (hfzero 2 j)

  -- The upper-face primitive has gradient (b, -a) in the two transverse coordinates.
  let H := J 1 (-R) b
  have hH : ContDiff ℝ ∞ H := J_smooth hb 1 (-R)
  have H1 (x : X) : D 1 H x = b x := D_J_self hb 1 (-R) x
  have H2 (x : X) : D 2 H x = -a x := by
    change D 2 (J 1 (-R) b) x = -a x
    rw [D_J_other hb (by decide : (2 : Fin 3) ≠ 1)]
    have hT : J 1 (-R) (D 1 a) x + J 1 (-R) (D 2 b) x = 0 := by
      change T 1 (-R) (x 1) (D 1 a) x + T 1 (-R) (x 1) (D 2 b) x = 0
      rw [← T_add (D_smooth ha 1) (D_smooth hb 2)]
      exact T_zero fun t _ => tail_div (update x 1 t)
    have hJa : J 1 (-R) (D 1 a) x = a x := by
      unfold J
      rw [T_D_self ha, Function.update_eq_self,
        haz (by decide : (1 : Fin 3) ≠ 0) (update x 1 (-R))
          (Or.inl (by rw [Function.update_self])), sub_zero]
    rw [hJa] at hT
    linarith
  have H_z2 : VanishesOutside R 2 H :=
    J_vanishes_transverse (by decide) (hbz (by decide))
  have H_z1 : VanishesOutside R 1 H := by
    intro x hx
    have hline (t : ℝ) : D 2 H (update x 2 t) = 0 := by
      rw [H2, haz (by decide : (1 : Fin 3) ≠ 0) (update x 2 t)
        (by simpa only [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] using hx), neg_zero]
    rw [D_zero_on_line hH x 2 hline (-R)]
    exact H_z2 _ (Or.inl (by rw [Function.update_self]))

  -- Subtract the gradient of the cutoff times the upper-face primitive.
  let A (x : X) := -(D 0 cutoff x * H x)
  let B (x : X) := J 0 (-R) (f 2) x - cutoff x * b x
  let C (x : X) := cutoff x * a x - J 0 (-R) (f 1) x
  let v (x : X) := ![A x, B x, C x]
  have hA := ((D_smooth cutoff_smooth 0).mul hH).neg
  have hB := (J_smooth (hf 2) 0 (-R)).sub (cutoff_smooth.mul hb)
  have hC := (cutoff_smooth.mul ha).sub (J_smooth (hf 1) 0 (-R))
  have hv : ContDiff ℝ ∞ v := contDiff_vector hA hB hC
  refine ⟨v, hv, ?_, ?_⟩
  · have compactBox : IsCompact {x : X | ∀ i, x i ∈ Icc (-R) R} :=
      isCompact_pi_infinite (fun _ : Fin 3 => isCompact_Icc)
    apply HasCompactSupport.intro compactBox
    intro x hx
    simp only [mem_ofPred_eq, mem_Icc, not_forall, not_and_or, not_le] at hx
    obtain ⟨i, hi⟩ := hx
    have hx : x i ≤ -R ∨ R ≤ x i := hi.imp le_of_lt le_of_lt
    have allzero (hA : A x = 0) (hB : B x = 0) (hC : C x = 0) : v x = 0 := by
      ext k
      fin_cases k
      exacts [hA, hB, hC]
    by_cases h : i = 0
    · subst i
      have hAz : A x = 0 := by simp only [A, D_cutoff_zero hR x hx, zero_mul, neg_zero]
      rcases hx with hx | hx
      · have hc : cutoff x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        exact allzero hAz
          (by simp [B, hc, J_zero_below (hfzero 2 0) hx])
          (by simp [C, hc, J_zero_below (hfzero 1 0) hx])
      · have hc : cutoff x = 1 := Real.smoothTransition.one_of_one_le (hR.le.trans hx)
        exact allzero hAz
          (by simp [B, hc, J_eq_total_above (hf 2) (hfzero 2 0) hx, b])
          (by simp [C, hc, J_eq_total_above (hf 1) (hfzero 1 0) hx, a])
    · have hHz : H x = 0 := by
        fin_cases i
        · exact (h rfl).elim
        · exact H_z1 x hx
        · exact H_z2 x hx
      exact allzero
        (by simp [A, hHz])
        (by simp [B, J_vanishes_transverse h (hfzero 2 i) x hx, hbz h x hx])
        (by simp [C, J_vanishes_transverse h (hfzero 1 i) x hx, haz h x hx])
  · ext x i
    fin_cases i
    · change pd 1 2 v x - pd 2 1 v x = f 0 x
      rw [pd_eq_D hv, pd_eq_D hv]
      change D 1 C x - D 2 B x = f 0 x
      dsimp only [B, C]
      rw [D_sub (cutoff_smooth.mul ha) (J_smooth (hf 1) 0 (-R)),
        D_sub (J_smooth (hf 2) 0 (-R)) (cutoff_smooth.mul hb),
        D_mul cutoff_smooth ha, D_mul cutoff_smooth hb,
        D_cutoff_other (by decide : (1 : Fin 3) ≠ 0),
        D_cutoff_other (by decide : (2 : Fin 3) ≠ 0),
        D_J_other (hf 1) (by decide : (1 : Fin 3) ≠ 0),
        D_J_other (hf 2) (by decide : (2 : Fin 3) ≠ 0)]
      linear_combination cutoff x * tail_div x - raw_div x
    · change pd 2 0 v x - pd 0 2 v x = f 1 x
      rw [pd_eq_D hv, pd_eq_D hv]
      change D 2 A x - D 0 C x = f 1 x
      dsimp only [A, C]
      rw [D_neg, D_mul (D_smooth cutoff_smooth 0) hH,
        D_D_cutoff_other (by decide : (2 : Fin 3) ≠ 0), H2,
        D_sub (cutoff_smooth.mul ha) (J_smooth (hf 1) 0 (-R)),
        D_mul cutoff_smooth ha, show D 0 a x = 0 from D_T_self (hf 1) 0 (-R) R x,
        D_J_self (hf 1)]
      ring
    · change pd 0 1 v x - pd 1 0 v x = f 2 x
      rw [pd_eq_D hv, pd_eq_D hv]
      change D 0 B x - D 1 A x = f 2 x
      dsimp only [A, B]
      rw [D_sub (J_smooth (hf 2) 0 (-R)) (cutoff_smooth.mul hb),
        D_J_self (hf 2), D_mul cutoff_smooth hb,
        show D 0 b x = 0 from D_T_self (hf 2) 0 (-R) R x,
        D_neg, D_mul (D_smooth cutoff_smooth 0) hH,
        D_D_cutoff_other (by decide : (1 : Fin 3) ≠ 0), H1]
      ring

end

end OMA.Proof_mo_240046

open OMA.Proof_mo_240046 in
theorem OMA.solution : type_of% @OMA.S_mo_240046.main := by
  apply Set.Subset.antisymm
  · intro u hu
    obtain ⟨v, hv, hvc, rfl⟩ := exists_curl hu.1 hu.2.1 hu.2.2
    exact ⟨v, ⟨hv, hvc⟩, rfl⟩
  · rintro _ ⟨v, ⟨hv, hvc⟩, rfl⟩
    exact ⟨curl_smooth hv, curl_compact hvc, div_curl hv⟩
