import OMAStatements.S_mo_119712

/-!
Direct verification in coordinates; the last part is Stokes on the torus.
-/

open OMA.S_mo_119712 Complex

namespace P119712

lemma hproj (i : Fin 4) (g : V) :
    HasFDerivAt (fun x : V => x i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i) g :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).hasFDerivAt

lemma fd_quot (i j : Fin 4) (g u : V) (K : ℂ) (h : g j ≠ 0) :
    fderiv ℂ (fun x : V => x i / x j * K) g u = (u i * g j - g i * u j) / g j ^ 2 * K := by
  have h2 : HasFDerivAt (fun x : V => (x j)⁻¹) _ g := (hasDerivAt_inv h).comp_hasFDerivAt g (hproj j g)
  have h3 := ((hproj i g).mul h2).mul_const K
  have h4 : (fun x : V => x i / x j * K) = fun x : V => x i * (x j)⁻¹ * K := by
    funext x; rw [div_eq_mul_inv]
  rw [h4]
  have h5 := h3.fderiv
  refine (congrArg (fun L : V →L[ℂ] ℂ => L u) h5).trans ?_
  simp
  field_simp
  ring

lemma dlog_A (g v : V) : dlog cA g v = v 0 / g 0 := by
  have : fderiv ℂ cA g = _ := (hproj 0 g).fderiv
  rw [dlog, this]; rfl

lemma dlog_C (g v : V) : dlog cC g v = v 2 / g 2 := by
  have : fderiv ℂ cC g = _ := (hproj 2 g).fderiv
  rw [dlog, this]; rfl

lemma symb_AC (g v w : V) : symb cA cC g v w = v 0 / g 0 * (w 2 / g 2) - w 0 / g 0 * (v 2 / g 2) := by
  simp only [symb, dlog_A, dlog_C]

lemma isSL_iff (g : V) : IsSL g ↔ g 0 * g 3 - g 1 * g 2 = 1 := by
  simp [IsSL, mat, Matrix.det_fin_two]

lemma omega_eq (g u v w : V) : omega g u v w =
    (Matrix.trace (!![g 3, -g 1; -g 2, g 0] * !![u 0, u 1; u 2, u 3] *
      (!![g 3, -g 1; -g 2, g 0] * !![v 0, v 1; v 2, v 3] *
        (!![g 3, -g 1; -g 2, g 0] * !![w 0, w 1; w 2, w 3])
      - !![g 3, -g 1; -g 2, g 0] * !![w 0, w 1; w 2, w 3] *
        (!![g 3, -g 1; -g 2, g 0] * !![v 0, v 1; v 2, v 3])))) := by
  simp [omega, theta, mat, Matrix.adjugate_fin_two]

lemma curvA (g u v w : V) (hg : IsSL g) (hu : Tang g u) (hv : Tang g v) (hw : Tang g w)
    (h : g 0 ≠ 0) : extd2 betaA g u v w = -(1 / 2) * omega g u v w := by
  rw [isSL_iff] at hg
  unfold Tang at hu hv hw
  have e1 : extd2 betaA g u v w = (u 1 * g 0 - g 1 * u 0) / g 0 ^ 2 * (v 0 * w 2 - v 2 * w 0)
      - (v 1 * g 0 - g 1 * v 0) / g 0 ^ 2 * (u 0 * w 2 - u 2 * w 0)
      + (w 1 * g 0 - g 1 * w 0) / g 0 ^ 2 * (u 0 * v 2 - u 2 * v 0) := by
    simp only [extd2, betaA, fd_quot 1 0 g _ _ h]
  rw [e1, omega_eq]
  have h3 : g 3 = (1 + g 1 * g 2) / g 0 := by field_simp; linear_combination hg
  have hu3 : u 3 = (g 1 * u 2 + g 2 * u 1 - g 3 * u 0) / g 0 := by
    field_simp; linear_combination hu
  have hv3 : v 3 = (g 1 * v 2 + g 2 * v 1 - g 3 * v 0) / g 0 := by
    field_simp; linear_combination hv
  have hw3 : w 3 = (g 1 * w 2 + g 2 * w 1 - g 3 * w 0) / g 0 := by
    field_simp; linear_combination hw
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hu3, hv3, hw3, h3]
  field_simp
  ring

lemma curvC (g u v w : V) (hg : IsSL g) (hu : Tang g u) (hv : Tang g v) (hw : Tang g w)
    (h : g 2 ≠ 0) : extd2 betaC g u v w = -(1 / 2) * omega g u v w := by
  rw [isSL_iff] at hg
  unfold Tang at hu hv hw
  have e1 : extd2 betaC g u v w = (u 3 * g 2 - g 3 * u 2) / g 2 ^ 2 * (v 0 * w 2 - v 2 * w 0)
      - (v 3 * g 2 - g 3 * v 2) / g 2 ^ 2 * (u 0 * w 2 - u 2 * w 0)
      + (w 3 * g 2 - g 3 * w 2) / g 2 ^ 2 * (u 0 * v 2 - u 2 * v 0) := by
    simp only [extd2, betaC, fd_quot 3 2 g _ _ h]
  rw [e1, omega_eq]
  have h3 : g 1 = (g 0 * g 3 - 1) / g 2 := by field_simp; linear_combination -hg
  have hu3 : u 1 = (g 3 * u 0 + g 0 * u 3 - g 1 * u 2) / g 2 := by
    field_simp; linear_combination -hu
  have hv3 : v 1 = (g 3 * v 0 + g 0 * v 3 - g 1 * v 2) / g 2 := by
    field_simp; linear_combination -hv
  have hw3 : w 1 = (g 3 * w 0 + g 0 * w 3 - g 1 * w 2) / g 2 := by
    field_simp; linear_combination -hw
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hu3, hv3, hw3, h3]
  field_simp
  ring

lemma theta_conj {x y : Matrix (Fin 2) (Fin 2) ℂ} (hx : x.det = 1) {g u g' u' : V}
    (hg : mat g' = x * mat g * y) (hu : mat u' = x * mat u * y) :
    theta g' u' = y.adjugate * theta g u * y := by
  have h1 : x.adjugate * x = 1 := by rw [Matrix.adjugate_mul, hx, one_smul]
  rw [theta, theta, hg, hu, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  calc y.adjugate * ((mat g).adjugate * x.adjugate) * (x * mat u * y)
      = y.adjugate * (mat g).adjugate * (x.adjugate * x) * mat u * y := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.one_mul]

lemma conj_mul {y A B : Matrix (Fin 2) (Fin 2) ℂ} (h : y * y.adjugate = 1) :
    (y.adjugate * A * y) * (y.adjugate * B * y) = y.adjugate * (A * B) * y := by
  calc (y.adjugate * A * y) * (y.adjugate * B * y)
      = y.adjugate * A * (y * y.adjugate) * B * y := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc, Matrix.one_mul]

lemma omega_inv (x y : Matrix (Fin 2) (Fin 2) ℂ) (g u v w g' u' v' w' : V) (hx : x.det = 1)
    (hy : y.det = 1) (hg : mat g' = x * mat g * y) (hu : mat u' = x * mat u * y)
    (hv : mat v' = x * mat v * y) (hw : mat w' = x * mat w * y) :
    omega g' u' v' w' = omega g u v w := by
  have h : y * y.adjugate = 1 := by rw [Matrix.mul_adjugate, hy, one_smul]
  unfold omega
  rw [theta_conj hx hg hu, theta_conj hx hg hv, theta_conj hx hg hw, conj_mul h, conj_mul h,
    ← Matrix.sub_mul, ← Matrix.mul_sub, conj_mul h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h,
    Matrix.one_mul]

lemma steinberg (f h k : V → ℂ) (g : V) (hf : DifferentiableAt ℂ f g) (hh : DifferentiableAt ℂ h g)
    (hf0 : f g ≠ 0) (hh0 : h g ≠ 0) (v w : V) :
    symb (fun x => f x * h x) k g v w = symb f k g v w + symb h k g v w ∧
      symb f h g v w = - symb h f g v w ∧
      (1 - f g ≠ 0 → symb f (fun x => 1 - f x) g v w = 0) := by
  have h1 : ∀ u, dlog (fun x => f x * h x) g u = dlog f g u + dlog h g u := by
    intro u
    have := (hf.hasFDerivAt.mul hh.hasFDerivAt).fderiv
    have h2 : fderiv ℂ (fun x => f x * h x) g u = f g * fderiv ℂ h g u + h g * fderiv ℂ f g u :=
      (congrArg (fun L : V →L[ℂ] ℂ => L u) this).trans (by simp)
    simp only [dlog, h2]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [symb, h1]; ring
  · simp only [symb]; ring
  · intro _
    have h3 : ∀ u, fderiv ℂ (fun x => 1 - f x) g u = - fderiv ℂ f g u := by
      intro u; rw [fderiv_const_sub]; rfl
    simp only [symb, dlog, h3]; ring

lemma hprojR (i : Fin 4) (g : V) :
    HasFDerivAt (𝕜 := ℝ) (fun x : V => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i) g :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) i).hasFDerivAt

lemma line_curv (g : V) (l : V → ℂ) (hc : g 2 ≠ 0) (hl : DifferentiableAt ℝ l g)
    (he : ∀ᶠ x in nhds g, exp (l x) = cA x) (v w : V) :
    extd1 (fun x u => l x * dlog cC x u) g v w = symb cA cC g v w := by
  have hexp : exp (l g) = g 0 := he.self_of_nhds
  have h0 : g 0 ≠ 0 := by rw [← hexp]; exact exp_ne_zero _
  have hd : ∀ u, fderiv ℝ l g u = u 0 / g 0 := by
    intro u
    have h1 : HasFDerivAt (𝕜 := ℝ) (fun x => exp (l x)) (exp (l g) • fderiv ℝ l g) g :=
      hl.hasFDerivAt.cexp
    have h2 : HasFDerivAt (𝕜 := ℝ) (fun x => exp (l x))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 0) g :=
      (hprojR 0 g).congr_of_eventuallyEq he
    have h3 := congrArg (fun L : V →L[ℝ] ℂ => L u) (h1.unique h2)
    simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      hexp] at h3
    rw [eq_div_iff h0, mul_comm]; exact h3
  have hinv : HasFDerivAt (𝕜 := ℝ) (fun x : V => (x 2)⁻¹)
      ((-(g 2 ^ 2)⁻¹) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 2)) g :=
    (hasDerivAt_inv hc).comp_hasFDerivAt_of_eq g (hprojR 2 g) rfl
  have hA : ∀ u z, fderiv ℝ (fun x => l x * dlog cC x u) g z =
      (z 0 / g 0) * (u 2 / g 2) - l g * (u 2 * z 2 / g 2 ^ 2) := by
    intro u z
    have h1 : (fun x => l x * dlog cC x u) = fun x => l x * (x 2)⁻¹ * u 2 := by
      funext x; rw [dlog_C]; ring
    rw [h1]
    have h2 := ((hl.hasFDerivAt.mul hinv).mul_const (u 2)).fderiv
    refine (congrArg (fun L : V →L[ℝ] ℂ => L z) h2).trans ?_
    simp [hd]
    field_simp
    ring
  rw [extd1, hA, hA, symb_AC]
  ring

lemma dlog_pow (g : V) (hc : g 2 ≠ 0) (n : ℤ) (v : V) :
    dlog (fun x => cC x ^ n) g v = n * dlog cC g v := by
  have h1 := ((hasDerivAt_zpow n (g 2) (Or.inl hc)).comp_hasFDerivAt g (hproj 2 g)).fderiv
  have h2 : fderiv ℂ (fun x => cC x ^ n) g v = n * g 2 ^ (n - 1) * v 2 :=
    (congrArg (fun L : V →L[ℂ] ℂ => L v) h1).trans (by simp)
  rw [dlog_C, dlog, h2, zpow_sub_one₀ hc]
  have : g 2 ^ n ≠ 0 := zpow_ne_zero n hc
  simp only [cC]
  field_simp

/-- Tangent vectors of the torus. -/
noncomputable def vs (s : ℝ) : V := ![I * exp (s * I), 0, 0, -(I * exp (-(s * I)))]
noncomputable def vt (t : ℝ) : V := ![0, 0, I * exp (t * I), 0]

lemma dexp (s : ℝ) : HasDerivAt (fun r : ℝ => exp (r * I)) (I * exp (s * I)) s := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have h : HasDerivAt (fun r : ℝ => exp (r * I)) (exp (s * I) * (1 * I)) s := (h1.mul_const I).cexp
  rwa [one_mul, mul_comm] at h

lemma dexp' (s : ℝ) : HasDerivAt (fun r : ℝ => exp (-(r * I))) (-(I * exp (-(s * I)))) s := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have h : HasDerivAt (fun r : ℝ => exp (-(r * I))) (exp (-(s * I)) * (-(1 * I))) s :=
    (h1.mul_const I).neg.cexp
  rwa [one_mul, mul_neg, mul_comm (exp (-(s * I)))] at h

lemma tor_s (s t : ℝ) : HasDerivAt (fun r => torus r t) (vs s) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact dexp s
  · exact hasDerivAt_const s (0 : ℂ)
  · exact hasDerivAt_const s (exp (t * I))
  · exact dexp' s

lemma tor_t (s t : ℝ) : HasDerivAt (fun r => torus s r) (vt t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const t (exp (s * I))
  · exact hasDerivAt_const t (0 : ℂ)
  · exact dexp t
  · exact hasDerivAt_const t (exp (-(s * I)))

lemma tor_SL (s t : ℝ) : IsSL (torus s t) := by
  rw [isSL_iff]
  simp [torus, ← exp_add]

lemma tor_ne (s t : ℝ) : torus s t 0 ≠ 0 ∧ torus s t 2 ≠ 0 :=
  ⟨exp_ne_zero (s * I), exp_ne_zero (t * I)⟩

lemma symb_tor (s t : ℝ) : symb cA cC (torus s t) (vs s) (vt t) = -1 := by
  rw [symb_AC]
  have h1 := exp_ne_zero (s * I)
  have h2 := exp_ne_zero (t * I)
  simp [vs, vt, torus]

lemma period : (∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
    symb cA cC (torus s t) (deriv (fun r => torus r t) s) (deriv (fun r => torus s r) t))
      = (2 * Real.pi * I) ^ 2 := by
  simp only [(tor_s _ _).deriv, (tor_t _ _).deriv, symb_tor]
  simp [mul_pow]
  ring

lemma tang_s (s t : ℝ) : Tang (torus s t) (vs s) := by
  simp [Tang, torus, vs]; ring

lemma tang_t (s t : ℝ) : Tang (torus s t) (vt t) := by
  simp [Tang, torus, vt]

lemma tor_per (s t : ℝ) : torus (s + 2 * Real.pi) t = torus s t ∧
    torus s (t + 2 * Real.pi) = torus s t := by
  have h : ∀ r : ℝ, exp (((r + 2 * Real.pi : ℝ) : ℂ) * I) = exp (r * I) := by
    intro r
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  constructor
  · simp only [torus, h, exp_neg]
  · simp only [torus, h]

lemma cont_tor : Continuous (fun p : ℝ × ℝ => torus p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun p : ℝ × ℝ => exp (p.1 * I); fun_prop
  · exact continuous_const
  · change Continuous fun p : ℝ × ℝ => exp (p.2 * I); fun_prop
  · change Continuous fun p : ℝ × ℝ => exp (-(p.1 * I)); fun_prop

lemma cont_vs : Continuous vs := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun p : ℝ => I * exp (p * I); fun_prop
  · exact continuous_const
  · exact continuous_const
  · change Continuous fun p : ℝ => -(I * exp (-(p * I))); fun_prop

lemma cont_vt : Continuous vt := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · change Continuous fun p : ℝ => I * exp (p * I); fun_prop
  · exact continuous_const

lemma swap {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) (T : ℝ) (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, F s t) = ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, F s t := by
  simp only [intervalIntegral.integral_of_le hT]
  apply MeasureTheory.integral_integral_swap
  rw [MeasureTheory.Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma nontrivial : ¬ ∃ A : V → V →L[ℝ] ℂ, ContDiffOn ℝ 1 A {g | g 0 ≠ 0 ∧ g 2 ≠ 0} ∧
    ∀ g, IsSL g → g 0 ≠ 0 → g 2 ≠ 0 → ∀ v w, Tang g v → Tang g w →
      extd1 (fun x u => A x u) g v w = symb cA cC g v w := by
  rintro ⟨A, hA, hcurv⟩
  set W : Set V := {g | g 0 ≠ 0 ∧ g 2 ≠ 0} with hW
  have hWo : IsOpen W :=
    (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
      (isOpen_ne_fun (continuous_apply 2) continuous_const)
  have hd : ∀ s t, HasFDerivAt A (fderiv ℝ A (torus s t)) (torus s t) := fun s t =>
    ((hA.differentiableOn one_ne_zero).differentiableAt (hWo.mem_nhds (tor_ne s t))).hasFDerivAt
  have hfd : ∀ s t u z, fderiv ℝ (fun x => A x u) (torus s t) z = fderiv ℝ A (torus s t) z u := by
    intro s t u z
    have := ((hd s t).clm_apply (hasFDerivAt_const u (torus s t))).fderiv
    refine (congrArg (fun L : V →L[ℝ] ℂ => L z) this).trans ?_
    simp
  let Dq : ℝ → ℝ → ℂ := fun s t => fderiv ℝ A (torus s t) (vs s) (vt t)
  let Dp : ℝ → ℝ → ℂ := fun s t => fderiv ℝ A (torus s t) (vt t) (vs s)
  have hDA : Continuous (fun p : ℝ × ℝ => fderiv ℝ A (torus p.1 p.2)) :=
    (hA.continuousOn_fderiv_of_isOpen hWo le_rfl).comp_continuous cont_tor
      fun p => tor_ne p.1 p.2
  have hcq : Continuous (Function.uncurry Dq) :=
    (hDA.clm_apply (cont_vs.comp continuous_fst)).clm_apply (cont_vt.comp continuous_snd)
  have hcp : Continuous (Function.uncurry Dp) :=
    (hDA.clm_apply (cont_vt.comp continuous_snd)).clm_apply (cont_vs.comp continuous_fst)
  have hdq : ∀ s t, HasDerivAt (fun r => A (torus r t) (vt t)) (Dq s t) s := by
    intro s t
    have h1 := (hd s t).comp_hasDerivAt s (tor_s s t)
    have h2 := h1.clm_apply (hasDerivAt_const s (vt t))
    simpa [Dq] using h2
  have hdp : ∀ s t, HasDerivAt (fun r => A (torus s r) (vs s)) (Dp s t) t := by
    intro s t
    have h1 := (hd s t).comp_hasDerivAt t (tor_t s t)
    have h2 := h1.clm_apply (hasDerivAt_const t (vs s))
    simpa [Dp] using h2
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hq0 : ∀ t, ∫ s in (0 : ℝ)..(2 * Real.pi), Dq s t = 0 := by
    intro t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdq s t)
      ((hcq.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    have := (tor_per 0 t).1
    rw [zero_add] at this
    rw [this, sub_self]
  have hp0 : ∀ s, ∫ t in (0 : ℝ)..(2 * Real.pi), Dp s t = 0 := by
    intro s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdp s t)
      ((hcp.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    have := (tor_per s 0).2
    rw [zero_add] at this
    rw [this, sub_self]
  have hdiff : ∀ s t, Dq s t = Dp s t - 1 := by
    intro s t
    have := hcurv _ (tor_SL s t) (tor_ne s t).1 (tor_ne s t).2 _ _ (tang_s s t) (tang_t s t)
    rw [symb_tor, extd1, hfd, hfd] at this
    linear_combination this
  have h1 : ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), Dq s t = 0 := by
    rw [swap hcq _ hpi]
    simp [hq0]
  have h2 : ∀ s, ∫ t in (0 : ℝ)..(2 * Real.pi), Dq s t = -(2 * Real.pi) := by
    intro s
    simp only [hdiff]
    have hc : Continuous (Dp s) := hcp.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const, hp0]
    simp
  simp only [h2] at h1
  simp [Real.pi_ne_zero] at h1

end P119712

open P119712 in
theorem OMA.solution : type_of% @OMA.S_mo_119712.main := by
  refine ⟨?_, ?_, ?_, ?_, omega_inv, ?_, tor_SL, period, nontrivial⟩
  · intro g hg
    rw [isSL_iff] at hg
    by_contra h
    push Not at h
    rw [h.1, h.2] at hg
    simp at hg
  · intro f h k g hf hh _ hf0 hh0 _ v w
    exact steinberg f h k g hf hh hf0 hh0 v w
  · intro g hg h0 h2 v w
    rw [isSL_iff] at hg
    rw [symb_AC, betaC, betaA]
    field_simp
    linear_combination (v 0 * w 2 - v 2 * w 0) * hg
  · intro g u v w hg hu hv hw
    exact ⟨curvA g u v w hg hu hv hw, curvC g u v w hg hu hv hw⟩
  · intro g l hc hl he v w
    refine ⟨line_curv g l hc hl he v w, fun n => ?_⟩
    rw [dlog_pow g hc]; ring
