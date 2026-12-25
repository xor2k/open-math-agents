import OMAStatements.S_mo_283299

namespace OMA.P_mo_283299

open OMA.S_mo_283299 Complex Filter Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line (v : ℝ × ℝ) (g : ℝ × ℝ → E) (p : ℝ × ℝ) (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun t : ℝ => g (p + t • v)) (pd v g p) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    simpa using this
  have h2 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hg.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

lemma line' (v : ℝ × ℝ) (g : ℝ × ℝ → E) (p : ℝ × ℝ) (hg : Differentiable ℝ g) (t : ℝ) :
    HasDerivAt (fun t : ℝ => g (p + t • v)) (pd v g (p + t • v)) t := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v t := by
    have := ((hasDerivAt_id t).smul_const v).const_add p
    simpa using this
  exact ((hg _).hasFDerivAt).comp_hasDerivAt t h1

lemma pd_eq (v : ℝ × ℝ) (g : ℝ × ℝ → E) (p : ℝ × ℝ) (hg : DifferentiableAt ℝ g p) (d : E)
    (h : HasDerivAt (fun t : ℝ => g (p + t • v)) d 0) : pd v g p = d := (line v g p hg).unique h

lemma pd_diff (v : ℝ × ℝ) (g : ℝ × ℝ → E) (hg : ContDiff ℝ 2 g) : Differentiable ℝ (pd v g) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  exact (h1.clm_apply contDiff_const).differentiable (by norm_num)

lemma pd_comm (v w : ℝ × ℝ) (g : ℝ × ℝ → E) (hg : ContDiff ℝ 2 g) (p : ℝ × ℝ) : pd v (pd w g) p = pd w (pd v g) p := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p := h1.differentiable (by norm_num) p
  have key : ∀ a b : ℝ × ℝ, pd a (pd b g) p = fderiv ℝ (fderiv ℝ g) p a b := by
    intro a b
    show fderiv ℝ (fun q => fderiv ℝ g q b) p a = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) v w

end

/-- The second derivative test at a maximum. -/
lemma second_max (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f) (p : ℝ × ℝ) (hp : DifferentiableAt ℝ (pd v f) p)
    (hmax : ∀ q, f q ≤ f p) : pd v (pd v f) p ≤ 0 := by
  by_contra hcon
  push Not at hcon
  let g : ℝ → ℝ := fun t => f (p + t • v)
  have hg0 : g 0 = f p := by simp [g]
  have h1 : deriv g = fun t => pd v f (p + t • v) := funext fun t => (line' v f p hf t).deriv
  have h2 : deriv (deriv g) 0 = pd v (pd v f) p := by
    rw [h1]
    exact (line v (pd v f) p hp).deriv
  have hM : IsLocalMax g 0 := Eventually.of_forall fun t => by
    rw [hg0]; exact hmax _
  have h3 : deriv g 0 = 0 := hM.deriv_eq_zero
  have hc : ContinuousAt g 0 := (line' v f p hf 0).continuousAt
  have hm : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (by rw [h2]; exact hcon) h3 hc
  have he : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hM, hm] with t ht ht'
    exact le_antisymm ht ht'
  have h4 : deriv (deriv g) 0 = 0 := by
    have := he.deriv.deriv_eq
    rw [this]
    simp
  rw [h2] at h4
  exact hcon.ne' h4

lemma second_min (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f) (p : ℝ × ℝ) (hp : DifferentiableAt ℝ (pd v f) p)
    (hmin : ∀ q, f p ≤ f q) : 0 ≤ pd v (pd v f) p := by
  have hn : ∀ g : ℝ × ℝ → ℝ, pd v (fun q => -g q) = fun q => -pd v g q := by
    intro g
    funext q
    show fderiv ℝ (fun q => -g q) q v = _
    rw [fderiv_fun_neg]
    rfl
  have h := second_max v (fun q => -f q) hf.neg p (by rw [hn]; exact hp.neg) (fun q => neg_le_neg (hmin q))
  rw [hn, hn] at h
  linarith

variable {u : ℝ × ℝ → ℂ}

/-- The logarithmic derivative of u. -/
noncomputable def ld (v : ℝ × ℝ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := pd v u p / u p

lemma ld_diff (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0) (v : ℝ × ℝ) : Differentiable ℝ (ld v u) := by
  intro p
  have h1 := pd_diff v u hu p
  have h2 : DifferentiableAt ℝ u p := hu.differentiable (by norm_num) p
  have h3 : DifferentiableAt ℝ (fun z : ℂ => z⁻¹) (u p) :=
    (differentiableAt_inv (𝕜 := ℂ) (h0 p)).restrictScalars ℝ
  have h4 : DifferentiableAt ℝ (fun q => (u q)⁻¹) p := h3.comp p h2
  exact h1.fun_mul h4

lemma pd_ld (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0) (v w : ℝ × ℝ) (p : ℝ × ℝ) :
    pd v (ld w u) p = (pd v (pd w u) p * u p - pd w u p * pd v u p) / u p ^ 2 := by
  apply pd_eq v _ p (ld_diff hu h0 w p)
  have h1 := line v (pd w u) p (pd_diff w u hu p)
  have h2 := line v u p (hu.differentiable (by norm_num) p)
  have h3 := h1.fun_div h2 (by simpa using h0 p)
  simp only [zero_smul, add_zero] at h3
  exact h3

lemma ld_closed (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0) (v w : ℝ × ℝ) (p : ℝ × ℝ) :
    pd v (ld w u) p = pd w (ld v u) p := by
  rw [pd_ld hu h0, pd_ld hu h0, pd_comm v w u hu p, mul_comm (pd w u p) (pd v u p)]

lemma pd_im (v : ℝ × ℝ) (g : ℝ × ℝ → ℂ) (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    pd v (fun q => (g q).im) p = (pd v g p).im := by
  apply pd_eq v _ p
  · exact Complex.imCLM.differentiableAt.comp p (hg p)
  · exact (Complex.imCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (line v g p (hg p))

lemma im_diff (g : ℝ × ℝ → ℂ) (hg : Differentiable ℝ g) : Differentiable ℝ fun q => (g q).im :=
  fun p => Complex.imCLM.differentiableAt.comp p (hg p)

noncomputable def lg (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ := Real.log ‖u p‖

lemma lg_diff (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0) : Differentiable ℝ (lg u) := by
  intro p
  have h2 : DifferentiableAt ℝ u p := hu.differentiable (by norm_num) p
  exact (h2.norm ℝ (h0 p)).log (norm_ne_zero_iff.2 (h0 p))

lemma pd_lg (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0) (v : ℝ × ℝ) (p : ℝ × ℝ) : pd v (lg u) p = (ld v u p).re := by
  apply pd_eq v _ p (lg_diff hu h0 p)
  have h2 := line v u p (hu.differentiable (by norm_num) p)
  have hr : HasDerivAt (fun t : ℝ => (u (p + t • v)).re) (pd v u p).re 0 :=
    (Complex.reCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h2
  have hi : HasDerivAt (fun t : ℝ => (u (p + t • v)).im) (pd v u p).im 0 :=
    (Complex.imCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h2
  have hq : HasDerivAt (fun t : ℝ => (u (p + t • v)).re * (u (p + t • v)).re + (u (p + t • v)).im * (u (p + t • v)).im)
      ((pd v u p).re * (u p).re + (u p).re * (pd v u p).re + ((pd v u p).im * (u p).im + (u p).im * (pd v u p).im)) 0 := by
    have := (hr.fun_mul hr).fun_add (hi.fun_mul hi)
    simpa using this
  have hn : (u p).re * (u p).re + (u p).im * (u p).im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact Complex.normSq_pos.2 (h0 p) |>.ne'
  have hl := (hq.log (by simpa using hn)).const_mul (1 / 2 : ℝ)
  have hfun : (fun t : ℝ => lg u (p + t • v)) = fun t : ℝ => (1 / 2 : ℝ) *
      Real.log ((u (p + t • v)).re * (u (p + t • v)).re + (u (p + t • v)).im * (u (p + t • v)).im) := by
    funext t
    show Real.log ‖_‖ = _
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  rw [hfun]
  refine hl.congr_deriv ?_
  rw [zero_smul, add_zero, ld, Complex.div_re, Complex.normSq_apply]
  field_simp
  ring

/-- The first equation in terms of logarithmic derivatives. -/
lemma first (h0 : ∀ p, u p ≠ 0) (A1 A2 : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (h : (pd (1, 0) u p - I * A1 p * u p) + I * (pd (0, 1) u p - I * A2 p * u p) = 0) :
    (ld (1, 0) u p).re = (ld (0, 1) u p).im - A2 p ∧ (ld (0, 1) u p).re = A1 p - (ld (1, 0) u p).im := by
  have h1 : ld (1, 0) u p = I * A1 p - I * ld (0, 1) u p - A2 p := by
    rw [ld, ld]
    have := h0 p
    field_simp
    linear_combination h + (A2 p * u p : ℂ) * I_sq
  constructor
  · have := congrArg Complex.re h1
    simpa using this
  · have := congrArg Complex.im h1
    simp at this
    linarith

lemma pd_sub (v : ℝ × ℝ) (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pd v (fun q => f q - g q) p = pd v f p - pd v g p := by
  show fderiv ℝ (fun q => f q - g q) p v = _
  rw [fderiv_fun_sub hf hg]
  rfl

section Main
variable {A1 A2 : ℝ × ℝ → ℝ} (hA1 : ContDiff ℝ 1 A1) (hA2 : ContDiff ℝ 1 A2) (hu : ContDiff ℝ 2 u)
include hA1 hA2 hu

lemma laplace (h0 : ∀ p, u p ≠ 0)
    (h : ∀ p, (pd (1, 0) u p - I * A1 p * u p) + I * (pd (0, 1) u p - I * A2 p * u p) = 0) :
    (∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), Differentiable ℝ (pd v (lg u))) ∧
    ∀ p, pd (1, 0) (pd (1, 0) (lg u)) p + pd (0, 1) (pd (0, 1) (lg u)) p = -curvature A1 A2 p := by
  have e1 : pd (1, 0) (lg u) = fun q => (ld (0, 1) u q).im - A2 q :=
    funext fun q => (pd_lg hu h0 _ q).trans (first h0 A1 A2 q (h q)).1
  have e2 : pd (0, 1) (lg u) = fun q => A1 q - (ld (1, 0) u q).im :=
    funext fun q => (pd_lg hu h0 _ q).trans (first h0 A1 A2 q (h q)).2
  have d1 := im_diff _ (ld_diff hu h0 (1, 0))
  have d2 := im_diff _ (ld_diff hu h0 (0, 1))
  have a1 : Differentiable ℝ A1 := hA1.differentiable (by norm_num)
  have a2 : Differentiable ℝ A2 := hA2.differentiable (by norm_num)
  refine ⟨?_, fun p => ?_⟩
  · rintro v (rfl | rfl)
    · rw [e1]; exact d2.sub a2
    · rw [e2]; exact a1.sub d1
  · rw [e1, e2, pd_sub _ _ _ p (d2 p) (a2 p), pd_sub _ _ _ p (a1 p) (d1 p), pd_im _ _ (ld_diff hu h0 _),
      pd_im _ _ (ld_diff hu h0 _), ld_closed hu h0 (1, 0) (0, 1) p, curvature]
    ring

lemma flat_of_parallel (h0 : ∀ p, u p ≠ 0) (h1 : ∀ p, pd (1, 0) u p = I * A1 p * u p)
    (h2 : ∀ p, pd (0, 1) u p = I * A2 p * u p) (p : ℝ × ℝ) : curvature A1 A2 p = 0 := by
  have e1 : A1 = fun q => (ld (1, 0) u q).im := by
    funext q
    rw [ld, h1, mul_div_assoc, div_self (h0 q), mul_one]
    simp
  have e2 : A2 = fun q => (ld (0, 1) u q).im := by
    funext q
    rw [ld, h2, mul_div_assoc, div_self (h0 q), mul_one]
    simp
  rw [curvature, e1, e2, pd_im _ _ (ld_diff hu h0 _), pd_im _ _ (ld_diff hu h0 _), ld_closed hu h0 (1, 0) (0, 1) p, sub_self]

lemma const_log (Λ : AddSubgroup (ℝ × ℝ)) (hΛ : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ p, ∃ l ∈ Λ, p + l ∈ K) (τ : ℝ)
    (hper : ∀ l ∈ Λ, ∀ p, ‖u (p + l)‖ = ‖u p‖) (hv : IsLogVortex τ A1 A2 u) (p : ℝ × ℝ) : lg u p = τ := by
  obtain ⟨h0, h1, h2⟩ := hv
  obtain ⟨K, hK, hcov⟩ := hΛ
  obtain ⟨hd, hlap⟩ := laplace hA1 hA2 hu h0 h1
  have hf := lg_diff hu h0
  have hne : K.Nonempty := by
    obtain ⟨l, -, hl⟩ := hcov 0
    exact ⟨_, hl⟩
  have hp : ∀ l ∈ Λ, ∀ p, lg u (p + l) = lg u p := fun l hl p => congrArg Real.log (hper l hl p)
  have hv' : ∀ q, curvature A1 A2 q + lg u q = τ := h2
  obtain ⟨M, -, hM⟩ := hK.exists_isMaxOn hne hf.continuous.continuousOn
  obtain ⟨m, -, hm⟩ := hK.exists_isMinOn hne hf.continuous.continuousOn
  have hM' : ∀ q, lg u q ≤ lg u M := by
    intro q
    obtain ⟨l, hl, hlK⟩ := hcov q
    rw [← hp l hl q]
    exact hM hlK
  have hm' : ∀ q, lg u m ≤ lg u q := by
    intro q
    obtain ⟨l, hl, hlK⟩ := hcov q
    rw [← hp l hl q]
    exact hm hlK
  have b1 := second_max (1, 0) _ hf M (hd _ (Or.inl rfl) M) hM'
  have b2 := second_max (0, 1) _ hf M (hd _ (Or.inr rfl) M) hM'
  have b3 := second_min (1, 0) _ hf m (hd _ (Or.inl rfl) m) hm'
  have b4 := second_min (0, 1) _ hf m (hd _ (Or.inr rfl) m) hm'
  have c1 := hlap M
  have c2 := hlap m
  have c3 := hv' M
  have c4 := hv' m
  have c5 := hM' p
  have c6 := hm' p
  linarith

lemma parallel (Λ : AddSubgroup (ℝ × ℝ)) (hΛ : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ p, ∃ l ∈ Λ, p + l ∈ K) (τ : ℝ)
    (hper : ∀ l ∈ Λ, ∀ p, ‖u (p + l)‖ = ‖u p‖) (hv : IsLogVortex τ A1 A2 u) (p : ℝ × ℝ) :
    ‖u p‖ = Real.exp τ ∧ pd (1, 0) u p = I * A1 p * u p ∧ pd (0, 1) u p = I * A2 p * u p := by
  have hc := const_log hA1 hA2 hu Λ hΛ τ hper hv
  obtain ⟨h0, h1, h2⟩ := hv
  have hfun : lg u = fun _ => τ := funext hc
  have hz : ∀ v, (ld v u p).re = 0 := by
    intro v
    rw [← pd_lg hu h0 v p, hfun]
    show fderiv ℝ (fun _ => τ) p v = 0
    simp
  obtain ⟨f1, f2⟩ := first h0 A1 A2 p (h1 p)
  rw [hz] at f1 f2
  have g1 : ld (1, 0) u p = I * A1 p := by
    apply Complex.ext
    · rw [hz]; simp
    · simp; linarith
  have g2 : ld (0, 1) u p = I * A2 p := by
    apply Complex.ext
    · rw [hz]; simp
    · simp; linarith
  refine ⟨?_, (div_eq_iff (h0 p)).1 g1, (div_eq_iff (h0 p)).1 g2⟩
  have := hc p
  rw [← this]
  exact (Real.exp_log (norm_pos_iff.2 (h0 p))).symm

end Main

lemma pd_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ × ℝ) (c : E) (p : ℝ × ℝ) :
    pd v (fun _ => c) p = 0 := by
  show fderiv ℝ (fun _ => c) p v = 0
  simp

end OMA.P_mo_283299

open OMA.S_mo_283299 OMA.P_mo_283299 in
theorem OMA.solution : type_of% @OMA.S_mo_283299.main := by
  intro Λ hΛ τ
  refine ⟨fun A1 A2 u hA1 hA2 hu hper => ⟨⟨fun hv => parallel hA1 hA2 hu Λ hΛ τ hper hv, fun h => ?_⟩, fun hv p => ?_⟩, ?_⟩
  · have h0 : ∀ p, u p ≠ 0 := by
      intro p hp
      have := (h p).1
      rw [hp, norm_zero] at this
      exact (Real.exp_pos τ).ne this
    refine ⟨h0, fun p => ?_, fun p => ?_⟩
    · rw [(h p).2.1, (h p).2.2]
      ring
    · rw [flat_of_parallel hA1 hA2 hu h0 (fun p => (h p).2.1) (fun p => (h p).2.2), (h p).1, Real.log_exp, zero_add]
  · have h := parallel hA1 hA2 hu Λ hΛ τ hper hv
    exact flat_of_parallel hA1 hA2 hu hv.1 (fun p => (h p).2.1) (fun p => (h p).2.2) p
  · refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
    · show (Real.exp τ : ℂ) ≠ 0
      exact_mod_cast (Real.exp_pos τ).ne'
    · rw [pd_const, pd_const]
      simp
    · rw [curvature, pd_const, pd_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos τ), Real.log_exp]
      ring
