import OMAStatements.S_mo_278928

open OMA.S_mo_278928
open MeasureTheory Set Filter
open scoped FourierTransform ContDiff Topology RealInnerProductSpace

open scoped Pointwise

lemma mo278928_integrable_tail {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) (ht : ∀ x, 1 < |x| → ‖f x‖ ≤ (|x| ^ 2)⁻¹) :
    Integrable f := by
  have hp : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num)
      (by norm_num)).congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx' : 0 ≤ x := by linarith [show 1 < x from hx]
    change x ^ (-(2 : ℝ)) = (x ^ (2 : ℕ))⁻¹
    rw [Real.rpow_neg hx', ← Real.rpow_natCast x 2]
    norm_num
  have hn := hp.comp_neg
  have hset : -(Ioi (1 : ℝ)) = Iio (-1) := by
    ext x
    simp
  rw [hset] at hn
  have hright : IntegrableOn f (Ioi 1) := by
    refine hp.mono' hf.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
    exact ae_of_all _ fun x hx => by
      have hx' : 0 ≤ x := by linarith [show 1 < x from hx]
      simpa only [abs_of_nonneg hx'] using ht x (by simpa only [abs_of_nonneg hx'] using (show 1 < x from hx))
  have hleft : IntegrableOn f (Iio (-1)) := by
    refine hn.mono' hf.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Iio).2 ?_)
    exact ae_of_all _ fun x hx => by
      have hx' : x ≤ 0 := by linarith [show x < -1 from hx]
      simpa only [abs_of_nonpos hx'] using ht x (by rw [abs_of_nonpos hx']; linarith [show x < -1 from hx])
  have hc : IntegrableOn f (Icc (-1) 1) := hf.integrableOn_Icc
  have hu : Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    grind
  have h := (hleft.union hc).union hright
  rwa [hu, integrableOn_univ] at h

lemma mo278928_cutoff_cont (β : ℝ → ℝ) (hβ : Continuous β)
    (δ : ℝ) (hδ : 0 < δ) (hδβ : ∀ s : ℝ, |s| < δ → β s = 1) :
    Continuous (cutoffReciprocal β) := by
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    have he : cutoffReciprocal β =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℂ)) := by
      have hab : {s : ℝ | |s| < δ} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hδ)
      filter_upwards [hab] with s hs
      simp [cutoffReciprocal, hδβ s hs]
    exact continuousAt_const.congr he.symm
  · exact Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.sub hβ.continuousAt).div continuousAt_id hx)

lemma mo278928_cutoff_tail (β : ℝ → ℝ)
    (hβ : ∀ s ∉ Icc (-1 : ℝ) 1, β s = 0) {x : ℝ} (hx : 1 < |x|) :
    cutoffReciprocal β x = (x : ℂ)⁻¹ := by
  have hx' : x ∉ Icc (-1 : ℝ) 1 := fun hm => (not_lt_of_ge (abs_le.2 hm)) hx
  simp [cutoffReciprocal, hβ x hx']

noncomputable def mo278928_r (x : ℝ) : ℂ := ((x : ℂ) + Complex.I)⁻¹

lemma mo278928_denom (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

lemma mo278928_r_cont : Continuous mo278928_r :=
  (Complex.continuous_ofReal.add continuous_const).inv₀ mo278928_denom

lemma mo278928_diff_tail (β : ℝ → ℝ)
    (hβ : ∀ s ∉ Icc (-1 : ℝ) 1, β s = 0) {x : ℝ} (hx : 1 < |x|) :
    ‖cutoffReciprocal β x - mo278928_r x‖ ≤ (|x| ^ 2)⁻¹ := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hc0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hd : (x : ℂ)⁻¹ - mo278928_r x =
      Complex.I / ((x : ℂ) * ((x : ℂ) + Complex.I)) := by
    unfold mo278928_r
    field_simp [hc0, mo278928_denom x]
    ring
  rw [mo278928_cutoff_tail β hβ hx, hd, norm_div, Complex.norm_I, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, ← one_div]
  have h := Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
  simp at h
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg x)

lemma mo278928_diff_bdd (β : ℝ → ℝ)
    (hβ : ∀ s ∉ Icc (-1 : ℝ) 1, β s = 0) (hc : Continuous (cutoffReciprocal β)) :
    MemLp (cutoffReciprocal β) 2 volume ∧
    Integrable (fun x => cutoffReciprocal β x - mo278928_r x) ∧
    MemLp (fun x => cutoffReciprocal β x - mo278928_r x) 2 volume := by
  have hd := hc.sub mo278928_r_cont
  refine ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_,
    mo278928_integrable_tail hd (fun x hx => mo278928_diff_tail β hβ hx),
    (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).2 ?_⟩
  · apply mo278928_integrable_tail (hc.norm.pow 2)
    intro x hx
    change ‖‖cutoffReciprocal β x‖ ^ 2‖ ≤ _
    rw [mo278928_cutoff_tail β hβ hx, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      ← inv_pow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  · apply mo278928_integrable_tail (hd.norm.pow 2)
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := mo278928_diff_tail β hβ hx
    have hb : (|x| ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      nlinarith [sq_nonneg (|x| - 1)]
    have hn : ‖cutoffReciprocal β x - mo278928_r x‖ ≤ 1 := h.trans hb
    exact (by nlinarith [norm_nonneg (cutoffReciprocal β x - mo278928_r x)] :
      ‖cutoffReciprocal β x - mo278928_r x‖ ^ 2 ≤ ‖cutoffReciprocal β x - mo278928_r x‖).trans h

noncomputable def mo278928_a : ℂ := -(2 * (Real.pi : ℂ))

noncomputable def mo278928_k : ℂ := mo278928_a * Complex.I

noncomputable def mo278928_q : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t => mo278928_k * Complex.exp (mo278928_a * t))

lemma mo278928_a_re : mo278928_a.re = -(2 * Real.pi) := by
  simp [mo278928_a, Complex.mul_re]

lemma mo278928_q_int : Integrable mo278928_q := by
  rw [mo278928_q, integrable_indicator_iff measurableSet_Ioi]
  have h := integrableOn_exp_mul_complex_Ioi (a := mo278928_a)
    (by rw [mo278928_a_re]; linarith [Real.pi_pos]) 0
  exact h.const_mul mo278928_k

lemma mo278928_q_bound (t : ℝ) : ‖mo278928_q t‖ ≤ ‖mo278928_k‖ := by
  by_cases ht : 0 < t
  · rw [mo278928_q, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), norm_mul, Complex.norm_exp]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mo278928_a_re]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) ht.le
  · rw [mo278928_q, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), norm_zero]
    exact norm_nonneg _

lemma mo278928_q_L2 : MemLp mo278928_q 2 volume := by
  have hm := mo278928_q_int.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  refine (mo278928_q_int.norm.const_mul ‖mo278928_k‖).mono' (hm.norm.pow 2) ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (mo278928_q_bound t) (norm_nonneg _)

lemma mo278928_inv_q : 𝓕⁻ mo278928_q = mo278928_r := by
  funext x
  let a : ℂ := mo278928_a + 2 * (Real.pi : ℂ) * Complex.I * x
  have ha : a.re < 0 := by
    simp [a, mo278928_a_re, Complex.mul_re, Complex.mul_im, Real.pi_pos]
  have hak : a = mo278928_k * ((x : ℂ) + Complex.I) * (-1) := by
    simp only [a, mo278928_k, mo278928_a]
    linear_combination -(2 * (Real.pi : ℂ)) * (Complex.I_sq)
  rw [Real.fourierInv_eq]
  calc
    _ = ∫ t in Ioi (0 : ℝ), mo278928_k * Complex.exp (a * t) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1
      funext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [mo278928_q, indicator_of_mem ht, indicator_of_mem ht]
        simp only [Real.inner_apply, Real.fourierChar_apply, Circle.smul_def]
        rw [smul_eq_mul, ← mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        dsimp only [a]
        ring
      · simp [mo278928_q, ht]
    _ = mo278928_r x := by
      rw [integral_const_mul, integral_exp_mul_complex_Ioi ha, hak]
      have hk : mo278928_k ≠ 0 := by
        simp [mo278928_k, mo278928_a, Real.pi_ne_zero, Complex.I_ne_zero]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mo278928_r]
      field_simp [hk, mo278928_denom x]

noncomputable def mo278928_K (s v w : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * (s * (v * w))) : ℂ) * Complex.I)

noncomputable def mo278928_F (s : ℝ) (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ v, mo278928_K s v w * f v

lemma mo278928_F_neg (f : ℝ → ℂ) : mo278928_F (-1) f = 𝓕 f := by
  funext w
  simp [mo278928_F, mo278928_K, Real.fourier_real_eq, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul]

lemma mo278928_F_pos (f : ℝ → ℂ) : mo278928_F 1 f = 𝓕⁻ f := by
  funext w
  simp [Real.fourierInv_eq, mo278928_F, mo278928_K, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul, mul_comm (↑w : ℂ)]

lemma mo278928_K_norm (s v w : ℝ) : ‖mo278928_K s v w‖ = 1 := by
  simp [mo278928_K, Complex.norm_exp, Complex.mul_re]

lemma mo278928_K_conj (s v w : ℝ) :
    (starRingEnd ℂ) (mo278928_K (-s) v w) = mo278928_K s w v := by
  rw [mo278928_K, mo278928_K, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma mo278928_pair (s : ℝ) {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, (starRingEnd ℂ) (g x) * mo278928_F s f x) =
      ∫ y, (starRingEnd ℂ) (mo278928_F (-s) g y) * f y := by
  let k := fun x y => (starRingEnd ℂ) (g x) * (mo278928_K s y x * f y)
  have hk : Integrable (Function.uncurry k) (volume.prod volume) := by
    refine (hg.norm.mul_prod hf.norm).mono' ?_ (ae_of_all _ ?_)
    · have hcont : Continuous (fun z : ℝ × ℝ => mo278928_K s z.2 z.1) := by
        unfold mo278928_K
        fun_prop
      exact ((Complex.continuous_conj.comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.comp_fst)).mul
          (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd))
    · intro z
      simp [Function.uncurry, k, mo278928_K_norm]
  calc
    _ = ∫ x, ∫ y, k x y := by
      simp only [k, mo278928_F, integral_const_mul]
    _ = ∫ y, ∫ x, k x y := integral_integral_swap hk
    _ = _ := by
      congr 1
      funext y
      rw [mo278928_F, ← integral_conj, ← integral_mul_const]
      congr 1
      funext x
      simp only [map_mul, mo278928_K_conj, k]
      ring

lemma mo278928_F_cont (s : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (mo278928_F s f) := by
  apply continuous_of_dominated (bound := fun v => ‖f v‖)
  · intro w
    have hc : Continuous (fun v => mo278928_K s v w) := by
      unfold mo278928_K
      fun_prop
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro w
    exact ae_of_all _ fun v => by simp [mo278928_K_norm]
  · exact hf.norm
  · exact ae_of_all _ fun v => by
      unfold mo278928_K
      fun_prop

lemma mo278928_Lp_agree
    (s : ℝ) (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ g : SchwartzMap ℝ ℂ,
      (U.symm (g.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume] mo278928_F (-s) g)
    (f : ℝ → ℂ) (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    (U (h₂.toLp f) : ℝ → ℂ) =ᵐ[volume] mo278928_F s f := by
  let F := h₂.toLp f
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (U F)).locallyIntegrable (by norm_num)) (mo278928_F_cont s hf).locallyIntegrable
  intro g hgd hgk
  let ψ : SchwartzMap ℝ ℂ := (hgk.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hgd)
  have hψ (x : ℝ) : ψ x = (g x : ℂ) := rfl
  have hp := U.inner_map_map (U.symm (ψ.toLp 2 volume)) F
  rw [U.apply_symm_apply, L2.inner_def, L2.inner_def] at hp
  calc
    _ = ∫ x, inner ℂ ((ψ.toLp 2 volume) x) ((U F) x) := by
      apply integral_congr_ae
      filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
      rw [hx, hψ, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul]
      ring
    _ = ∫ x, inner ℂ ((U.symm (ψ.toLp 2 volume)) x) (F x) := hp
    _ = ∫ x, (starRingEnd ℂ) (mo278928_F (-s) ψ x) * f x := by
      apply integral_congr_ae
      filter_upwards [hU ψ, h₂.coeFn_toLp] with x hx hy
      rw [RCLike.inner_apply, hx, hy, mul_comm]
    _ = ∫ x, (starRingEnd ℂ) (ψ x) * mo278928_F s f x :=
      (mo278928_pair s hf ψ.integrable).symm
    _ = _ := by
      congr 1
      funext x
      rw [hψ, Complex.conj_ofReal, Complex.real_smul]

lemma mo278928_Lp_forward (f : ℝ → ℂ) (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    ((𝓕 (h₂.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  rw [← mo278928_F_neg]
  apply mo278928_Lp_agree (-1) (Lp.fourierTransformₗᵢ ℝ ℂ) _ f hf h₂
  intro g
  change ((𝓕⁻ (g.toLp 2 volume) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourierInv_eq, neg_neg, mo278928_F_pos, ← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ g).coeFn_toLp 2 volume

lemma mo278928_Lp_inv (f : ℝ → ℂ) (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    ((𝓕⁻ (h₂.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  rw [← mo278928_F_pos]
  apply mo278928_Lp_agree 1 (Lp.fourierTransformₗᵢ ℝ ℂ).symm _ f hf h₂
  intro g
  change ((𝓕 (g.toLp 2 volume) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq, mo278928_F_neg, ← SchwartzMap.fourier_coe]
  exact (𝓕 g).coeFn_toLp 2 volume

lemma mo278928_fourier_bound (f : ℝ → ℂ) (x : ℝ) :
    ‖𝓕 f x‖ ≤ ∫ t, ‖f t‖ := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext t
  exact Circle.norm_smul _ _

theorem OMA.solution : type_of% @OMA.S_mo_278928.main := by
  classical
  intro β hβ hsupport
  rintro ⟨δ, hδ, hδβ⟩
  have hc := mo278928_cutoff_cont β hβ.continuous δ hδ hδβ
  obtain ⟨hb, hd₁, hd₂⟩ := mo278928_diff_bdd β hsupport hc
  let d : ℝ → ℂ := fun x => cutoffReciprocal β x - mo278928_r x
  let Q : Lp ℂ 2 (volume : Measure ℝ) := mo278928_q_L2.toLp mo278928_q
  have hQ : ((𝓕⁻ Q : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] mo278928_r := by
    rw [← mo278928_inv_q]
    exact mo278928_Lp_inv mo278928_q mo278928_q_int mo278928_q_L2
  have he : hb.toLp (cutoffReciprocal β) = hd₂.toLp d + 𝓕⁻ Q := by
    apply Lp.ext
    filter_upwards [hb.coeFn_toLp, hd₂.coeFn_toLp, hQ, Lp.coeFn_add (hd₂.toLp d) (𝓕⁻ Q)] with x hx hd hq hsum
    rw [hx, hsum, Pi.add_apply, hd, hq]
    change cutoffReciprocal β x = cutoffReciprocal β x - mo278928_r x + mo278928_r x
    abel
  refine ⟨hb, fun x => 𝓕 d x + mo278928_q x,
    2 * ((∫ t, ‖d t‖) + ‖mo278928_k‖), ?_, 1, by norm_num, ?_⟩
  · rw [he, FourierAdd.fourier_add, FourierInvPair.fourier_fourierInv_eq]
    have hD := mo278928_Lp_forward d hd₁ hd₂
    filter_upwards [Lp.coeFn_add (𝓕 (hd₂.toLp d)) Q, hD, mo278928_q_L2.coeFn_toLp] with x hsum hd hq
    change Q x = mo278928_q x at hq
    simpa only [Pi.add_apply, hd, hq] using hsum
  · intro T hT τ
    have hg (x : ℝ) : ‖𝓕 d x + mo278928_q x‖ ≤ (∫ t, ‖d t‖) + ‖mo278928_k‖ :=
      (norm_add_le _ _).trans (add_le_add (mo278928_fourier_bound d x) (mo278928_q_bound x))
    apply (norm_sub_le _ _).trans
    simpa only [two_mul] using (add_le_add (hg (T * (τ - 1 / 2) / (2 * Real.pi)))
      (hg (T * (τ + 1 / 2) / (2 * Real.pi))))
