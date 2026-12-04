import OMAStatements.S_mo_222716
open OMA.S_mo_222716

open Filter Set
open scoped Topology

private abbrev E := Fin 2 → ℝ
private abbrev S := SchwartzMap E ℂ

private abbrev so : WithTop ℕ∞ := (⊤ : ℕ∞)

private noncomputable def b : ContDiffBump (0 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

private noncomputable def B (y : ℝ) : ℝ := b y

private lemma Bs : ContDiff ℝ so B := b.contDiff (n := ⊤)

private lemma B_one {y : ℝ} (h : |y| ≤ 1/4) : B y = 1 :=
  b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, b] using h)

private lemma B_zero {y : ℝ} (h : 1/2 ≤ |y|) : B y = 0 :=
  b.zero_of_le_dist (by simpa [Real.dist_eq, b] using h)

private lemma Bder_zero {y : ℝ} (h : |y| < 1/4 ∨ 1/2 < |y|) : deriv B y = 0 := by
  rcases h with h | h
  · have hh : B =ᶠ[nhds y] fun _ => (1 : ℝ) := by
      filter_upwards [((continuous_abs.continuousAt : ContinuousAt (fun z : ℝ => |z|) y).eventually_lt continuousAt_const h)] with z hz
      exact B_one hz.le
    simpa using hh.deriv_eq
  · have hh : B =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [continuousAt_const.eventually_lt (continuous_abs.continuousAt : ContinuousAt (fun z : ℝ => |z|) y) h] with z hz
      exact B_zero hz.le
    simpa using hh.deriv_eq

private noncomputable def V (y : ℝ) : ℝ := 100 * (y ^ 2 - y ^ 4)
private noncomputable def W (y : ℝ) : ℝ := 100 * (2*y - 4*y^3)
private noncomputable def c : ℝ := 1

private lemma Vd (y : ℝ) : HasDerivAt V (W y) y := by
  have h : HasDerivAt (fun z : ℝ => z^2 - z^4)
      (2 * y^(2-1) * 1 - 4 * y^(4-1) * 1) y :=
    ((hasDerivAt_id y).pow 2).sub ((hasDerivAt_id y).pow 4)
  apply (h.const_mul 100).congr_deriv
  simp [W]

private lemma Vs : ContDiff ℝ so V := by unfold V; fun_prop

private lemma glue {x : ℝ} (h : 0 < x) : expNegInvGlue x = Real.exp (-1 / x) := by
  simp [expNegInvGlue, h.not_ge, one_div, neg_div]

private lemma cV {y : ℝ} (h : 1/4 ≤ |y|) (h' : |y| ≤ 1/2) : c < V y := by
  have hy : 1/16 ≤ y^2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1/4)]
  have hy' : y^2 ≤ 1/4 := by nlinarith [sq_abs y, mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ |y| + 1/2 by positivity)]
  have := mul_nonneg (show 0 ≤ y^2 by positivity) (show 0 ≤ 1/4-y^2 by linarith)
  unfold c V
  nlinarith

private noncomputable def H (p : ℝ × E) : ℝ :=
  B (p.2 0) * deriv B (p.2 1) * expNegInvGlue (p.2 0 / (V (p.2 1) - c)) *
    p.2 0 * expNegInvGlue (p.2 0 - p.1)

private lemma Hs : ContDiff ℝ so H := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hx : ContDiff ℝ so (fun p : ℝ × E => p.2 0) :=
    (contDiff_apply ℝ ℝ 0).comp contDiff_snd
  have hy : ContDiff ℝ so (fun p : ℝ × E => p.2 1) :=
    (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  by_cases hv : V (p.2 1) = c
  · have hb : |p.2 1| < 1/4 ∨ 1/2 < |p.2 1| := by
      by_contra! hh
      exact (ne_of_gt (cV hh.1 hh.2)) hv
    have hc : Continuous (fun p : ℝ × E => |p.2 1|) := continuous_abs.comp hy.continuous
    apply (contDiffAt_const : ContDiffAt ℝ so (fun _ : ℝ × E => (0 : ℝ)) p).congr_of_eventuallyEq
    rcases hb with hb | hb
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hb] with q hq
      simp [H, Bder_zero (Or.inl hq)]
    · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hb] with q hq
      simp [H, Bder_zero (Or.inr hq)]
  · have hd : ContDiff ℝ so (deriv B) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (so + 1) B by simpa [so, ← WithTop.coe_one, ← WithTop.coe_add] using Bs)).2.2
    have hden := ((Vs.comp hy).sub (contDiff_const (c := c))).contDiffAt (x := p)
    have hquot := hx.contDiffAt.div hden (sub_ne_zero.mpr hv)
    exact (((((Bs.comp hx).contDiffAt (x := p)).mul
      ((hd.comp hy).contDiffAt)).mul (expNegInvGlue.contDiff.contDiffAt.comp p hquot)).mul
      hx.contDiffAt).mul ((expNegInvGlue.contDiff.comp (hx.sub contDiff_fst)).contDiffAt)

private noncomputable def J (p : ℝ × E) : ℂ := H p
private lemma Js : ContDiff ℝ so J := Complex.ofRealCLM.contDiff.comp Hs

private lemma compact_of_zero {f : E → ℂ} (h : ∀ x, 1 < ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun hn => hx (h x hn)

private lemma coord_large {x : E} (h : 1 < ‖x‖) : 1 < |x 0| ∨ 1 < |x 1| := by
  by_contra! hh
  exact h.not_ge ((pi_norm_le_iff_of_nonneg zero_le_one).2 (by
    intro i
    fin_cases i
    · exact hh.1
    · exact hh.2))

private lemma Jzero (t : ℝ) (x : E) (h : 1 < ‖x‖) : J (t,x) = 0 := by
  rcases coord_large h with h | h
  · simp [J, H, B_zero (by linarith : 1/2 ≤ |x 0|)]
  · simp [J, H, Bder_zero (Or.inr (by linarith : 1/2 < |x 1|))]

private noncomputable def G (t : ℝ) : S :=
  (compact_of_zero (Jzero t)).toSchwartzMap (Js.comp (contDiff_const.prodMk contDiff_id))

private lemma Gapp (t : ℝ) (x : E) : G t x = J (t,x) := rfl

private lemma Gt : Tendsto G (𝓝 0) (𝓝 (G 0)) := by
  rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by intro x; simp [L])
  have hn : (n : WithTop ℕ∞) ≤ so := by exact WithTop.coe_le_coe.mpr le_top
  let D := iteratedFDeriv ℝ n J
  let K := Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hU := hK.uniformContinuousOn_of_continuous (Js.continuous_iteratedFDeriv hn).continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hU (ε/2) (by linarith)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro t ht
  change SchwartzMap.seminorm ℂ k n (G t - G 0) < ε
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity : 0 ≤ ε/2) ?_) (by linarith)
  intro x
  by_cases hx : ‖x‖ ≤ 1
  · have htx : (t,x) ∈ K := ⟨(lt_of_lt_of_le ht (min_le_left _ _)).le, by simpa using hx⟩
    have hzx : ((0:ℝ),x) ∈ K := ⟨by simp, by simpa using hx⟩
    have hD : ‖D (t,x) - D (0,x)‖ ≤ ε/2 := by
      apply le_of_lt
      rw [← dist_eq_norm]
      apply hu _ htx _ hzx
      simpa [Prod.dist_eq] using lt_of_lt_of_le ht (min_le_right _ _)
    have hform (s : ℝ) : iteratedFDeriv ℝ n (G s : E → ℂ) x =
        (D (s,x)).compContinuousLinearMap (fun _ => L) := by
      let F : ℝ × E → ℂ := fun z => J ((s,0) + z)
      have hF : ContDiff ℝ so F := Js.comp (contDiff_const.add contDiff_id)
      have h := L.iteratedFDeriv_comp_right hF x hn
      have he : F ∘ L = (G s : E → ℂ) := by
        funext z
        simp [F, L, Gapp]
      rw [he] at h
      simpa [F, L, D, iteratedFDeriv_comp_add_left] using h
    change ‖x‖^k * ‖iteratedFDeriv ℝ n ((G t : E → ℂ) - (G 0 : E → ℂ)) x‖ ≤ _
    rw [iteratedFDeriv_sub ((G t).smooth _ ) ((G 0).smooth _)]
    simp only [Pi.sub_apply, hform]
    have he : (D (t,x)).compContinuousLinearMap (fun _ => L) -
        (D (0,x)).compContinuousLinearMap (fun _ => L) =
        (D (t,x) - D (0,x)).compContinuousLinearMap (fun _ => L) := by ext m; rfl
    rw [he]
    have hprod : (∏ _ : Fin n, ‖L‖) ≤ 1 := by
      simpa using pow_le_one₀ (norm_nonneg L) hL (n := n)
    have hnorm := (D (t,x) - D (0,x)).norm_compContinuousLinearMap_le (fun _ => L)
    calc
      _ ≤ 1 * (ε/2) := mul_le_mul (pow_le_one₀ (norm_nonneg x) hx)
        (hnorm.trans (mul_le_of_le_one_right (norm_nonneg _) hprod) |>.trans hD)
        (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have hs : tsupport (⇑(G t - G 0)) ⊆ Metric.closedBall (0 : E) 1 := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro z hz
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun hh => hz (by simp [Gapp, Jzero _ _ hh])
    have hd : iteratedFDeriv ℝ n (⇑(G t - G 0)) x = 0 :=
      Classical.byContradiction fun hx' => hx (by
        have := hs (tsupport_iteratedFDeriv_subset n (subset_closure hx'))
        simpa using this)
    change ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(G t - G 0)) x‖ ≤ _
    rw [hd, norm_zero, mul_zero]
    positivity

private noncomputable def F (t a y : ℝ) : ℝ :=
  B a * expNegInvGlue (a-t) * (B y * Real.exp (-((V y-c)/a)))

private noncomputable def P (a y : ℝ) : E := ![a,y]

private lemma Ps (a y : ℝ) : HasDerivAt (P a) (Pi.single (1 : Fin 2) 1) y := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [P, Pi.single_apply] using (hasDerivAt_const y a)
  · have h := (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := y) |>.hasDerivAt
    change HasDerivAt (fun z : ℝ => z) 1 y
    exact h

private lemma Fd (t a y : ℝ) :
    HasDerivAt (F t a)
      (B a * expNegInvGlue (a-t) *
        (deriv B y * Real.exp (-((V y-c)/a)) +
        B y * (Real.exp (-((V y-c)/a)) * (-(W y/a))))) y :=
  (((Bs.differentiable (by simp [so])).differentiableAt.hasDerivAt).fun_mul
    ((((Vd y).sub_const c).div_const a).neg.exp)).const_mul _

private lemma Feq (t a y : ℝ) (ht : 0 ≤ t) :
    a * deriv (F t a) y + W y * F t a y = H (t,P a y) := by
  rw [(Fd t a y).deriv]
  by_cases ha : 0 < a
  · have he : a * (B a * expNegInvGlue (a-t) *
        (deriv B y * Real.exp (-((V y-c)/a)) +
        B y * (Real.exp (-((V y-c)/a)) * (-(W y/a))))) +
        W y * F t a y =
        B a * deriv B y * Real.exp (-((V y-c)/a)) * a * expNegInvGlue (a-t) := by
      unfold F
      field_simp
      <;> ring
    rw [he]
    change _ = B a * deriv B y * expNegInvGlue (a / (V y-c)) * a * expNegInvGlue (a-t)
    by_cases h : c < V y
    · rw [glue (div_pos ha (sub_pos.mpr h))]
      congr 2
      congr 1
      field_simp
    · have h' : |y| < 1/4 ∨ 1/2 < |y| := by
        by_contra! hh
        exact h (cV hh.1 hh.2)
      simp [Bder_zero h']
  · have hz := expNegInvGlue.zero_of_nonpos (show a-t ≤ 0 by linarith)
    simp [F,H,P,hz]

private lemma Fsmooth (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ so (fun x : E => F t (x 0) (x 1)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have ha := contDiff_apply ℝ ℝ (n := so) (0 : Fin 2)
  have hy := contDiff_apply ℝ ℝ (n := so) (1 : Fin 2)
  by_cases h : x 0 = 0
  · apply (contDiffAt_const : ContDiffAt ℝ so (fun _ : E => (0 : ℝ)) x).congr_of_eventuallyEq
    filter_upwards [ha.continuous.continuousAt.eventually_lt continuousAt_const (show x 0 < t by simpa [h])] with z hz
    simp [F, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz.le)]
  · exact (((Bs.comp ha).mul (expNegInvGlue.contDiff.comp (ha.sub contDiff_const))).contDiffAt).mul
      (((Bs.comp hy).contDiffAt).mul
      (((Vs.comp hy).sub contDiff_const).contDiffAt.div ha.contDiffAt h).neg.exp)

private noncomputable def Q (t : ℝ) (ht : 0 < t) : S :=
  (compact_of_zero (f := fun x => (F t (x 0) (x 1) : ℂ)) (by
    intro x h
    rcases coord_large h with h | h
    · simp [F, B_zero (by linarith : 1/2 ≤ |x 0|)]
    · simp [F, B_zero (by linarith : 1/2 ≤ |x 1|)])).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (Fsmooth t ht))

private lemma restrict_deriv (u : S) (a y : ℝ) :
    HasDerivAt (fun z => u (P a z))
      (fderiv ℝ u (P a y) (Pi.single (1 : Fin 2) 1)) y :=
  (((u.smooth 1).differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt y (Ps a y)

private lemma P_eta (x : E) : P (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

private noncomputable def op (u : S) (x : E) : ℂ :=
  (x 0 : ℂ) * fderiv ℝ u x (Pi.single (1 : Fin 2) 1) + (W (x 1) : ℂ) * u x

private lemma Qeq (t : ℝ) (ht : 0 < t) (x : E) : op (Q t ht) x = G t x := by
  nth_rw 1 2 [← P_eta x]
  have h := (restrict_deriv (Q t ht) (x 0) (x 1)).unique ((Fd t (x 0) (x 1)).ofReal_comp)
  change (x 0 : ℂ) * fderiv ℝ (Q t ht) (P (x 0) (x 1)) (Pi.single (1 : Fin 2) 1) +
    (W (x 1) : ℂ) * (F t (x 0) (x 1) : ℂ) = (H (t,P (x 0) (x 1)) : ℂ)
  rw [h, ← (Fd t (x 0) (x 1)).deriv]
  exact_mod_cast Feq t (x 0) (x 1) ht.le

private lemma uniqueness (u : S) (hu : ∀ x, op u x = G 0 x) (a : ℝ) (ha : 0 < a) :
    ∀ y, u (P a y) = (F 0 a y : ℂ) := by
  let v : ℝ → ℂ := fun y => u (P a y) - (F 0 a y : ℂ)
  let w : ℝ → ℂ := fun y => (Real.exp (V y/a) : ℂ) * v y
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hw (y : ℝ) : HasDerivAt w 0 y := by
    have hfd := (Fd 0 a y).deriv
    have hv := (restrict_deriv u a y).sub ((Fd 0 a y).ofReal_comp)
    rw [← hfd] at hv
    have h := (((Vd y).div_const a).exp.ofReal_comp).fun_mul hv
    apply h.congr_deriv
    have he := hu (P a y)
    change (a : ℂ) * fderiv ℝ u (P a y) (Pi.single (1 : Fin 2) 1) +
      (W y : ℂ) * u (P a y) = (H (0,P a y) : ℂ) at he
    have hf := congrArg (fun z : ℝ => (z : ℂ)) (Feq 0 a y le_rfl)
    change ((a * deriv (F 0 a) y + W y * F 0 a y : ℝ) : ℂ) = _ at hf
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul] at hf
    rw [← hf] at he
    have hdiff : fderiv ℝ u (P a y) (Pi.single (1 : Fin 2) 1) -
        ((deriv (F 0 a) y : ℝ) : ℂ) = -((W y : ℂ) * v y) / (a : ℂ) := by
      apply (eq_div_iff haC).2
      dsimp [v]
      linear_combination he
    simp only [Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_div, hdiff]
    change (Real.exp (V y/a) : ℂ) * ((W y : ℂ) / (a : ℂ)) * v y +
      (Real.exp (V y/a) : ℂ) * (-((W y : ℂ) * v y) / (a : ℂ)) = 0
    ring
  have hc (y : ℝ) : w y = w 0 := is_const_of_deriv_eq_zero
    (fun z => (hw z).differentiableAt) (fun z => (hw z).deriv) y 0
  have hz : w 0 = 0 := by
    by_contra hn
    obtain ⟨C,hC,hb⟩ := u.decay 1 0
    let y := C / ‖w 0‖ + 1
    have hm : 0 < ‖w 0‖ := norm_pos_iff.mpr hn
    have hy : 1 ≤ y := by dsimp [y]; linarith [div_nonneg hC.le hm.le]
    have hy' : 0 ≤ y := by linarith
    have hnorm : y ≤ ‖P a y‖ := by
      simpa [P, Real.norm_eq_abs, abs_of_nonneg hy'] using norm_le_pi_norm (P a y) (1 : Fin 2)
    have hV : V y ≤ 0 := by
      have hh : 0 ≤ y^2 - 1 := by nlinarith
      have hh' := mul_nonneg (sq_nonneg y) hh
      unfold V
      nlinarith
    have hF : F 0 a y = 0 := by simp [F, B_zero (by rw [abs_of_nonneg hy']; linarith : 1/2 ≤ |y|)]
    have hM : ‖w 0‖ ≤ ‖u (P a y)‖ := by
      rw [← hc y]
      change ‖(Real.exp (V y/a) : ℂ) * (u (P a y) - (F 0 a y : ℂ))‖ ≤ _
      rw [hF, Complex.ofReal_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hV ha.le))
    have hbound := (iteratedFDeriv ℝ 0 (⇑u) (P a y)).le_opNorm (fun i => Fin.elim0 i)
    simp only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hbound
    have hdec := hb (P a y)
    rw [pow_one] at hdec
    have hh := (mul_le_mul hnorm (hM.trans hbound) (norm_nonneg _) (norm_nonneg _)).trans hdec
    dsimp [y] at hh
    rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at hh
    linarith
  intro y
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp ((hc y).trans hz)).resolve_left (by
    exact_mod_cast (Real.exp_pos (V y/a)).ne')

private lemma F0 (a y : ℝ) (ha : 0 < a) :
    F 0 a y = B a * B y * Real.exp (-(V y/a)) := by
  rw [F, sub_zero, glue ha]
  calc
    _ = B a * B y * (Real.exp (-1/a) * Real.exp (-((V y-c)/a))) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      unfold c
      field_simp
      <;> ring

private lemma no_solution (u : S) (hu : ∀ x, op u x = G 0 x) : False := by
  let l := 𝓝[Set.Ioi (0 : ℝ)] 0
  have hp : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  have ht : ∀ᶠ t : ℝ in l, |t| < 1/4 :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num : |(0 : ℝ)| < 1/4)).filter_mono nhdsWithin_le_nhds
  have ht2 : ∀ᶠ t : ℝ in l, |t^2| < 1/4 := by
    filter_upwards [ht] with t h
    rw [abs_of_nonneg (sq_nonneg t)]
    nlinarith [sq_abs t, mul_nonneg (show 0 ≤ 1/4 - |t| by linarith) (show 0 ≤ 1/4 + |t| by positivity)]
  have cp : Continuous (fun t : ℝ => P t 0) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [P, continuous_const]
    exact continuous_id
  have cq : Continuous (fun t : ℝ => P (t^2) t) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [P]
    all_goals fun_prop
  have h₁ : Tendsto (fun t => u (P t 0)) l (𝓝 (u (P 0 0))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (u.continuous.comp cp).continuousAt
  have h₂ : Tendsto (fun t => u (P (t^2) t)) l (𝓝 (u (P 0 0))) := by
    have h := tendsto_nhdsWithin_of_tendsto_nhds (u.continuous.comp cq).continuousAt (s := Ioi (0:ℝ)) (a := 0)
    change Tendsto (fun t => u (P (t^2) t)) l (𝓝 (u (P ((0:ℝ)^2) 0))) at h
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using h
  have he₁ : (fun t => u (P t 0)) =ᶠ[l] (fun _ => (1 : ℂ)) := by
    filter_upwards [hp,ht] with t hpos hab
    rw [uniqueness u hu t hpos, F0 t 0 hpos, B_one hab.le, B_one (by norm_num : |(0 : ℝ)| ≤ 1/4)]
    norm_num [V]
  have he₂ : (fun t => u (P (t^2) t)) =ᶠ[l]
      (fun t => (Real.exp (-(100 * (1-t^2))) : ℂ)) := by
    filter_upwards [hp,ht,ht2] with t hpos hab hab2
    have hsq : 0 < t^2 := by positivity
    rw [uniqueness u hu _ hsq, F0 _ _ hsq, B_one hab2.le, B_one hab.le]
    simp only [one_mul]
    congr 2
    unfold V
    field_simp
  have hExp : Continuous (fun t : ℝ => (Real.exp (-(100 * (1-t^2))) : ℂ)) := by fun_prop
  have h₃ : Tendsto (fun t => (Real.exp (-(100 * (1-t^2))) : ℂ)) l
      (𝓝 (Real.exp (-100) : ℂ)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hExp.continuousAt (s := Ioi (0 : ℝ)) (a := 0)
  have : l.NeBot := nhdsGT_neBot _
  have hA := tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' he₁.symm)
  have hB := tendsto_nhds_unique h₂ (h₃.congr' he₂.symm)
  have hbad : (Real.exp (-100) : ℝ) = 1 := by exact_mod_cast hB.symm.trans hA
  have hh : Real.exp (-100) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact hh.ne hbad

private def dirs (j : Fin 2) : List (Fin 2) := if j = 0 then [1] else []

private noncomputable def poly (j : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  if j = 0 then MvPolynomial.X 0
  else MvPolynomial.C 100 * (MvPolynomial.C 2 * MvPolynomial.X 1 -
    MvPolynomial.C 4 * (MvPolynomial.X 1)^3)

private lemma op_eq (u : S) (x : E) :
    (∑ j : Fin 2, (poly j).eval (fun i => (x i : ℂ)) *
          iteratedFDeriv ℝ (dirs j).length u x
            (fun k => Pi.single ((dirs j).get k) 1)) = op u x := by
  rw [Fin.sum_univ_two]
  have h₁ : iteratedFDeriv ℝ (dirs (0 : Fin 2)).length u x
      (fun k => Pi.single ((dirs (0 : Fin 2)).get k) 1) =
      fderiv ℝ u x (Pi.single (1 : Fin 2) 1) := by
    change iteratedFDeriv ℝ 1 (⇑u) x
      (fun k : Fin 1 => Pi.single (([1] : List (Fin 2)).get k) 1) = _
    rw [iteratedFDeriv_one_apply]
    rfl
  have h₂ : iteratedFDeriv ℝ (dirs (1 : Fin 2)).length u x
      (fun k => Pi.single ((dirs (1 : Fin 2)).get k) 1) = u x := by
    have h := iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := (⇑u)) (x := x)
      (fun k : Fin 0 => Pi.single (([] : List (Fin 2)).get k) (1 : ℝ))
    exact h
  rw [h₁, h₂]
  simp [poly, op, W]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222716.main) := by
  intro h
  have hc := h 2 2 dirs poly
  have hg := hc.mem_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds Gt (s := Ioi (0 : ℝ))) (by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0)] with t ht
    exact ⟨Q t ht, fun x => (Qeq t ht x).symm.trans (op_eq _ _).symm⟩)
  obtain ⟨u, hu⟩ := hg
  exact no_solution u (fun x => (op_eq _ _).symm.trans (hu x).symm)
