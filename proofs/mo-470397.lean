import OMAStatements.S_mo_470397

open Set MeasureTheory OMA.S_mo_470397

open scoped BoundedContinuousFunction NNReal

namespace OMA_Helpers

private theorem primitive_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun b => ∫ u in a..b, f u) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem global_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : ℝ → F →L[ℝ] F) (hA : Continuous A) (x : F) :
    ∃ q : ℝ → F, q 0 = x ∧ ∀ t, HasDerivAt q (A t (q t)) t := by
  let k : ℝ → ℝ := fun t => 2 * ‖A t‖
  have hk : Continuous k := continuous_const.mul hA.norm
  let H : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, k u
  have hH (t : ℝ) : HasDerivAt H (k t) t := primitive_deriv hk 0 t
  let W : ℝ → ℝ := fun t => Real.exp (H t) + Real.exp (-H t)
  let V : ℝ → ℝ := fun t => Real.exp (H t) - Real.exp (-H t)
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun t => (hH t).continuousAt
  have hcW : Continuous W := (Real.continuous_exp.comp hcH).add (Real.continuous_exp.comp hcH.neg)
  have hW (t : ℝ) : 1 ≤ W t := by
    dsimp [W]
    have hp := Real.exp_pos (H t)
    have hm := Real.exp_pos (-H t)
    rcases le_total 0 (H t) with h | h
    · linarith [Real.one_le_exp h]
    · linarith [Real.one_le_exp (neg_nonneg.mpr h)]
  have hw (t : ℝ) : 0 < W t := lt_of_lt_of_le zero_lt_one (hW t)
  have hV (t : ℝ) : HasDerivAt V (W t * k t) t := by
    convert (hH t).exp.sub (hH t).neg.exp using 1 <;> try rfl
    change (Real.exp (H t) + Real.exp (-H t)) * k t =
      Real.exp (H t) * k t - Real.exp (-H t) * (-k t)
    ring
  have hV0 : V 0 = 0 := by simp [V, H]
  have hbound {f : ℝ → F} (hf : Continuous f) {D : ℝ} (hD : 0 ≤ D)
      (hb : ∀ t, ‖f t‖ ≤ D) (t : ℝ) :
      ‖∫ u in (0 : ℝ)..t, A u (W u • f u)‖ ≤ D / 2 * W t := by
    let j : ℝ → F := fun u => A u (W u • f u)
    have hj : Continuous j := hA.clm_apply (hcW.smul hf)
    have hcomp (a b : ℝ) (hab : a ≤ b) :
        ‖∫ u in a..b, j u‖ ≤ D / 2 * (V b - V a) := by
      have hc : Continuous (fun u => W u * k u) := hcW.mul hk
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hV u) (hc.intervalIntegrable a b)
      calc
        ‖∫ u in a..b, j u‖ ≤ ∫ u in a..b, ‖j u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ u in a..b, D / 2 * (W u * k u) := by
          apply intervalIntegral.integral_mono_on hab (hj.norm.intervalIntegrable a b)
            ((continuous_const.mul hc).intervalIntegrable a b)
          intro u _
          calc
            ‖j u‖ ≤ ‖A u‖ * ‖W u • f u‖ := (A u).le_opNorm _
            _ = ‖A u‖ * (W u * ‖f u‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw u)]
            _ ≤ ‖A u‖ * (W u * D) := by gcongr; exact hb u
            _ = D / 2 * (W u * k u) := by dsimp [k]; ring
        _ = D / 2 * (V b - V a) := by rw [intervalIntegral.integral_const_mul, he]
    change ‖∫ u in (0 : ℝ)..t, j u‖ ≤ _
    rcases le_total 0 t with ht | ht
    · refine (hcomp 0 t ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hV0, sub_zero]
      dsimp [V, W]
      linarith [Real.exp_pos (-H t)]
    · rw [intervalIntegral.integral_symm t 0, norm_neg]
      refine (hcomp t 0 ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hV0]
      dsimp [V, W]
      linarith [Real.exp_pos (H t)]
  let J (f : ℝ →ᵇ F) (t : ℝ) : F := ∫ u in (0 : ℝ)..t, A u (W u • f u)
  have hcj (f : ℝ →ᵇ F) : Continuous (fun u => A u (W u • f u)) :=
    hA.clm_apply (hcW.smul f.continuous)
  let P (f : ℝ →ᵇ F) (t : ℝ) : F := (W t)⁻¹ • (x + J f t)
  have hP (f : ℝ →ᵇ F) (t : ℝ) : ‖P f t‖ ≤ ‖x‖ + ‖f‖ / 2 := by
    rw [show ‖P f t‖ = (‖x + J f t‖ / W t) by
      dsimp only [P]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw t)), div_eq_inv_mul]]
    apply (div_le_iff₀ (hw t)).2
    calc
      ‖x + J f t‖ ≤ ‖x‖ + ‖J f t‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖f‖ / 2 * W t :=
        add_le_add_right (hbound f.continuous (norm_nonneg _) (fun u => f.norm_coe_le_norm u) t) _
      _ ≤ (‖x‖ + ‖f‖ / 2) * W t := by
        rw [add_mul]
        exact add_le_add_left (le_mul_of_one_le_right (norm_nonneg _) (hW t)) _
  let T (f : ℝ →ᵇ F) : ℝ →ᵇ F := BoundedContinuousFunction.mkOfBound
    ⟨P f, (hcW.inv₀ (fun t => (hw t).ne')).smul
      (continuous_const.add (intervalIntegral.continuous_primitive (hcj f).intervalIntegrable 0))⟩
    _ (BoundedContinuousFunction.dist_le_two_norm' (hP f))
  have hT : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    apply (BoundedContinuousFunction.dist_le (by positivity)).2
    intro t
    change dist (P f t) (P g t) ≤ _
    have hJ : J f t - J g t = J (f - g) t := by
      dsimp only [J]
      rw [← intervalIntegral.integral_sub
        ((hcj f).intervalIntegrable 0 t) ((hcj g).intervalIntegrable 0 t)]
      apply intervalIntegral.integral_congr
      intro u _
      simp [BoundedContinuousFunction.sub_apply, smul_sub, map_sub]
    rw [dist_eq_norm, show P f t - P g t = (W t)⁻¹ • J (f - g) t by
      dsimp only [P]; rw [← smul_sub, add_sub_add_left_eq_sub, hJ]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw t)), ← div_eq_inv_mul]
    apply (div_le_iff₀ (hw t)).2
    simpa [J, dist_eq_norm, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hbound (f - g).continuous (norm_nonneg _) (fun u => (f - g).norm_coe_le_norm u) t
  let f := hT.fixedPoint T
  have hf : T f = f := hT.fixedPoint_isFixedPt
  let q : ℝ → F := fun t => W t • f t
  have hq (t : ℝ) : q t = x + J f t := by
    have e : P f t = f t := congrArg (fun g : ℝ →ᵇ F => g t) hf
    dsimp only [P] at e
    dsimp only [q]
    rw [← e, smul_smul, mul_inv_cancel₀ (hw t).ne', one_smul]
  refine ⟨q, by simp [hq, J], fun t => ?_⟩
  have he : q = fun t => x + J f t := funext hq
  have hd := (primitive_deriv (hcj f) 0 t).const_add x
  rwa [← he] at hd

private theorem norm_sub_initial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖f t - f 0‖ ≤ C := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (_ : u ∈ Icc (0 : ℝ) 1) => (hd u).hasDerivWithinAt)
    (fun u hu => hb u ⟨hu.1, hu.2.le⟩) t ht
  exact h.trans (by simpa only [sub_zero, mul_one] using mul_le_mul_of_nonneg_left ht.2 hC)

private theorem transport_error {n : ℕ} {Q A F B : ℝ → End n} {s L D : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hs : L * |s| ≤ 1 / 2)
    (hq0 : Q 0 = ContinuousLinearMap.id ℝ (E n)) (hf0 : F 0 = 0)
    (hq : ∀ t, HasDerivAt Q ((Q t).comp (A t)) t)
    (hf : ∀ t, HasDerivAt F (B t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ L * |s|)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t - s • B t‖ ≤ D * |s|^2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Q t - (ContinuousLinearMap.id ℝ (E n) + s • F t)‖ ≤ (2 * L^2 + D) * |s|^2 := by
  let I := ContinuousLinearMap.id ℝ (E n)
  have hc : Continuous Q := continuous_iff_continuousAt.mpr fun u => (hq u).continuousAt
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hc.norm.continuousOn
  have hm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖Q u‖ ≤ ‖Q v‖ := hmax hu
  have hqv : ‖Q v - Q 0‖ ≤ ‖Q v‖ * (L * |s|) := by
    refine norm_sub_initial (by positivity) hq (fun u hu => ?_) hv
    exact ((Q u).opNorm_comp_le (A u)).trans
      (mul_le_mul (hm u hu) (ha u hu) (norm_nonneg _) (norm_nonneg _))
  have hi : ‖Q 0‖ ≤ 1 := hq0 ▸ ContinuousLinearMap.norm_id_le
  have hq2 : ‖Q v‖ ≤ 2 := by
    have e : ‖Q v‖ ≤ ‖Q v - Q 0‖ + ‖Q 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Q v - Q 0) (Q 0)
    have h := mul_le_mul_of_nonneg_left hs (norm_nonneg (Q v))
    linarith
  have hqi (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖Q u - I‖ ≤ 2 * L * |s| := by
    change ‖Q u - ContinuousLinearMap.id ℝ (E n)‖ ≤ _
    rw [← hq0]
    refine norm_sub_initial (by positivity) hq (fun w hw => ?_) hu
    calc
      ‖(Q w).comp (A w)‖ ≤ ‖Q w‖ * ‖A w‖ := (Q w).opNorm_comp_le _
      _ ≤ 2 * (L * |s|) :=
        mul_le_mul ((hm w hw).trans hq2) (ha w hw) (norm_nonneg _) (by norm_num)
      _ = 2 * L * |s| := by ring
  let R : ℝ → End n := fun u => Q u - (I + s • F u)
  have hr0 : R 0 = 0 := by
    change Q 0 - (I + s • F 0) = 0
    have ez : s • (0 : End n) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp
    rw [hf0, ez, add_zero, hq0]
    exact sub_self _
  have hr (u : ℝ) : HasDerivAt R (((Q u - I).comp (A u)) + (A u - s • B u)) u := by
    have e : ((Q u - I).comp (A u)) + (A u - s • B u) =
        (Q u).comp (A u) - s • B u := by
      rw [ContinuousLinearMap.sub_comp]
      simp only [I, ContinuousLinearMap.id_comp]
      abel
    rw [e]
    exact (hq u).sub ((hf u).const_smul s |>.const_add I)
  have hb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖(Q u - I).comp (A u) + (A u - s • B u)‖ ≤ (2 * L^2 + D) * |s|^2 := by
    calc
      _ ≤ ‖(Q u - I).comp (A u)‖ + ‖A u - s • B u‖ := norm_add_le _ _
      _ ≤ (2 * L * |s|) * (L * |s|) + D * |s|^2 :=
        add_le_add (((Q u - I).opNorm_comp_le _).trans
          (mul_le_mul (hqi u hu) (ha u hu) (norm_nonneg _) (by positivity))) (he u hu)
      _ = _ := by ring
  simpa only [hr0, sub_zero, R, I] using
    norm_sub_initial (by positivity) hr hb ht

private theorem model_integral {n : ℕ} (Γ : Connection n) (p : E n) (γ : ℝ → E n)
    (hc : Continuous γ) (hd : Continuous (deriv γ))
    (hγ : ∀ t, HasDerivAt γ (deriv γ t) t) (h0 : γ 0 = 0) (h1 : γ 1 = 0) (s : ℝ) :
    (∫ t in (0 : ℝ)..1, (ContinuousLinearMap.id ℝ (E n) + s • Γ p (γ t)) (s • deriv γ t)) =
      (s^2/2) • (∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t)) := by
  let G := Γ p
  let a : ℝ → E n := fun t => G (γ t) (deriv γ t)
  let b : ℝ → E n := fun t => G (deriv γ t) (γ t)
  have hcG : Continuous (fun t => G (γ t)) := G.continuous.comp hc
  have ha : Continuous a := hcG.clm_apply hd
  have hb : Continuous b := (G.continuous.comp hd).clm_apply hc
  have hsum : (∫ t in (0 : ℝ)..1, b t + a t) = 0 := by
    have H (t : ℝ) :
        HasDerivAt (fun u => G (γ u) (γ u)) (b t + a t) t :=
      (G.hasFDerivAt.comp_hasDerivAt t (hγ t)).clm_apply (hγ t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
      ((hb.add ha).intervalIntegrable 0 1), h0, h1, sub_self]
  have hneg : (∫ t in (0 : ℝ)..1, b t) = -(∫ t in (0 : ℝ)..1, a t) := by
    rw [intervalIntegral.integral_add (hb.intervalIntegrable 0 1)
      (ha.intervalIntegrable 0 1)] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hvel : (∫ t in (0 : ℝ)..1, deriv γ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ t)
      (hd.intervalIntegrable 0 1), h0, h1, sub_zero]
  have hmodel (t : ℝ) :
      (ContinuousLinearMap.id ℝ (E n) + s • Γ p (γ t)) (s • deriv γ t) =
        s • deriv γ t + s^2 • a t := by
    simp only [add_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_smul, smul_add, smul_smul, pow_two, a, G]
  simp only [hmodel]
  have hcd : Continuous (fun t => s • deriv γ t) := hd.const_smul s
  have hca : Continuous (fun t => s^2 • a t) := ha.const_smul (s^2)
  rw [intervalIntegral.integral_add (hcd.intervalIntegrable 0 1)
      (hca.intervalIntegrable 0 1),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, hvel, smul_zero, zero_add]
  change s^2 • (∫ t in (0 : ℝ)..1, a t) =
    (s^2/2) • (∫ t in (0 : ℝ)..1, a t - b t)
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable 0 1) (hb.intervalIntegrable 0 1),
    hneg]
  module

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_470397.main := by
  intro n Γ p γ hΓ hγ h0 h1
  have hc : Continuous γ := hγ.continuous
  have hd : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hγ' (t : ℝ) : HasDerivAt γ (deriv γ t) t :=
    (hγ.differentiable (by norm_num) t).hasDerivAt
  let I := ContinuousLinearMap.id ℝ (E n)
  let A (s t : ℝ) : End n := Γ (p + s • γ t) (s • deriv γ t)
  have hcA (s : ℝ) : Continuous (A s) :=
    (hΓ.continuous.comp ((hc.const_smul s).const_add p)).clm_apply
      (hd.const_smul s)
  constructor
  · intro s
    let comp := (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).flip
    exact global_linear (fun t => comp (A s t)) (comp.continuous.comp (hcA s)) I
  let G := Γ p
  let F : ℝ → End n := fun t => G (γ t)
  let B : ℝ → End n := fun t => G (deriv γ t)
  have hF (t : ℝ) : HasDerivAt F (B t) t := G.hasFDerivAt.comp_hasDerivAt t (hγ' t)
  have hF0 : F 0 = 0 := by simp [F, h0]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hc.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hd.continuousOn
  let M := max 1 (max M₁ M₂)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hγM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖γ t‖ ≤ M :=
    (hM₁ t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv γ t‖ ≤ M :=
    (hM₂ t ht).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨K, U, hU, hK⟩ := hΓ.contDiffAt (x := p) |>.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hp : p ∈ U := mem_of_mem_nhds hU
  let D : ℝ := K * M^2
  let L : ℝ := ‖G‖ * M + D + 1
  have hD : 0 ≤ D := by positivity
  have hL : 0 < L := by positivity
  let δ : ℝ := min (ε / M) (min 1 (1 / (2 * L)))
  refine ⟨(2 * L^2 + D) * M, δ, by positivity, ?_, ?_⟩
  · exact lt_min (div_pos hε hM) (lt_min zero_lt_one (by positivity))
  intro s Q hs hQ
  have hsε : |s| < ε / M := hs.trans_le (min_le_left _ _)
  have hs1 : |s| ≤ 1 := hs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsL : L * |s| ≤ 1 / 2 := by
    have e : |s| ≤ 1 / (2 * L) :=
      hs.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp e
    linarith
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖A s t - s • B t‖ ≤ D * |s|^2 := by
    have hdist : ‖(p + s • γ t) - p‖ = |s| * ‖γ t‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hpos : p + s • γ t ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, hdist]
      exact (mul_le_mul_of_nonneg_left (hγM t ht) (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ hM).mp hsε)
    have hG : ‖Γ (p + s • γ t) - Γ p‖ ≤ (K : ℝ) * (|s| * M) := by
      have hh := hK.dist_le_mul _ hpos _ hp
      rw [dist_eq_norm, dist_eq_norm, hdist] at hh
      exact hh.trans (by gcongr; exact hγM t ht)
    have e : A s t - s • B t = (Γ (p + s • γ t) - Γ p) (s • deriv γ t) := by
      simp [A, B, G, map_smul, smul_sub]
    rw [e]
    calc
      _ ≤ ‖Γ (p + s • γ t) - Γ p‖ * ‖s • deriv γ t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((K : ℝ) * (|s| * M)) * (|s| * M) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hG (mul_le_mul_of_nonneg_left (hdM t ht) (abs_nonneg _))
          (by positivity) (by positivity)
      _ = _ := by dsimp [D]; ring
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖A s t‖ ≤ L * |s| := by
    have hB : ‖B t‖ ≤ ‖G‖ * M :=
      (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdM t ht) (norm_nonneg _))
    calc
      ‖A s t‖ ≤ ‖A s t - s • B t‖ + ‖s • B t‖ := by
        simpa only [sub_add_cancel] using norm_add_le (A s t - s • B t) (s • B t)
      _ ≤ D * |s|^2 + |s| * (‖G‖ * M) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (he t ht) (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
      _ ≤ L * |s| := by
        have hsq : |s|^2 ≤ |s| := by nlinarith [mul_nonneg (abs_nonneg s) (sub_nonneg.mpr hs1)]
        have hh := mul_le_mul_of_nonneg_left hsq hD
        dsimp only [L]
        nlinarith [abs_nonneg s]
  let R : ℝ → End n := fun t => Q t - (I + s • F t)
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖R t‖ ≤ (2 * L^2 + D) * |s|^2 :=
    transport_error hL.le hD hsL hQ.1 hF0 hQ.2 hF ha he ht
  have hcQ : Continuous Q := continuous_iff_continuousAt.mpr fun t => (hQ.2 t).continuousAt
  have hcF : Continuous F := G.continuous.comp hc
  have hvel : Continuous (fun t => s • deriv γ t) := hd.const_smul s
  have hmod : Continuous (fun t => I + s • F t) :=
    (hcF.const_smul s).const_add I
  have hsub :
      development γ s Q - (s^2/2) • (∫ t in (0 : ℝ)..1, torsion Γ p (γ t) (deriv γ t)) =
        ∫ t in (0 : ℝ)..1, R t (s • deriv γ t) := by
    rw [← model_integral Γ p γ hc hd hγ' h0 h1 s]
    change (∫ t in (0 : ℝ)..1, Q t (s • deriv γ t)) -
      (∫ t in (0 : ℝ)..1, (I + s • F t) (s • deriv γ t)) = _
    rw [← intervalIntegral.integral_sub ((hcQ.clm_apply hvel).intervalIntegrable 0 1)
      ((hmod.clm_apply hvel).intervalIntegrable 0 1)]
    rfl
  rw [hsub]
  have hpoint (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖R t (s • deriv γ t)‖ ≤ ((2 * L^2 + D) * M) * |s|^3 := by
    rw [uIoc_of_le zero_le_one] at ht
    have ht' := Ioc_subset_Icc_self ht
    calc
      _ ≤ ‖R t‖ * ‖s • deriv γ t‖ := (R t).le_opNorm _
      _ ≤ ((2 * L^2 + D) * |s|^2) * (|s| * M) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hR t ht') (mul_le_mul_of_nonneg_left (hdM t ht') (abs_nonneg _))
          (by positivity) (by positivity)
      _ = _ := by ring
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hpoint
