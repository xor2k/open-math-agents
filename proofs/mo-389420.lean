import OMAStatements.S_mo_389420

open OMA.S_mo_389420
open scoped SchwartzMap ContDiff Real FourierTransform Topology
open Set Filter MeasureTheory SchwartzMap FourierTransform Laplacian LineDeriv

namespace RP389420

abbrev E := EuclideanSpace ℝ (Fin 1)

noncomputable def e : E ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (by positivity)]

lemma e_apply (x : E) : e x = x 0 := rfl

lemma inv_growth {f : E → ℝ} (hf : f.HasTemperateGrowth) (hb : ∀ x, 1 ≤ f x) :
    (fun x => (f x)⁻¹).HasTemperateGrowth := by
  let s := Ioi (1 / 2 : ℝ)
  have hs : range f ⊆ s := by
    rintro _ ⟨x, rfl⟩
    exact lt_of_lt_of_le (by norm_num) (hb x)
  have hd : UniqueDiffOn ℝ s := isOpen_Ioi.uniqueDiffOn
  have hh (y : ℝ) (hy : y ∈ s) : 0 < y := lt_trans (by norm_num) hy
  have hc : ContDiffOn ℝ ∞ (fun y : ℝ => y ^ (-1 : ℝ)) s :=
    contDiffOn_fun_id.rpow_const_of_ne fun y hy => (hh y hy).ne'
  simp_rw [← Real.rpow_neg_one]
  refine Function.HasTemperateGrowth.comp' hs hd hc (fun N => ?_) hf
  let B (n : ℕ) := ‖Polynomial.eval (-1 : ℝ) (descPochhammer ℝ n)‖ *
    (1 / 2 : ℝ) ^ (-1 - (n : ℝ))
  refine ⟨0, ∑ n ∈ Finset.range (N + 1), B n,
    Finset.sum_nonneg (fun n _ => by dsimp [B]; positivity), fun n hn y hy => ?_⟩
  have hcy : ContDiffAt ℝ n (fun y : ℝ => y ^ (-1 : ℝ)) y :=
    Real.contDiffAt_rpow_const (Or.inl (hh y hy).ne')
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hd hcy hy, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul, pow_zero, mul_one]
  refine le_trans ?_ (Finset.single_le_sum (f := B) (fun n _ => by dsimp [B]; positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  unfold B
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hh y hy).le _),
    show (-1 - (n : ℝ)) = -((n : ℝ) + 1) by ring, Real.rpow_neg (hh y hy).le,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  gcongr
  exact hy.le

lemma inv_res (u : 𝓢(E, ℂ)) : resolvent 1 (u - Δ u) = u := by
  let q : E → ℝ := fun x => (1 + 4 * π ^ 2 * ‖x‖ ^ 2)⁻¹
  have hn : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  have hq : q.HasTemperateGrowth := by
    apply inv_growth (by fun_prop)
    intro x
    change 1 ≤ 1 + 4 * π ^ 2 * ‖x‖ ^ 2
    linarith [show 0 ≤ 4 * π ^ 2 * ‖x‖ ^ 2 by positivity]
  have hsub : 𝓕 (u - Δ u) = 𝓕 u - 𝓕 (Δ u) :=
    (fourierCLM ℝ 𝓢(E, ℂ)).map_sub _ _
  apply (fourierEquiv ℝ 𝓢(E, ℂ)).injective
  ext x
  change (𝓕 (fourierMultiplierCLM ℂ q (u - Δ u))) x = (𝓕 u) x
  rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    smulLeftCLM_apply_apply hq, hsub, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    fourier_smul, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  simp only [sub_apply, smul_apply, smulLeftCLM_apply_apply hn]
  have hden : 1 + 4 * π ^ 2 * ‖x‖ ^ 2 ≠ 0 := by positivity
  calc
    _ = (q x * (1 - (-(2 * π) ^ 2) * ‖x‖ ^ 2)) • (𝓕 u) x := by module
    _ = _ := by
      have hh : q x * (1 - (-(2 * π) ^ 2) * ‖x‖ ^ 2) = 1 := by
        dsimp [q]
        field_simp
        <;> ring
      rw [hh, one_smul]

noncomputable def lift (u : 𝓢(ℝ, ℝ)) : 𝓢(E, ℂ) :=
  compCLMOfContinuousLinearEquiv ℝ e.toContinuousLinearEquiv (u.postcompCLM Complex.ofRealCLM)

lemma lift_apply (u : 𝓢(ℝ, ℝ)) (x : E) : lift u x = (u (e x) : ℂ) := rfl

noncomputable def D := derivCLM ℝ ℝ

lemma lift_lap (u : 𝓢(ℝ, ℝ)) : Δ (lift u) = lift (D (D u)) := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 1) ℝ), Fin.sum_univ_one]
  unfold lift
  rw [lineDerivOp_compCLMOfContinuousLinearEquiv, lineDerivOp_compCLMOfContinuousLinearEquiv]
  congr 1
  have h : e (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 1 := by
    simp [e_apply, EuclideanSpace.basisFun_apply]
  change e.toContinuousLinearEquiv _ = 1 at h
  rw [h]
  have hd (w : 𝓢(ℝ, ℝ)) :
      ∂_{(1 : ℝ)} (w.postcompCLM Complex.ofRealCLM) = (D w).postcompCLM Complex.ofRealCLM := by
    ext x
    rw [lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (w.hasDerivAt x)).deriv
  rw [hd, hd]


noncomputable def uFun (x : ℝ) := Real.exp x * (1 - Real.smoothTransition (x - 1))

lemma uFun_smooth : ContDiff ℝ ∞ uFun := by unfold uFun; fun_prop

lemma uFun_left {x : ℝ} (hx : x ≤ 1) : uFun x = Real.exp x := by
  simp [uFun, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

lemma uFun_right {x : ℝ} (hx : 2 ≤ x) : uFun x = 0 := by
  simp [uFun, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1)]

lemma iter_exp (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih]; exact Real.deriv_exp

lemma iter_u_left (n : ℕ) {x : ℝ} (hx : x < 1) :
    iteratedDeriv n uFun x = Real.exp x := by
  have he : uFun =ᶠ[𝓝 x] Real.exp := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact uFun_left (le_of_lt hy)
  rw [he.iteratedDeriv_eq n, iter_exp]

lemma iter_u_right (n : ℕ) {x : ℝ} (hx : 2 < x) :
    iteratedDeriv n uFun x = 0 := by
  have he : uFun =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact uFun_right (le_of_lt hy)
  rw [he.iteratedDeriv_eq n]
  simp

noncomputable def U : 𝓢(ℝ, ℝ) where
  toFun := uFun
  smooth' := uFun_smooth
  decay' k n := by
    have hc : Continuous (fun x : ℝ => ‖x‖ ^ k * ‖iteratedDeriv n uFun x‖) :=
      (continuous_norm.pow _).mul ((uFun_smooth.continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).norm)
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 3)).image hc).bddAbove
    refine ⟨max C (k.factorial : ℝ), fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rcases lt_or_ge x 0 with hx | hx
    · rw [iter_u_left n (by linarith : x < 1), Real.norm_eq_abs, abs_of_neg hx,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have he : Real.exp x = (Real.exp (-x))⁻¹ := by rw [← Real.exp_neg, neg_neg]
      rw [he]
      apply le_trans _ (le_max_right _ _)
      have h := Real.pow_div_factorial_le_exp (-x) (by linarith) k
      have hp : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      simpa only [mul_comm] using (div_le_iff₀ hp).mp h
    · rcases le_or_gt x 3 with hx' | hx'
      · exact le_trans (hC ⟨x, ⟨hx, hx'⟩, rfl⟩) (le_max_left _ _)
      · rw [iter_u_right n (by linarith : 2 < x), norm_zero, mul_zero]
        exact (by positivity : 0 ≤ (k.factorial : ℝ)).trans (le_max_right _ _)

noncomputable def vFun (x : ℝ) :=
  Real.smoothTransition (x - 1) * Real.smoothTransition (3 - x)

lemma vFun_smooth : ContDiff ℝ ∞ vFun := by unfold vFun; fun_prop

lemma vFun_zero {x : ℝ} (hx : x < 1 ∨ 3 < x) : vFun x = 0 := by
  rcases hx with hx | hx
  · simp [vFun, Real.smoothTransition.zero_of_nonpos (by linarith : x - 1 ≤ 0)]
  · simp [vFun, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - x ≤ 0)]

lemma compact_of_vanish {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {K : Set X} (hK : IsClosed K) (hc : IsCompact K) (h : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ K := by
  have hs : tsupport f ⊆ K := closure_minimal (fun x hx => by
    by_contra hn
    exact hx (h x hn)) hK
  exact ⟨hc.of_isClosed_subset isClosed_closure hs, hs⟩

lemma vFun_compact : HasCompactSupport vFun :=
  (compact_of_vanish (K := Icc 1 3) isClosed_Icc isCompact_Icc
    (fun x hx => vFun_zero (by by_cases h : x < 1; exact Or.inl h; exact Or.inr (lt_of_not_ge (fun h' => hx ⟨le_of_not_gt h, h'⟩))))).1

noncomputable def V : 𝓢(ℝ, ℝ) := vFun_compact.toSchwartzMap vFun_smooth

lemma iter_v_zero (n : ℕ) {x : ℝ} (hx : x < 1 ∨ 3 < x) :
    iteratedDeriv n vFun x = 0 := by
  have he : vFun =ᶠ[𝓝 x] (fun _ => 0) := by
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with y hy
      exact vFun_zero (Or.inl hy)
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact vFun_zero (Or.inr hy)
  rw [he.iteratedDeriv_eq n]
  simp

noncomputable def P (u : 𝓢(ℝ, ℝ)) := u - D (D u)

lemma p_apply (u : 𝓢(ℝ, ℝ)) (x : ℝ) :
    P u x = u x - iteratedDeriv 2 u x := by
  change u x - deriv (deriv (u : ℝ → ℝ)) x = _
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma pU_zero {x : ℝ} (hx : x < 1 ∨ 3 < x) : P U x = 0 := by
  rw [p_apply]
  change uFun x - iteratedDeriv 2 uFun x = 0
  rcases hx with hx | hx
  · rw [uFun_left hx.le, iter_u_left 2 hx, sub_self]
  · have hy : 2 < x := by linarith
    rw [uFun_right hy.le, iter_u_right 2 hy, sub_self]

lemma pV_zero {x : ℝ} (hx : x < 1 ∨ 3 < x) : P V x = 0 := by
  rw [p_apply]
  change vFun x - iteratedDeriv 2 vFun x = 0
  rw [vFun_zero hx, iter_v_zero 2 hx, sub_self]

noncomputable def A (x : ℝ) := Real.exp (-x) * (1 + x)

noncomputable def Ap (x : ℝ) := -x * Real.exp (-x)

lemma A_deriv (x : ℝ) : HasDerivAt A (Ap x) x := by
  have he := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have h := he.mul ((hasDerivAt_id x).const_add 1)
  rw [show Ap x = Real.exp (-x) * (-1) * (1 + x) + Real.exp (-x) * 1 by
    unfold Ap
    ring]
  exact h

lemma Ap_deriv (x : ℝ) : HasDerivAt Ap ((x - 1) * Real.exp (-x)) x := by
  have he := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have h := (hasDerivAt_id x).neg.mul he
  rw [show (x - 1) * Real.exp (-x) =
    (-1) * Real.exp (-x) + (-x) * (Real.exp (-x) * (-1)) by ring]
  exact h

lemma vD_zero {x : ℝ} (hx : x < 1 ∨ 3 < x) : D V x = 0 := by
  have h := iter_v_zero 1 hx
  rwa [iteratedDeriv_one] at h

lemma vDD_zero {x : ℝ} (hx : x < 1 ∨ 3 < x) : D (D V) x = 0 := by
  have h := iter_v_zero 2 hx
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

lemma weighted_pos : 0 < ∫ x, A x * P V x := by
  let G (x : ℝ) := 2 * Real.exp (-x) * V x
  let H (x : ℝ) := A x * D V x - Ap x * V x
  let J (x : ℝ) := A x * D (D V) x - (x - 1) * Real.exp (-x) * V x
  have ac : Continuous A := by unfold A; fun_prop
  have apc : Continuous Ap := by unfold Ap; fun_prop
  have gc : Continuous G := by dsimp [G]; fun_prop
  have hc : Continuous H :=
    (ac.mul (D V).continuous).sub (apc.mul V.continuous)
  have jc : Continuous J := by
    dsimp [J]
    fun_prop
  have outside (x : ℝ) (hx : x ∉ Icc (1 : ℝ) 3) : x < 1 ∨ 3 < x := by
    by_cases h : x < 1
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge (fun h' => hx ⟨le_of_not_gt h, h'⟩))
  have gi : Integrable G := gc.integrable_of_hasCompactSupport
    (compact_of_vanish (K := Icc (1 : ℝ) 3) isClosed_Icc isCompact_Icc
      (fun x hx => by simp [G, show V x = 0 from vFun_zero (outside x hx)])).1
  have hi : Integrable H := hc.integrable_of_hasCompactSupport
    (compact_of_vanish (K := Icc (1 : ℝ) 3) isClosed_Icc isCompact_Icc
      (fun x hx => by simp [H, vD_zero (outside x hx),
        show V x = 0 from vFun_zero (outside x hx)])).1
  have ji : Integrable J := jc.integrable_of_hasCompactSupport
    (compact_of_vanish (K := Icc (1 : ℝ) 3) isClosed_Icc isCompact_Icc
      (fun x hx => by simp [J, vDD_zero (outside x hx),
        show V x = 0 from vFun_zero (outside x hx)])).1
  have hH (x : ℝ) : HasDerivAt H (J x) x := by
    have hh := ((A_deriv x).mul ((D V).hasDerivAt x)).sub
      ((Ap_deriv x).mul (V.hasDerivAt x))
    change HasDerivAt H _ x at hh
    convert hh using 1
    change _ = Ap x * D V x + A x * D (D V) x -
      ((x - 1) * Real.exp (-x) * V x + Ap x * D V x)
    dsimp [J]
    ring
  have hj : ∫ x, J x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hH ji hi
  have hp : 0 < ∫ x, G x := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := 2) gc gi
    · intro x
      exact mul_nonneg (by positivity) (mul_nonneg
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    · change 2 * Real.exp (-2) * vFun 2 ≠ 0
      norm_num [vFun, Real.smoothTransition.one, Real.exp_ne_zero]
  have heq : (fun x => A x * P V x) = fun x => G x - J x := by
    funext x
    change A x * (V x - D (D V) x) = _
    dsimp [A, G, J]
    ring
  rw [heq, integral_sub gi ji, hj, sub_zero]
  exact hp

noncomputable def en : E ≃ₗᵢ[ℝ] ℝ where
  toFun x := -e x
  invFun x := e.symm (-x)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp
  norm_map' x := by simp

lemma en_apply (x : E) : en x = -e x := rfl

lemma refl_apply (x : E) : e (reflect (by decide : 0 < 1) x) = en x := by
  simp [e_apply, en_apply, reflect]

lemma p_linear (c : ℝ) : P (U + c • V) = P U + c • P V := by
  simp only [P, map_add, map_smul]
  module

lemma weighted_integrable (w : 𝓢(ℝ, ℝ))
    (hw : ∀ x : ℝ, x < 1 ∨ 3 < x → P w x = 0) : Integrable (fun x => A x * P w x) := by
  have ha : Continuous A := by unfold A; fun_prop
  apply (ha.mul (P w).continuous).integrable_of_hasCompactSupport
  apply (compact_of_vanish (K := Icc 1 3) isClosed_Icc isCompact_Icc ?_).1
  intro x hx
  have hh : x < 1 ∨ 3 < x := by
    by_cases h : x < 1
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge (fun h' => hx ⟨le_of_not_gt h, h'⟩))
  simp [hw _ hh]

end RP389420

open RP389420

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389420.main) := by
  intro h
  let a := ∫ x, A x * P U x
  let b := ∫ x, A x * P V x
  have hb : 0 < b := weighted_pos
  let c := (-1 - a) / b
  let w := U + c • V
  have hw : P w = P U + c • P V := p_linear c
  have hz (x : ℝ) (hx : x < 1 ∨ 3 < x) : P w x = 0 := by
    rw [hw]
    simp [pU_zero hx, pV_zero hx]
  let f : E → ℝ := fun x => P w (e x)
  have he : Continuous e := e.continuous
  have hs : ContDiff ℝ ∞ f :=
    ((P w).smooth ⊤).comp e.toContinuousLinearEquiv.contDiff
  let K : Set E := e ⁻¹' Icc 1 3
  have hk : IsClosed K := isClosed_Icc.preimage he
  have hkc : IsCompact K := by
    have hh : K = e.symm '' Icc 1 3 := by
      ext x
      constructor
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change e (e.symm y) ∈ Icc 1 3
        rwa [e.apply_symm_apply]
    rw [hh]
    exact isCompact_Icc.image e.symm.continuous
  obtain ⟨hc, ht⟩ := compact_of_vanish hk hkc (f := f) (by
    intro x hx
    apply hz
    by_cases hh : e x < 1
    · exact Or.inl hh
    · exact Or.inr (lt_of_not_ge (fun h' => hx ⟨le_of_not_gt hh, h'⟩)))
  have ht' : tsupport f ⊆ {x | 0 < x ⟨0, by decide⟩} := by
    intro x hx
    have hh : 1 ≤ e x := (ht hx).1
    change 0 < e x
    linarith
  have hsch : toSchwartz f hs hc = lift w - Δ (lift w) := by
    rw [lift_lap]
    ext x
    change (↑(P w (e x)) : ℂ) = lift w x - lift (D (D w)) x
    simp [lift_apply, P]
  have hq := h 1 (by decide) 1 f hs hc ht'
  rw [hsch, inv_res] at hq
  have hpoint (x : E) :
      (lift w x).re * weight 1 x * f (reflect (by decide : 0 < 1) x) =
        A (en x) * P w (en x) := by
    have hr : f (reflect (by decide : 0 < 1) x) = P w (en x) := by
      change P w (e (reflect _ x)) = _
      rw [refl_apply]
    rw [hr]
    by_cases hx : en x < 1
    · rw [hz _ (Or.inl hx), mul_zero, mul_zero]
    · have hpos : 1 ≤ en x := le_of_not_gt hx
      have hneg : e x < 1 := by rw [en_apply] at hpos; linarith
      have hu : w (e x) = Real.exp (e x) := by
        change U (e x) + c * V (e x) = _
        rw [show U (e x) = Real.exp (e x) from uFun_left hneg.le,
          show V (e x) = 0 from vFun_zero (Or.inl hneg)]
        ring
      have hn : ‖x‖ = en x := by rw [← en.norm_map x, Real.norm_of_nonneg (by linarith)]
      rw [lift_apply, Complex.ofReal_re, hu]
      simp [weight, hn, A, en_apply]
  simp_rw [hpoint] at hq
  rw [en.measurePreserving.integral_comp en.toHomeomorph.measurableEmbedding
    (fun x => A x * P w x)] at hq
  have hi := weighted_integrable U (fun _ hx => pU_zero hx)
  have hj := weighted_integrable V (fun _ hx => pV_zero hx)
  have hsplit : (fun x => A x * P w x) =
      fun x => A x * P U x + c * (A x * P V x) := by
    funext x
    rw [hw]
    change A x * (P U x + c * P V x) = _
    ring
  rw [hsplit, integral_add hi (hj.const_mul c), integral_const_mul] at hq
  change 0 ≤ a + c * b at hq
  have hcb : c * b = -1 - a := div_mul_cancel₀ _ hb.ne'
  linarith
