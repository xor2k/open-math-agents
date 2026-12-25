import OMAStatements.S_mo_249513

open OMA.S_mo_249513

namespace OMA.S_mo_249513

open Real Complex

lemma lift_line (f : ℝ → ℂ) (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = f t := by
  let g : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, h0 t⟩, by fun_prop⟩
  have he : Complex.exp (Complex.log (f 0)) = f 0 := Complex.exp_log (h0 _)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g
    0 (Complex.log (f 0)) (Subtype.ext he)
  exact ⟨F, F.continuous, fun t => congrArg Subtype.val (congrFun hF t)⟩

lemma const_of_int (g : ℝ → ℂ) (hg : Continuous g)
    (h : ∀ s, ∃ k : ℤ, g s = k * (2 * π * Complex.I)) (a b : ℝ) : g a = g b := by
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  let q : ℝ → ℝ := fun s => (g s / (2 * π * Complex.I)).re
  have hq : Continuous q := Complex.continuous_re.comp (hg.div_const _)
  have hqk : ∀ s (k : ℤ), g s = k * (2 * π * Complex.I) → q s = k := by
    intro s k hk
    simp only [q, hk, mul_div_cancel_right₀ _ h2, Complex.intCast_re]
  obtain ⟨m, hm⟩ := h a
  obtain ⟨n, hn⟩ := h b
  suffices m = n by rw [hm, hn, this]
  by_contra hne
  have key : ∀ t : ℝ, t ∈ Set.uIcc (q a) (q b) → ∃ k : ℤ, t = k := by
    intro t ht
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hq.continuousOn ht
    obtain ⟨k, hk⟩ := h s
    exact ⟨k, by rw [← hs]; exact hqk s k hk⟩
  rw [hqk a m hm, hqk b n hn] at key
  have hhalf : ((min m n : ℤ) : ℝ) + 1 / 2 ∈ Set.uIcc (m : ℝ) (n : ℝ) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      rw [min_eq_left hlt.le, Set.uIcc_of_le (by linarith)]
      constructor <;> linarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      rw [min_eq_right hlt.le, Set.uIcc_of_ge (by linarith)]
      constructor <;> linarith
  obtain ⟨k, hk⟩ := key _ hhalf
  have : (2 * k : ℤ) = 2 * min m n + 1 := by
    have : (2 : ℝ) * k = 2 * ((min m n : ℤ) : ℝ) + 1 := by rw [← hk]; ring
    exact_mod_cast this
  omega

def Winds (f : C(Circle, Circle)) (k : ℤ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ (∀ θ, Complex.exp (L θ) = (f (Circle.exp θ) : ℂ)) ∧
    L (2 * π) - L 0 = (k : ℂ) * (2 * π * Complex.I)

lemma exp_two_pi : Circle.exp (2 * π) = Circle.exp 0 := by
  rw [Circle.exp_two_pi, Circle.exp_zero]

lemma winds_exists (f : C(Circle, Circle)) : ∃ k, Winds f k := by
  obtain ⟨L, hL, he⟩ := lift_line (fun θ => (f (Circle.exp θ) : ℂ)) (by fun_prop)
    (fun θ => Circle.coe_ne_zero _)
  have : Complex.exp (L (2 * π) - L 0) = 1 := by
    rw [Complex.exp_sub, he, he, exp_two_pi, div_self (Circle.coe_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp this
  exact ⟨k, L, hL, he, hk⟩

lemma winds_unique (f : C(Circle, Circle)) (k l : ℤ) (hk : Winds f k) (hl : Winds f l) : k = l := by
  obtain ⟨L, hL, h1, h2⟩ := hk
  obtain ⟨M, hM, h3, h4⟩ := hl
  have this : L (2 * π) - M (2 * π) = L 0 - M 0 := by
    refine const_of_int (fun s => L s - M s) (hL.sub hM) (fun s => ?_) _ _
    have : Complex.exp (L s - M s) = 1 := by
      rw [Complex.exp_sub, h1, h3, div_self (Circle.coe_ne_zero _)]
    exact Complex.exp_eq_one_iff.mp this
  have h5 : (k : ℂ) * (2 * π * Complex.I) = l * (2 * π * Complex.I) := by
    rw [← h2, ← h4]; linear_combination this
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h5

lemma winds_near (f g : C(Circle, Circle)) (h : dist g f < 2) (k : ℤ) (hk : Winds f k) :
    Winds g k := by
  obtain ⟨L, hL, he, hi⟩ := hk
  set w : ℝ → ℂ := fun θ => (g (Circle.exp θ) : ℂ) / (f (Circle.exp θ) : ℂ) with hw
  have wc : Continuous w := by
    rw [hw]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun θ => Circle.coe_ne_zero _)
  have hs : ∀ θ, w θ ∈ Complex.slitPlane := by
    intro θ
    have hn : ‖w θ‖ = 1 := by
      rw [hw]; simp only [norm_div, Circle.norm_coe, div_one]
    rw [Complex.mem_slitPlane_iff]
    by_contra hc
    push Not at hc
    obtain ⟨hre, him⟩ := hc
    have hv : w θ = -1 := by
      have : ‖w θ‖ = |(w θ).re| := by
        conv_lhs => rw [show w θ = ((w θ).re : ℂ) from Complex.ext rfl (by simpa using him)]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hn, abs_of_nonpos hre] at this
      apply Complex.ext
      · simp; linarith
      · simpa using him
    have hg : (g (Circle.exp θ) : ℂ) = -(f (Circle.exp θ) : ℂ) := by
      have := hv
      simp only [hw] at this
      rw [div_eq_iff (Circle.coe_ne_zero _)] at this
      rw [this]; ring
    have d := (ContinuousMap.dist_apply_le_dist (f := g) (g := f) (Circle.exp θ)).trans_lt h
    change dist (g (Circle.exp θ) : ℂ) (f (Circle.exp θ) : ℂ) < 2 at d
    rw [dist_eq_norm, hg,
      show -(f (Circle.exp θ) : ℂ) - (f (Circle.exp θ) : ℂ) = -2 * (f (Circle.exp θ) : ℂ) by ring,
      norm_mul, Circle.norm_coe] at d
    norm_num at d
  refine ⟨fun θ => L θ + Complex.log (w θ), hL.add (wc.clog hs), fun θ => ?_, ?_⟩
  · rw [Complex.exp_add, he, Complex.exp_log (Complex.slitPlane_ne_zero (hs θ)), hw,
      mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  · have : w (2 * π) = w 0 := by simp only [hw, exp_two_pi]
    simp only [this]
    linear_combination hi

noncomputable def deg (f : C(Circle, Circle)) : ℤ := (winds_exists f).choose

lemma deg_spec (f : C(Circle, Circle)) : Winds f (deg f) := (winds_exists f).choose_spec

lemma deg_loc : IsLocallyConstant deg := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro f
  rw [Metric.eventually_nhds_iff]
  refine ⟨2, two_pos, fun g hg => ?_⟩
  exact winds_unique g _ _ (deg_spec g) (winds_near f g hg _ (deg_spec f))

noncomputable def pw (n : ℤ) : C(Circle, Circle) := ⟨fun z => z ^ n, continuous_zpow n⟩

lemma deg_pw (n : ℤ) : deg (pw n) = n := by
  refine winds_unique _ _ _ (deg_spec _) ⟨fun θ => (n : ℂ) * ((θ : ℂ) * Complex.I), by fun_prop,
    fun θ => ?_, by push_cast; ring⟩
  show _ = (((Circle.exp θ) ^ n : Circle) : ℂ)
  rw [Circle.coe_zpow, Circle.coe_exp, Complex.exp_int_mul]

end OMA.S_mo_249513

theorem OMA.solution : type_of% @OMA.S_mo_249513.main := by
  refine ⟨?_, ⟨⟨deg, deg_loc⟩, fun n => ⟨pw n, deg_pw n⟩⟩, ?_, fun n M _ => ?_⟩
  · have : PreconnectedSpace Circle := inferInstance
    refine finrank_eq_one (LocallyConstant.const Circle (1 : ℝ)) ?_ (fun f => ⟨f 1, ?_⟩)
    · intro h
      have := congrArg (fun f : H0 Circle => f 1) h
      simp at this
    · ext z
      simp
      exact f.isLocallyConstant.apply_eq_of_preconnectedSpace 1 z
  · intro hfin
    let χ : ℤ → H0 C(Circle, Circle) := fun n =>
      ⟨fun f => if deg f = n then 1 else 0, deg_loc.comp (fun k => if k = n then (1 : ℝ) else 0)⟩
    have li : LinearIndependent ℝ χ := by
      rw [linearIndependent_iff']
      intro s c h m hm
      have := congrArg (fun F : H0 C(Circle, Circle) => LocallyConstant.evalₗ ℝ (pw m) F) h
      simp only [map_sum, map_smul, map_zero] at this
      have e : ∀ n, LocallyConstant.evalₗ ℝ (pw m) (χ n) = if m = n then 1 else 0 := by
        intro n
        show (if deg (pw m) = n then (1 : ℝ) else 0) = _
        rw [deg_pw]
      simpa [e, hm] using this
    have := li.finite
    exact not_finite ℤ
  · exact ⟨{ toFun := fun f => f, invFun := fun f => ⟨f, continuous_of_discreteTopology⟩,
             left_inv := fun _ => rfl, right_inv := fun _ => rfl,
             continuous_toFun := continuous_pi (fun x => continuous_eval_const x),
             continuous_invFun := ContinuousMap.continuous_of_continuous_uncurry _
               (continuous_prod_of_discrete_right.mpr (fun x => continuous_apply x)) }⟩
