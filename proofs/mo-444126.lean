import OMAStatements.S_mo_444126

open OMA.S_mo_444126 MeasureTheory Filter Set
open scoped ContDiff Topology

namespace OMA.P_mo_444126

noncomputable def J (m : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..1, s ^ m * h (s * t)

theorem J_deriv (m : ℕ) (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    HasDerivAt (J m h) (J (m + 1) (deriv h) t) t := by
  have hc : Continuous h := hh.continuous
  have hd : Continuous (deriv h) := hh.continuous_deriv (by exact_mod_cast le_top)
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℝ) (|t| + 1)).exists_bound_of_continuousOn
    hd.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 1) (F := fun x s => s ^ m * h (s * x))
    (F' := fun x s => s ^ (m + 1) * deriv h (s * x)) (x₀ := t) (bound := fun _ => C)
    (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun x => (by fun_prop : Continuous fun s => s ^ m * h (s * x)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun s => s ^ m * h (s * t)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun s => s ^ (m + 1) * deriv h (s * t)).aestronglyMeasurable
    (Eventually.of_forall fun s hs x hx => by
      rw [uIoc_of_le zero_le_one] at hs
      have hs1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
      have hx' : |x| ≤ |t| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have := abs_sub_abs_le_abs_sub x t
        linarith
      have hmem : s * x ∈ Metric.closedBall (0:ℝ) (|t| + 1) := by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul]
        calc |s| * |x| ≤ 1 * (|t| + 1) := mul_le_mul hs1 hx' (abs_nonneg _) zero_le_one
          _ = |t| + 1 := one_mul _
      rw [norm_mul, norm_pow, Real.norm_eq_abs]
      calc |s| ^ (m + 1) * ‖deriv h (s * x)‖ ≤ 1 * C :=
            mul_le_mul (pow_le_one₀ (abs_nonneg _) hs1) (hC _ hmem) (norm_nonneg _) zero_le_one
        _ = C := one_mul _)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ x _ => by
      have h1 : HasDerivAt (fun x => s * x) s x := by simpa using (hasDerivAt_id x).const_mul s
      have h2 := ((hdiff (s * x)).hasDerivAt.comp x h1).const_mul (s ^ m)
      refine h2.congr_deriv ?_
      ring)
  exact key.2

theorem smooth_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (deriv h) :=
  (contDiff_infty_iff_deriv.1 hh).2

theorem J_smooth (n : ℕ) : ∀ (m : ℕ) (h : ℝ → ℝ), ContDiff ℝ ∞ h → ContDiff ℝ n (J m h) := by
  induction n with
  | zero =>
    intro m h hh
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun t => (J_deriv m h hh t).continuousAt
  | succ n ih =>
    intro m h hh
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (J_deriv m h hh t).differentiableAt, fun hω => by simp at hω, ?_⟩
    have : deriv (J m h) = J (m + 1) (deriv h) := funext fun t => (J_deriv m h hh t).deriv
    rw [this]
    exact ih _ _ (smooth_deriv hh)

/-- The function k with g' t = t * k t. -/
noncomputable def K (g : ℝ → ℝ) : ℝ → ℝ := J 0 (deriv (deriv g))

theorem K_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (K g) :=
  contDiff_infty.2 fun n => J_smooth n _ _ (smooth_deriv (smooth_deriv hg))

theorem deriv_odd {g : ℝ → ℝ} (he : ∀ t, g (-t) = g t) (t : ℝ) : deriv g (-t) = -deriv g t := by
  have h1 := deriv_comp_neg (f := g) t
  have h2 : (fun x => g (-x)) = g := funext he
  rw [h2] at h1
  linarith

theorem K_even {g : ℝ → ℝ} (he : ∀ t, g (-t) = g t) (t : ℝ) : K g (-t) = K g t := by
  have h2 : ∀ x, deriv (deriv g) (-x) = deriv (deriv g) x := by
    intro x
    have h1 := deriv_comp_neg (f := deriv g) x
    have h3 : (fun y => deriv g (-y)) = fun y => -deriv g y := funext (deriv_odd he)
    rw [h3, deriv.fun_neg] at h1
    linarith
  unfold K J
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [mul_neg, h2]

theorem deriv_eq_mul_K {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (-t) = g t) (t : ℝ) :
    deriv g t = t * K g t := by
  have h0 : deriv g 0 = 0 := by
    have := deriv_odd he 0
    rw [neg_zero] at this
    linarith
  have h1 := smooth_deriv hg
  have h2 := smooth_deriv h1
  have hd : ∀ s, HasDerivAt (fun s => deriv g (s * t)) (t * deriv (deriv g) (s * t)) s := by
    intro s
    have a : HasDerivAt (fun s => s * t) t s := by simpa using (hasDerivAt_id s).mul_const t
    have b := ((h1.differentiable (by simp)) (s * t)).hasDerivAt.comp s a
    exact b.congr_deriv (mul_comm _ _)
  have hcont : Continuous fun s => t * deriv (deriv g) (s * t) := by
    have := h2.continuous
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) (hcont.intervalIntegrable _ _)
  rw [one_mul, zero_mul, h0, sub_zero, intervalIntegral.integral_const_mul] at this
  rw [← this]
  unfold K J
  simp only [pow_zero, one_mul]

theorem half {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (-t) = g t) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y => g (Real.sqrt y)) (K g (Real.sqrt x) / 2) (Ici 0) x := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have pos : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun y => g (Real.sqrt y)) (K g (Real.sqrt y) / 2) y := by
    intro y hy
    have h1 := (hdiff (Real.sqrt y)).hasDerivAt.comp y (Real.hasDerivAt_sqrt hy.ne')
    refine h1.congr_deriv ?_
    have : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
    rw [deriv_eq_mul_K hg he]
    field_simp
  rcases hx.lt_or_eq with h | h
  · exact (pos x h).hasDerivWithinAt
  · subst h
    have hcont : Continuous fun y => g (Real.sqrt y) := hg.continuous.comp Real.continuous_sqrt
    have hk : Continuous fun y => K g (Real.sqrt y) / 2 :=
      ((K_smooth hg).continuous.comp Real.continuous_sqrt).div_const _
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun y hy => (pos y hy).differentiableAt.differentiableWithinAt)
      hcont.continuousWithinAt self_mem_nhdsWithin ?_
    refine Tendsto.congr' ?_ (hk.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (pos y hy).deriv.symm

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem radial_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (-t) = g t) (v : V) :
    HasFDerivAt (fun w : V => g ‖w‖) (K g ‖v‖ • innerSL ℝ v) v := by
  have h1 := half hg he (‖v‖ ^ 2) (sq_nonneg _)
  have h2 : HasFDerivAt (fun w : V => ‖w‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have h3 := h1.comp_hasFDerivAt v h2 (Eventually.of_forall fun w => sq_nonneg ‖w‖)
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at h3
  refine h3.congr_fderiv ?_
  ext w
  simp
  ring

theorem radial_smooth (n : ℕ) : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ t, g (-t) = g t) →
    ContDiff ℝ n (fun w : V => g ‖w‖) := by
  induction n with
  | zero =>
    intro g hg _
    rw [Nat.cast_zero, contDiff_zero]
    exact hg.continuous.comp continuous_norm
  | succ n ih =>
    intro g hg he
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun v => (radial_deriv hg he v).differentiableAt, fun hω => by simp at hω, ?_⟩
    have : fderiv ℝ (fun w : V => g ‖w‖) = fun v => K g ‖v‖ • innerSL ℝ v :=
      funext fun v => (radial_deriv hg he v).fderiv
    rw [this]
    exact (ih (K g) (K_smooth hg) (K_even he)).smul (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).contDiff

theorem orbit (v w : V) : (∃ e : V ≃ₗᵢ[ℝ] V, e v = w) ↔ ‖v‖ = ‖w‖ := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (e.norm_map v).symm
  · intro h
    exact ⟨_, Submodule.reflection_sub h⟩

theorem unit_vec [Nontrivial V] : ∃ u : V, ‖u‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx⟩

theorem norm_onto [Nontrivial V] (r : ℝ) (hr : 0 ≤ r) : ∃ v : V, ‖v‖ = r := by
  obtain ⟨u, hu⟩ := unit_vec (V := V)
  exact ⟨r • u, by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr]⟩

end

end OMA.P_mo_444126

theorem OMA.solution : type_of% @OMA.S_mo_444126.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _
    refine ⟨OMA.P_mo_444126.orbit, OMA.P_mo_444126.norm_onto, ?_, ?_⟩
    · intro F
      constructor
      · rintro ⟨hF, hinv⟩
        obtain ⟨u, hu⟩ := OMA.P_mo_444126.unit_vec (V := V)
        refine ⟨fun t => F (t • u), hF.comp (contDiff_id.smul contDiff_const), ?_, ?_⟩
        · intro t
          have := hinv (LinearIsometryEquiv.neg ℝ) (t • u)
          simpa [neg_smul] using this
        · intro v
          have hn : ‖v‖ = ‖‖v‖ • u‖ := by rw [norm_smul, hu, mul_one, norm_norm]
          obtain ⟨e, he⟩ := (OMA.P_mo_444126.orbit v (‖v‖ • u)).2 hn
          show F v = F (‖v‖ • u)
          rw [← he, hinv]
      · rintro ⟨g, hg, he, hF⟩
        have e : F = fun v => g ‖v‖ := funext hF
        refine ⟨?_, fun e' v => by rw [hF, hF, e'.norm_map]⟩
        rw [e]
        exact contDiff_infty.2 fun n => OMA.P_mo_444126.radial_smooth n g hg he
    · intro g h hg hh heq
      funext t
      obtain ⟨v, hv⟩ := OMA.P_mo_444126.norm_onto (V := V) |t| (abs_nonneg t)
      have := heq v
      rw [hv] at this
      rcases abs_choice t with ht | ht
      · rwa [ht] at this
      · rwa [ht, hg, hh] at this
  · have hval : ∀ e : ℝ ≃ₗᵢ[ℝ] ℝ, e 1 ∈ ({1, -1} : Set ℝ) := by
      intro e
      have h := e.norm_map 1
      rw [norm_one, Real.norm_eq_abs] at h
      exact (abs_eq zero_le_one).1 h
    have : Finite ({1, -1} : Set ℝ) := (Set.toFinite _).to_subtype
    refine Finite.of_injective (fun e : ℝ ≃ₗᵢ[ℝ] ℝ => (⟨e 1, hval e⟩ : ({1, -1} : Set ℝ))) ?_
    intro a b hab
    have h1 : a 1 = b 1 := congrArg Subtype.val hab
    refine LinearIsometryEquiv.ext fun x => ?_
    have hx : x = x • (1:ℝ) := by simp
    rw [hx, map_smul, map_smul, h1]
  · have : Infinite Circle := by
      have h1 : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
        (Set.Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
      exact Infinite.of_injective _ Circle.argEquiv.symm.injective
    refine Infinite.of_injective (fun a : Circle => rotation a) fun a b hab => ?_
    have := congrArg (fun e : ℂ ≃ₗᵢ[ℝ] ℂ => e 1) hab
    simp only [rotation_apply, mul_one] at this
    exact Subtype.ext this
