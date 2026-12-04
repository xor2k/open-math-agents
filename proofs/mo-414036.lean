import OMAStatements.S_mo_414036

open OMA.S_mo_414036

namespace MO414036

open Set

noncomputable def X (p : ℂ × ℂ) : ℂ × ℂ := (p.1, -2 * p.2)

noncomputable def F (p : ℂ × ℂ) : ℂ := p.1 ^ 2 * p.2

noncomputable def flow (p : ℂ × ℂ) (t : ℂ) : ℂ × ℂ :=
  (Complex.exp t * p.1, Complex.exp (-2 * t) * p.2)

lemma flow_zero (p : ℂ × ℂ) : flow p 0 = p := by simp [flow]

lemma flow_deriv (p : ℂ × ℂ) (t : ℂ) :
    HasDerivAt (flow p) (X (flow p t)) t := by
  have h : HasDerivAt (fun z : ℂ => -2 * z) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℂ)
  have h₁ := (Complex.hasDerivAt_exp t).mul_const p.1
  have h₂ := (h.cexp).mul_const p.2
  have hh : HasDerivAt (flow p)
      (Complex.exp t * p.1, Complex.exp (-2 * t) * (-2) * p.2) t := h₁.prodMk h₂
  convert hh using 1
  simp only [X, flow, Prod.mk.injEq, true_and]
  ring

lemma flow_add (p : ℂ × ℂ) (a b : ℂ) :
    flow (flow p a) b = flow p (a + b) := by
  have he : (-2 : ℂ) * (a + b) = -2 * a + -2 * b := by ring
  apply Prod.ext <;> simp [flow, he, Complex.exp_add] <;> ring

lemma flow_reg (p : ℂ × ℂ) (hp : p ≠ 0) (t : ℂ) : X (flow p t) ≠ 0 := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change Complex.exp t * p.1 = 0 at h₁
  change -2 * (Complex.exp (-2 * t) * p.2) = 0 at h₂
  apply hp
  apply Prod.ext
  · exact (mul_eq_zero.mp h₁).resolve_left (Complex.exp_ne_zero _)
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (by norm_num))).resolve_left
      (Complex.exp_ne_zero _)

lemma time_path (p : ℂ × ℂ) (hp : p ≠ 0) (a : ℝ → ℂ) (ha : Continuous a) :
    IsLeafPath X (fun s => flow p (a s)) := by
  refine ⟨((by unfold flow; fun_prop : Continuous (flow p)).comp ha).continuousOn, ?_, ?_⟩
  · exact fun s _ => flow_reg p hp (a s)
  · intro s hs
    have hc : ContinuousAt (fun v => a v - a s) s := (ha.sub continuous_const).continuousAt
    have ht : ∀ᶠ v in nhds s, a v - a s ∈ Metric.ball (0 : ℂ) 1 :=
      hc (by simpa only [sub_self] using (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one : Metric.ball (0 : ℂ) 1 ∈ nhds 0))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨δ, hδ, 1, by norm_num, flow (flow p (a s)), fun v => a v - a s,
      flow_zero _, fun z _ => flow_deriv _ z, (ha.sub continuous_const).continuousOn,
      sub_self _, ?_⟩
    intro v hv
    refine ⟨hsub hv.2, ?_⟩
    rw [flow_add, add_sub_cancel]

lemma invariant_deriv {φ : ℂ → ℂ × ℂ} {z : ℂ}
    (h : HasDerivAt φ (X (φ z)) z) :
    HasDerivAt (fun t => F (φ t)) 0 z := by
  have h₁ : HasDerivAt (fun t => (φ t).1) (X (φ z)).1 z := by
    simpa using h.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun t => (φ t).2) (X (φ z)).2 z := by
    simpa using h.hasFDerivAt.snd.hasDerivAt
  have hh := (h₁.pow 2).mul h₂
  have hh' : HasDerivAt (fun t => F (φ t))
      ((2 : ℂ) * (φ z).1 ^ (2 - 1 : ℕ) * (X (φ z)).1 * (φ z).2 +
        (φ z).1 ^ 2 * (X (φ z)).2) z := hh
  convert hh' using 1
  simp [X]
  ring

lemma invariant_chart (φ : ℂ → ℂ × ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt φ (X (φ z)) z)
    (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) :
    F (φ z) = F (φ 0) := by
  have hh : ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun t => F (φ t)) 0 w := fun w hw => invariant_deriv (h w hw)

  apply (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℂ) (fun w hw => (hh w hw).differentiableAt.differentiableWithinAt) _ hz
    (Metric.mem_ball_self hr)
  intro w hw
  simpa using (hh w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hw)


lemma constant_interval {α : Type*} {f : ℝ → α}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ d > 0, ∀ v ∈ Icc (0 : ℝ) 1 ∩ Metric.ball s d,
      f v = f s) : f 1 = f 0 := by
  let U := ⋃ (s : {s // s ∈ Icc (0 : ℝ) 1 ∧ f s = f 0})
    (d : {d : ℝ // 0 < d ∧ ∀ v ∈ Icc (0 : ℝ) 1 ∩ Metric.ball s.val d, f v = f s.val}),
      Metric.ball s.val d.val
  let V := ⋃ (s : {s // s ∈ Icc (0 : ℝ) 1 ∧ f s ≠ f 0})
    (d : {d : ℝ // 0 < d ∧ ∀ v ∈ Icc (0 : ℝ) 1 ∩ Metric.ball s.val d, f v = f s.val}),
      Metric.ball s.val d.val
  have hU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ U ↔ f s = f 0 := by
    constructor
    · simp only [U, mem_iUnion]
      rintro ⟨v, d, hd⟩
      exact (d.property.2 s ⟨hs, hd⟩).trans v.property.2
    · intro he
      obtain ⟨d, hd, hde⟩ := h s hs
      exact mem_iUnion.mpr ⟨⟨s, hs, he⟩, mem_iUnion.mpr
        ⟨⟨d, hd, hde⟩, Metric.mem_ball_self hd⟩⟩
  have hV (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ V ↔ f s ≠ f 0 := by
    constructor
    · simp only [V, mem_iUnion]
      rintro ⟨v, d, hd⟩
      rw [d.property.2 s ⟨hs, hd⟩]
      exact v.property.2
    · intro he
      obtain ⟨d, hd, hde⟩ := h s hs
      exact mem_iUnion.mpr ⟨⟨s, hs, he⟩, mem_iUnion.mpr
        ⟨⟨d, hd, hde⟩, Metric.mem_ball_self hd⟩⟩
  by_contra hn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s, hs, hu, hv⟩ := isPreconnected_Icc U V
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball)
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball)
    (fun s hs => by
      by_cases he : f s = f 0
      · exact Or.inl ((hU s hs).2 he)
      · exact Or.inr ((hV s hs).2 he))
    ⟨0, h0, (hU 0 h0).2 rfl⟩ ⟨1, h1, (hV 1 h1).2 hn⟩
  exact (hV s hs).1 hv ((hU s hs).1 hu)

lemma invariant_leaf {p q : ℂ × ℂ} (h : q ∈ Leaf X p) : F q = F p := by
  obtain ⟨a, ha, h0, h1⟩ := h
  rw [← h1, ← h0]
  apply constant_interval (f := fun s => F (a s))
  intro s hs
  obtain ⟨d, hd, r, hr, φ, τ, hφ, hder, _, hτ, hp⟩ := ha.2.2 s hs
  refine ⟨d, hd, fun v hv => ?_⟩
  rw [(hp v hv).2, ← hφ]
  exact invariant_chart φ hr hder _ (hp v hv).1

lemma invariant_holonomy {a : ℝ → ℂ × ℂ} {σ' : ℂ → ℂ × ℂ} {h : ℂ → ℂ}
    (hh : IsHolonomyMap X a σ' h) :
    ∀ᶠ u in nhds (0 : ℂ), F (σ' (h u)) = F (σ' u) := by
  obtain ⟨ρ, hρ, _, _, Γ, _, _, _, hend, hc⟩ := hh
  let f : ℝ → Prop := fun s => ∀ᶠ u in nhds (0 : ℂ), F (Γ (s, u)) = F (Γ (0, u))
  have hs : f 1 = f 0 := by
    apply constant_interval
    intro s hs
    obtain ⟨d, hd, r, hr, ρ', hρ', _, Ψ, τ, η, _, _, hder, _, _, _, _, _, hrep⟩ := hc s hs
    refine ⟨d, hd, fun v hv => ?_⟩
    have hu : ∀ᶠ u in nhds (0 : ℂ), F (Γ (v, u)) = F (Γ (s, u)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ'] with u hu
      obtain ⟨hvt, hw, hvΓ⟩ := hrep v hv u hu
      obtain ⟨hst, _, hsΓ⟩ := hrep s ⟨hs, Metric.mem_ball_self hd⟩ u hu
      rw [hvΓ, hsΓ, invariant_chart _ hr (fun t ht => hder t ht (η u) hw) _ hvt,
        invariant_chart _ hr (fun t ht => hder t ht (η u) hw) _ hst]
    apply propext
    constructor
    · intro hv'
      filter_upwards [hu, hv'] with u h₁ h₂
      exact h₁.symm.trans h₂
    · intro hs'
      filter_upwards [hu, hs'] with u h₁ h₂
      exact h₁.trans h₂
  have he : f 1 := hs.mpr (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [he, Metric.ball_mem_nhds (0 : ℂ) hρ] with u hu hball
  simpa only [(hend u hball).1, (hend u hball).2] using hu

lemma transversal_inj {p : ℂ × ℂ} {σ' : ℂ → ℂ × ℂ} (ht : IsTransversal X p σ')
    (hx : p.1 ≠ 0) : ∃ U ∈ nhds (0 : ℂ), InjOn (fun u => F (σ' u)) U := by
  obtain ⟨r, hr, hd, hσ, ht⟩ := ht
  have h0 := Metric.mem_ball_self (x := (0 : ℂ)) hr
  have hσd := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt
  have h₁ : HasDerivAt (fun t => (σ' t).1) (deriv σ' 0).1 0 := by
    simpa using hσd.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun t => (σ' t).2) (deriv σ' 0).2 0 := by
    simpa using hσd.hasFDerivAt.snd.hasDerivAt
  have hfd : HasDerivAt (fun u => F (σ' u))
      (-p.1 * ((deriv σ' 0).1 * (X p).2 - (deriv σ' 0).2 * (X p).1)) 0 := by
    have hh := (h₁.pow 2).mul h₂
    have hh' : HasDerivAt (fun t => F (σ' t))
      ((2 : ℂ) * (σ' 0).1 ^ (2 - 1 : ℕ) * (deriv σ' 0).1 * (σ' 0).2 +
        (σ' 0).1 ^ 2 * (deriv σ' 0).2) 0 := hh
    convert hh' using 1
    rw [hσ]
    simp [X]
    ring
  have hdF : DifferentiableOn ℂ (fun u => F (σ' u)) (Metric.ball (0 : ℂ) r) := by
    unfold F
    exact (hd.fst.pow 2).mul hd.snd
  have hstrict := (hdF.analyticOnNhd Metric.isOpen_ball 0 h0).hasStrictDerivAt
  rw [hfd.deriv] at hstrict
  have hn := mul_ne_zero (neg_ne_zero.mpr hx) ht
  let inv := HasStrictDerivAt.localInverse (fun u => F (σ' u)) _ _ hstrict hn
  refine ⟨{u | inv (F (σ' u)) = u}, hstrict.eventually_left_inverse hn, ?_⟩
  intro u hu v hv huv
  exact hu.symm.trans ((congrArg inv huv).trans hv)

noncomputable def T (s : ℝ) : ℂ := (s : ℂ) * (Real.pi * Complex.I)
noncomputable def σ (u : ℂ) : ℂ × ℂ := (u, 1)
noncomputable def γ (s : ℝ) : ℂ × ℂ := flow (0, 1) (T s)

lemma T_cont : Continuous T := by unfold T; fun_prop

lemma σ_deriv : HasDerivAt σ (1, 0) 0 :=
  (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (1 : ℂ))

lemma σ_trans : IsTransversal X (0, 1) σ := by
  refine ⟨1, zero_lt_one, ?_, rfl, ?_⟩
  · unfold σ
    fun_prop
  · rw [σ_deriv.deriv]
    norm_num [X]

lemma γ_path : IsLeafPath X γ :=
  time_path (0, 1) (by intro h; have := congrArg Prod.snd h; norm_num at this) T T_cont

lemma final_exp : Complex.exp (T 1) = -1 := by
  simpa [T] using Complex.exp_pi_mul_I

lemma final_exp₂ : Complex.exp (-2 * T 1) = 1 := by
  rw [show (-2 : ℂ) * T 1 = -(T 1 + T 1) by ring, Complex.exp_neg, Complex.exp_add, final_exp]
  norm_num

lemma example_holonomy : IsHolonomyMap X γ σ (fun u => -u) := by
  refine ⟨1, zero_lt_one, by fun_prop, neg_zero, fun q => flow (σ q.2) (T q.1),
    ?_, ?_, ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    unfold flow σ T
    fun_prop
  · intro s hs u hu
    apply flow_reg
    intro h
    have hh := congrArg Prod.snd h
    change (1 : ℂ) = 0 at hh
    exact one_ne_zero hh
  · intro s hs
    rfl
  · intro u hu
    constructor
    · simp [T, flow_zero]
    · apply Prod.ext
      · change Complex.exp (T 1) * u = -u
        rw [final_exp, neg_one_mul]
      · change Complex.exp (-2 * T 1) * 1 = 1
        rw [final_exp₂, mul_one]
  · intro s hs
    have hcont : ContinuousAt (fun v => T v - T s) s :=
      (T_cont.sub continuous_const).continuousAt
    have ht : ∀ᶠ v in nhds s, T v - T s ∈ Metric.ball (0 : ℂ) 1 :=
      hcont (by simpa only [sub_self] using (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one : Metric.ball (0 : ℂ) 1 ∈ nhds 0))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp ht
    let Ψ : ℂ × ℂ → ℂ × ℂ := fun q => flow (σ q.2) (T s + q.1)
    have htime (t w : ℂ) : HasDerivAt (fun z => Ψ (z, w)) (X (Ψ (t, w))) t := by
      have he (z : ℂ) : Ψ (z, w) = flow (flow (σ w) (T s)) z :=
        (flow_add (σ w) (T s) z).symm
      rw [funext he, he t]
      exact flow_deriv _ _
    have hw : HasDerivAt (fun w => Ψ (0, w)) (Complex.exp (T s), 0) 0 := by
      have hh := ((hasDerivAt_id (0 : ℂ)).const_mul (Complex.exp (T s))).prodMk
        (hasDerivAt_const (0 : ℂ) (Complex.exp (-2 * T s) * 1))
      simpa [Ψ, flow, σ] using hh
    refine ⟨δ, hδ, 1, zero_lt_one, 1, zero_lt_one, le_rfl, Ψ,
      fun q => T q.1 - T s, id, ?_, ?_, fun t _ w _ => htime t w,
      ?_, ?_, continuous_id.continuousOn, sub_self _, rfl, ?_⟩
    · unfold Ψ flow σ
      fun_prop
    · simp [Ψ, γ, σ]
    · rw [(htime 0 0).deriv, hw.deriv]
      simp only [Ψ, σ, X, flow, add_zero, mul_zero, mul_one, zero_sub, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
        (Complex.exp_ne_zero _)
    · exact ((T_cont.comp continuous_fst).sub continuous_const).continuousOn
    · intro v hv u hu
      refine ⟨hsub hv.2, hu, ?_⟩
      simp [Ψ]

lemma exists_cycle : ∃ p : ℂ × ℂ, IsComplexLimitCycle X p := by
  have h₀ : γ 0 = (0, 1) := by simp [γ, T, flow_zero]
  have h₁ : γ 1 = (0, 1) := by
    apply Prod.ext
    · change Complex.exp (T 1) * 0 = 0
      exact mul_zero _
    · change Complex.exp (-2 * T 1) * 1 = 1
      rw [final_exp₂, mul_one]
  refine ⟨(0, 1), ?_, (0, 1), ⟨γ, γ_path, h₀, h₁⟩,
    γ, σ, (fun u => -u), γ_path, h₀, h₁, σ_trans, example_holonomy, ?_⟩
  · intro h
    have hh := congrArg Prod.snd h
    norm_num [X] at hh
  · intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · intro h
      have hh := congrArg Complex.re h
      simp at hh
      linarith


lemma cycle_axis {p₀ : ℂ × ℂ} (hc : IsComplexLimitCycle X p₀) : F p₀ = 0 := by
  by_contra hn
  obtain ⟨_, p, hp, a, σ', h, _, _, _, htrans, hhol, hnon⟩ := hc
  have hx : p.1 ≠ 0 := by
    intro hz
    apply hn
    rw [← invariant_leaf hp]
    simp [F, hz]
  obtain ⟨U, hU, hUi⟩ := transversal_inj htrans hx
  have hInv := invariant_holonomy hhol
  obtain ⟨r, hr, hdiff, hzero, _⟩ := hhol
  have hc' : ContinuousAt h 0 :=
    (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
  have hU' : ∀ᶠ u in nhds (0 : ℂ), h u ∈ U := hc' (by rw [hzero]; exact hU)
  have heq : ∀ᶠ u in nhds (0 : ℂ), h u = u := by
    filter_upwards [hU, hU', hInv] with u hu hv he
    exact hUi hv hu he
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp heq
  obtain ⟨u, hu, hne⟩ := hnon ε hε
  exact hne (hsub hu)

lemma axis_real {p : ℂ × ℂ} (hp : X p ≠ 0) (hF : F p = 0) :
    ∃ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ Leaf X p := by
  have hp' : p ≠ 0 := by
    rintro rfl
    exact hp (by simp [X])
  rcases p with ⟨a, b⟩
  have hab : a ^ 2 * b = 0 := hF
  rcases mul_eq_zero.mp hab with h | h
  · have ha : a = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using h)).elim id id
    subst a
    have hb : b ≠ 0 := by
      rintro rfl
      exact hp' rfl
    let t := Complex.log b⁻¹ / (-2 : ℂ)
    refine ⟨0, 1, fun s => flow (0, b) ((s : ℂ) * t),
      time_path _ hp' _ (by fun_prop), ?_, ?_⟩
    · simp [flow_zero]
    · have ht : (-2 : ℂ) * t = Complex.log b⁻¹ := by
        dsimp [t]
        ring
      apply Prod.ext
      · simp [flow]
      · change Complex.exp (-2 * (((1 : ℝ) : ℂ) * t)) * b = 1
        rw [Complex.ofReal_one, one_mul, ht, Complex.exp_log (inv_ne_zero hb), inv_mul_cancel₀ hb]
  · subst b
    have ha : a ≠ 0 := by
      rintro rfl
      exact hp' rfl
    let t := Complex.log a⁻¹
    refine ⟨1, 0, fun s => flow (a, 0) ((s : ℂ) * t),
      time_path _ hp' _ (by fun_prop), ?_, ?_⟩
    · simp [flow_zero]
    · apply Prod.ext
      · change Complex.exp (((1 : ℝ) : ℂ) * t) * a = 1
        rw [Complex.ofReal_one, one_mul, Complex.exp_log (inv_ne_zero ha), inv_mul_cancel₀ ha]
      · simp [flow]

noncomputable def P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
noncomputable def Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (-2) * MvPolynomial.X 1

lemma eval_eq : evalVec P Q = X := by
  funext p
  simp [evalVec, P, Q, X]

lemma relprime : IsRelPrime P Q := by
  have hprime : Prime P := MvPolynomial.X_prime
  have hnd : ¬ P ∣ Q := by
    rintro ⟨b, hb⟩
    have he := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1)) hb
    norm_num [P, Q] at he
  intro d hd hq
  obtain ⟨b, hb⟩ := hd
  rcases hprime.irreducible.isUnit_or_isUnit hb with hu | ⟨u, rfl⟩
  · exact hu
  · exfalso
    apply hnd
    apply dvd_trans _ hq
    refine ⟨↑u⁻¹, ?_⟩
    rw [hb, mul_assoc]
    simp

end MO414036

theorem OMA.solution : type_of% @OMA.S_mo_414036.main := by
  refine ⟨MO414036.P, MO414036.Q, MO414036.relprime, ?_⟩
  rw [MO414036.eval_eq]
  exact ⟨MO414036.exists_cycle, fun p hp => MO414036.axis_real hp.1 (MO414036.cycle_axis hp)⟩
