import OMAStatements.S_mo_511698
open OMA.S_mo_511698
open Set Real

private noncomputable def val (w d : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  exp (d*t) * (p.1 * cos (w*t) + (p.2-d*p.1)/w * sin (w*t))

private noncomputable def vel (w d : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  exp (d*t) * (p.2 * cos (w*t) + (d*p.2-(w^2+d^2)*p.1)/w * sin (w*t))

private lemma val_deriv {w : ℝ} (hw : w ≠ 0) (d : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (val w d p) (vel w d p t) t := by
  have hd := (hasDerivAt_id t).const_mul d
  have hw' := (hasDerivAt_id t).const_mul w
  have hc := (Real.hasDerivAt_cos (w*t)).comp t hw'
  have hs := (Real.hasDerivAt_sin (w*t)).comp t hw'
  have h : HasDerivAt (val w d p) _ t := hd.exp.mul ((hc.const_mul p.1).add
    (hs.const_mul ((p.2-d*p.1)/w)))
  refine h.congr_deriv ?_
  unfold vel
  simp only [id_eq]
  field_simp
  ring

private lemma vel_deriv {w : ℝ} (hw : w ≠ 0) (d : ℝ) (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (vel w d p) (2*d*vel w d p t - (w^2+d^2)*val w d p t) t := by
  have hd := (hasDerivAt_id t).const_mul d
  have hw' := (hasDerivAt_id t).const_mul w
  have hc := (Real.hasDerivAt_cos (w*t)).comp t hw'
  have hs := (Real.hasDerivAt_sin (w*t)).comp t hw'
  have h : HasDerivAt (vel w d p) _ t := hd.exp.mul ((hc.const_mul p.2).add
    (hs.const_mul ((d*p.2-(w^2+d^2)*p.1)/w)))
  refine h.congr_deriv ?_
  unfold vel val
  simp only [id_eq]
  field_simp
  ring

private noncomputable def glue (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f 0
  | n+1 => fun x => if x ≤ (n+1 : ℕ) then glue f n x else f (n+1) x

private lemma glue_right (f : ℕ → ℝ → ℝ) (n : ℕ) {x : ℝ}
    (hx : (n : ℝ) < x) : glue f n x = f n x := by
  cases n with
  | zero => rfl
  | succ n => exact if_neg (not_le.mpr hx)

private lemma glue_eq (f : ℕ → ℝ → ℝ)
    (hf : ∀ n : ℕ, f n (n+1 : ℕ) = f (n+1) (n+1 : ℕ))
    {n N : ℕ} (hn : n ≤ N) {x : ℝ} (hl : (n : ℝ) ≤ x)
    (hr : x ≤ (n+1 : ℕ)) : glue f N x = f n x := by
  induction N with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ N ih =>
    by_cases h : n ≤ N
    · have hcast : ((n+1 : ℕ) : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ h
      change (if x ≤ ((N+1 : ℕ) : ℝ) then glue f N x else f (N+1) x) = _
      rw [if_pos (hr.trans hcast), ih h]
    · have he : n = N+1 := by omega
      subst n
      rcases eq_or_lt_of_le hl with he | he
      · rw [← he]
        change (if ((N+1 : ℕ) : ℝ) ≤ ((N+1 : ℕ) : ℝ) then _ else _) = _
        rw [if_pos le_rfl, glue_right f N (by push_cast; linarith), hf]
      · exact glue_right f (N+1) he

private lemma glue_deriv (f g : ℕ → ℝ → ℝ)
    (hf : ∀ n : ℕ, f n (n+1 : ℕ) = f (n+1) (n+1 : ℕ))
    (hg : ∀ n : ℕ, g n (n+1 : ℕ) = g (n+1) (n+1 : ℕ))
    (hd : ∀ n x, HasDerivAt (f n) (g n x) x) :
    ∀ N x, HasDerivAt (glue f N) (glue g N x) x := by
  intro N
  induction N with
  | zero => exact hd 0
  | succ N ih =>
    intro x
    let a : ℝ := ((N+1 : ℕ) : ℝ)
    change HasDerivAt (fun y => if y ≤ a then glue f N y else f (N+1) y)
      (if x ≤ a then glue g N x else g (N+1) x) x
    rcases lt_trichotomy x a with h | rfl | h
    · rw [if_pos h.le]
      apply (ih x).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy
      exact if_pos (mem_Iio.mp hy).le
    · rw [if_pos le_rfl]
      have hN : (N : ℝ) < a := by dsimp [a]; push_cast; linarith
      have hf' : glue f N a = f (N+1) a := (glue_right f N hN).trans (hf N)
      have hg' : glue g N a = g (N+1) a := (glue_right g N hN).trans (hg N)
      have h₁ : HasDerivWithinAt (fun y => if y ≤ a then glue f N y else f (N+1) y) (glue g N a) (Iic a) a :=
        (ih a).hasDerivWithinAt.congr (fun y hy => if_pos (mem_Iic.mp hy)) (if_pos le_rfl)
      have h₂ : HasDerivWithinAt (fun y => if y ≤ a then glue f N y else f (N+1) y) (glue g N a) (Ici a) a := by
        rw [hg']
        refine (hd (N+1) a).hasDerivWithinAt.congr ?_ ?_
        · intro y hy
          rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy
          · rw [if_pos le_rfl, hf']
          · exact if_neg (not_le.mpr hy)
        · rw [if_pos le_rfl, hf']
      have hu := h₁.union h₂
      rw [Iic_union_Ici] at hu
      exact hasDerivWithinAt_univ.mp hu
    · rw [if_neg (not_le.mpr h)]
      apply (hd (N+1) x).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact if_neg (not_le.mpr (mem_Ioi.mp hy))

private lemma glue_cont (g : ℕ → ℝ → ℝ)
    (hg : ∀ n : ℕ, g n (n+1 : ℕ) = g (n+1) (n+1 : ℕ))
    (hc : ∀ n, Continuous (g n)) : ∀ N, Continuous (glue g N) := by
  intro N
  induction N with
  | zero => exact hc 0
  | succ N ih =>
    rw [glue]
    apply Continuous.if _ ih (hc (N+1))
    change ∀ x ∈ frontier (Iic (((N+1 : ℕ) : ℝ))), _
    rw [frontier_Iic]
    intro x hx
    obtain rfl := mem_singleton_iff.mp hx
    rw [glue_right g N (by push_cast; linarith), hg]

private noncomputable def step (w d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (val w d p 1, vel w d p 1)

private def drift (b : ℝ) (n : ℕ) : ℝ := if n % 2 = 0 then -b else b

private noncomputable def state (w b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | n+1 => step w (drift b n) (state w b n)

private noncomputable def tr (w b : ℝ) : ℝ :=
  1 - 2 * (w^2+b^2) * (sin w / w)^2

private noncomputable def up (w b : ℝ) : ℝ :=
  2 * (cos w - b*(sin w/w)) * (sin w/w)

private noncomputable def down (w b : ℝ) : ℝ :=
  -2 * (w^2+b^2) * (cos w + b*(sin w/w)) * (sin w/w)

private lemma tr_alt {w : ℝ} (hw : w ≠ 0) (b : ℝ) :
    tr w b = 2 * (cos w ^ 2 - b^2 * (sin w / w)^2) - 1 := by
  have hh := Real.cos_sq_add_sin_sq w
  unfold tr
  field_simp
  linear_combination -2 * w^2 * hh

private lemma cell {w : ℝ} (hw : w ≠ 0) (b : ℝ) (p : ℝ × ℝ) :
    step w b (step w (-b) p) =
      (tr w b * p.1 + up w b * p.2, down w b * p.1 + tr w b * p.2) := by
  have hh := Real.cos_sq_add_sin_sq w
  apply Prod.ext
  · simp only [step, val, vel, mul_one, exp_neg, tr, up]
    field_simp [Real.exp_ne_zero]
    linear_combination (w^2 * p.1) * hh
  · simp only [step, val, vel, mul_one, exp_neg, tr, down]
    field_simp [Real.exp_ne_zero]
    linear_combination (w^2 * p.2) * hh

private lemma cell_state {w : ℝ} (hw : w ≠ 0) (b : ℝ) (n : ℕ) :
    state w b (2*(n+1)) =
      (tr w b * (state w b (2*n)).1 + up w b * (state w b (2*n)).2,
       down w b * (state w b (2*n)).1 + tr w b * (state w b (2*n)).2) := by
  rw [show 2*(n+1) = (2*n+1)+1 by omega, state, state]
  have h₀ : (2*n) % 2 = 0 := by omega
  have h₁ : (2*n+1) % 2 ≠ 0 := by omega
  simpa only [drift, if_pos h₀, if_neg h₁] using cell hw b (state w b (2*n))

private lemma up_down {w : ℝ} (hw : w ≠ 0) (b : ℝ) :
    up w b * down w b = tr w b ^ 2 - 1 := by
  have ha := tr_alt hw b
  have hb : 1 - tr w b = 2 * (w^2+b^2) * (sin w/w)^2 := by unfold tr; ring
  unfold up down
  linear_combination (1 - tr w b) * ha + (2 * (cos w ^ 2 - b^2 * (sin w/w)^2)) * hb

private lemma state_end {w b α : ℝ} (hw : 0 < w) (hwp : w < π/2)
    (hb : 0 < b) (htr : tr w b = cos α) {k : ℕ} (hk : sin ((k : ℝ)*α) = 0)
    (hα : 0 < α) (hα' : α ≤ π) :
    (state w b (2*k)).1 = 0 := by
  rcases hα'.lt_or_eq with ha | rfl
  · have hs : sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα ha).ne'
    have hc : up w b * down w b = -(sin α)^2 := by
      rw [up_down hw.ne', htr]
      nlinarith [Real.cos_sq_add_sin_sq α]
    have hn : ∀ n : ℕ, (state w b (2*n)).1 = up w b * sin ((n : ℝ)*α) / sin α ∧
        (state w b (2*n)).2 = cos ((n : ℝ)*α) := by
      intro n
      induction n with
      | zero => simp [state]
      | succ n ih =>
        rw [cell_state hw.ne', htr, Nat.cast_succ, add_mul, one_mul,
          Real.sin_add, Real.cos_add, ih.1, ih.2]
        constructor
        · dsimp
          field_simp
        · dsimp
          field_simp
          linear_combination sin (↑n*α) * hc
    rw [(hn k).1, hk, mul_zero, zero_div]
  · have hu : up w b = 0 := by
      have hh := tr_alt hw.ne' b
      rw [htr, Real.cos_pi] at hh
      have e : (cos w - b*(sin w/w)) * (cos w + b*(sin w/w)) = 0 := by
        linear_combination -hh/2
      have hp : 0 < cos w + b*(sin w/w) := by
        have := Real.cos_pos_of_mem_Ioo (show w ∈ Ioo (-(π/2)) (π/2) from
          ⟨by linarith [Real.pi_pos], hwp⟩)
        have := Real.sin_pos_of_pos_of_lt_pi hw (by linarith [Real.pi_pos])
        positivity
      have := (mul_eq_zero.mp e).resolve_right hp.ne'
      simp [up, this]
    have hn : ∀ n : ℕ, (state w b (2*n)).1 = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [cell_state hw.ne' b n, hu, ih]
    exact hn k

private noncomputable def coefficient (h b : ℝ) (x : ℝ) : ℝ :=
  2 * drift (b / h) ⌊x / h⌋₊

private lemma eigen {k : ℕ} (hk : 1 ≤ k) {h w b : ℝ} (hh : 0 < h)
    (hπ : h * (2 * (k : ℝ)) = π) (hw : 0 < w) (hwp : w < π/2)
    (hend : (state w b (2*k)).1 = 0) :
    ∃ u : ℝ → ℝ, IsDirichletEigenpair k (coefficient h b) ((w^2+b^2)/h^2) u := by
  let f : ℕ → ℝ → ℝ := fun n t => val w (drift b n) (state w b n) (t-n)
  let g : ℕ → ℝ → ℝ := fun n t => vel w (drift b n) (state w b n) (t-n)
  have he (n : ℕ) : ((n+1 : ℕ) : ℝ) - n = 1 := by push_cast; ring
  have hf (n : ℕ) : f n (n+1 : ℕ) = f (n+1) (n+1 : ℕ) := by
    simp only [f, he, sub_self]
    simp [val, state, step]
  have hg (n : ℕ) : g n (n+1 : ℕ) = g (n+1) (n+1 : ℕ) := by
    simp only [g, he, sub_self]
    simp [vel, state, step]
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (f n) (g n t) t := by
    simpa only [Function.comp_def, id_eq, f, g, mul_one] using
      (val_deriv hw.ne' (drift b n) (state w b n) (t-n)).comp t
        ((hasDerivAt_id t).sub_const (n : ℝ))
  have hdg (n : ℕ) (t : ℝ) : HasDerivAt (g n)
      (2*drift b n*g n t - (w^2+b^2)*f n t) t := by
    have e : drift b n ^ 2 = b^2 := by unfold drift; split <;> ring
    simpa only [Function.comp_def, id_eq, f, g, e, mul_one] using
      (vel_deriv hw.ne' (drift b n) (state w b n) (t-n)).comp t
        ((hasDerivAt_id t).sub_const (n : ℝ))
  have hgcont : Continuous (glue g (2*k)) :=
    glue_cont g hg (fun n => continuous_iff_continuousAt.mpr fun t => (hdg n t).continuousAt) _
  let u : ℝ → ℝ := fun x => glue f (2*k) (x/h)
  let u' : ℝ → ℝ := fun x => glue g (2*k) (x/h) / h
  have hscale (x : ℝ) : HasDerivAt (fun x : ℝ => x/h) (1/h) x :=
    (hasDerivAt_id x).div_const h
  have hp : π / h = (2 * k : ℕ) := by
    rw [div_eq_iff hh.ne', ← hπ]
    push_cast
    ring
  refine ⟨u, ?_, ?_, ?_, u', ?_, ?_, ?_⟩
  · have h₀ := glue_eq f hf (Nat.zero_le (2*k)) (x := 0) (by simp) (by simp)
    change glue f (2*k) (0/h) = 0
    rw [zero_div, h₀]
    simp [f, val, state]
  · have h₁ := glue_eq f hf (le_refl (2*k)) (x := ((2*k : ℕ) : ℝ)) le_rfl
      (by push_cast; linarith)
    change glue f (2*k) (π/h) = 0
    rw [hp, h₁]
    simpa [f, val] using hend
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpi : h / 2 < π := by
      rw [← hπ]
      nlinarith
    have hh2 : (h/2)/h = 1/2 := by field_simp
    have hu : glue f (2*k) (1/2) = f 0 (1/2) :=
      glue_eq f hf (Nat.zero_le (2*k)) (by norm_num) (by norm_num)
    refine ⟨h/2, ⟨by positivity, hpi⟩, ?_⟩
    rw [show u (h/2) = f 0 (1/2) by unfold u; rw [hh2, hu]]
    have hs : 0 < sin (w * (1/2)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have hpos : 0 < exp (drift b 0 * (1/2)) * (1/w * sin (w * (1/2))) :=
      mul_pos (exp_pos _) (mul_pos (by positivity) hs)
    simpa [f, val, state] using hpos.ne'
  · exact ((hgcont.comp (continuous_id.div_const h)).div_const h).continuousOn
  · intro x _
    simpa only [u, u', Function.comp_def, div_eq_mul_inv, one_mul] using
      (glue_deriv f g hf hg hd (2*k) (x/h)).comp x (hscale x)
  · intro r x hx
    let n : ℕ := r
    have hn : n ≤ 2*k := Nat.le_of_lt r.isLt
    have hx₀ : (n : ℝ) < x/h := by
      apply (lt_div_iff₀ hh).mpr
      have e : (n : ℝ) * h = (n : ℝ) * π / (2 * (k : ℝ)) := by
        have hk₀ : (2 * (k : ℝ)) ≠ 0 := by positivity
        rw [← hπ]
        field_simp
      rw [e]
      exact hx.1
    have hx₁ : x/h < (n+1 : ℕ) := by
      apply (div_lt_iff₀ hh).mpr
      have e : ((n+1 : ℕ) : ℝ) * h = ((n : ℝ)+1) * π / (2 * (k : ℝ)) := by
        have hk₀ : (2 * (k : ℝ)) ≠ 0 := by positivity
        rw [← hπ]
        push_cast
        field_simp
      rw [e]
      exact hx.2
    have hfloor : ⌊x/h⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hx₀.le)).mpr
      ⟨hx₀.le, by exact_mod_cast hx₁⟩
    have hfg : glue f (2*k) (x/h) = f n (x/h) := glue_eq f hf hn hx₀.le hx₁.le
    have hgg : glue g (2*k) (x/h) = g n (x/h) := glue_eq g hg hn hx₀.le hx₁.le
    have hnear : ∀ᶠ y in nhds x, y/h ∈ Ioo (n : ℝ) ((n+1 : ℕ) : ℝ) :=
      (continuous_id.div_const h).continuousAt.eventually (Ioo_mem_nhds hx₀ hx₁)
    have hd' := (((hdg n (x/h)).comp x (hscale x)).div_const h).congr_of_eventuallyEq
      (f₁ := u') (by
        filter_upwards [hnear] with y hy
        exact congrArg (fun z : ℝ => z/h) (glue_eq g hg hn hy.1.le hy.2.le))
    refine hd'.congr_deriv ?_
    have hsign : drift (b/h) n = drift b n / h := by unfold drift; split <;> ring
    dsimp [u, u']
    rw [hfg, hgg, coefficient, hfloor, hsign]
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_511698.main := by
  intro R hR C
  let a : ℝ := min (R/2) (1/8)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have haR : a ≤ R/2 := min_le_left _ _
  have ha8 : a ≤ 1/8 := min_le_right _ _
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2*(|C|+2*a^2+1)/a))
  have hk1 : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hk' : 1 ≤ k := by exact_mod_cast hk1.le
  have hkC : 2*(|C|+2*a^2+1) < (k : ℝ)*a :=
    (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hk)
  let h : ℝ := π / (2 * (k : ℝ))
  have hh : 0 < h := by dsimp [h]; positivity
  have hπ : h * (2 * (k : ℝ)) = π := by
    dsimp [h]
    field_simp
  have hhπ : h ≤ π/2 := by
    dsimp [h]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith [Real.pi_pos]
  let b := a*h
  have hb : 0 < b := mul_pos ha hh
  have hb8 : b ≤ h/8 := by
    dsimp [b]
    linarith [mul_le_mul_of_nonneg_right ha8 hh.le]
  let U := π/2 - b/4
  have hbU : b < U := by dsimp [U]; linarith [Real.pi_pos]
  have hUπ : U < π/2 := by dsimp [U]; linarith
  have hU : 0 < U := hb.trans hbU
  have hU2 : U < 2 := by linarith [Real.pi_lt_four]
  have hsinU : 1/2 ≤ sin U := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hUπ.le⟩
      (by dsimp [U]; linarith [Real.pi_pos])
  have hcosU : cos U ≤ b/4 := by
    dsimp [U]
    rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add]
    exact Real.sin_le (by positivity)
  have htrU : tr U b ≤ -1 := by
    have hc : cos U ≤ b*(sin U/U) := by
      calc
        cos U ≤ b/4 := hcosU
        _ ≤ b*(sin U/U) := by
          have hs : (1/4 : ℝ) ≤ sin U/U := (le_div_iff₀ hU).mpr (by linarith)
          linarith [mul_le_mul_of_nonneg_left hs hb.le]
    have hc0 : 0 ≤ cos U := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hUπ.le⟩
    rw [tr_alt hU.ne']
    have hs := pow_le_pow_left₀ hc0 hc 2
    rw [mul_pow] at hs
    linarith
  have htrb : cos (2*h) ≤ tr b b := by
    have hs0 : 0 ≤ sin b := (Real.sin_pos_of_pos_of_lt_pi hb (by linarith [Real.pi_pos])).le
    have hs : h/2 ≤ sin h := by
      have hp : (1/2 : ℝ) ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
      have hp' := mul_le_mul_of_nonneg_right hp hh.le
      linarith [Real.mul_le_sin hh.le hhπ]
    have hsb : sin b ≤ sin h / 2 := by linarith [Real.sin_le hb.le]
    have hsq := pow_le_pow_left₀ hs0 hsb 2
    have ht : tr b b = 1 - 4 * sin b ^ 2 := by
      unfold tr
      field_simp
      <;> ring
    rw [ht, Real.cos_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq h, sq_nonneg (sin h)]
  let α : Fin k → ℝ := fun j => ((j.val+1 : ℕ) : ℝ) * (2*h)
  have hαlo (j : Fin k) : 2*h ≤ α j := by
    have hj : (1 : ℝ) ≤ ((j.val+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
    dsimp [α]
    nlinarith [mul_le_mul_of_nonneg_right hj (show 0 ≤ 2*h by positivity)]
  have hαhi (j : Fin k) : α j ≤ π := by
    have hj : ((j.val+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast j.isLt
    dsimp [α]
    rw [← hπ]
    nlinarith [mul_le_mul_of_nonneg_right hj (show 0 ≤ 2*h by positivity)]
  have hαpos (j : Fin k) : 0 < α j := (by positivity : 0 < 2*h).trans_le (hαlo j)
  have hroot (j : Fin k) : ∃ w ∈ Icc b U, tr w b = cos (α j) := by
    have hcont : ContinuousOn (fun w : ℝ => tr w b) (Icc b U) := by
      unfold tr
      exact continuousOn_const.sub (((continuous_id.pow 2).continuousOn.add continuousOn_const).const_mul 2 |>.mul
        ((Real.continuous_sin.continuousOn.div continuous_id.continuousOn
          (fun w hw => (hb.trans_le hw.1).ne')).pow 2))
    apply intermediate_value_Icc' hbU.le hcont
    refine ⟨htrU.trans (Real.neg_one_le_cos _), ?_⟩
    exact (Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
      ⟨(hαpos j).le, hαhi j⟩ (hαlo j)).trans htrb
  choose w hw hwt using hroot
  have hwp (j : Fin k) : 0 < w j := hb.trans_le (hw j).1
  let μ : Fin k → ℝ := fun j => ((w j)^2+b^2)/h^2
  have hba : b/h = a := by dsimp [b]; field_simp
  refine ⟨k, coefficient h b, μ, hk', ?_, ?_, ?_⟩
  · intro x
    unfold coefficient
    rw [hba]
    unfold drift
    split <;> rw [abs_mul] <;> norm_num [abs_of_pos ha] <;> linarith
  · intro i j hij
    change ((w i)^2+b^2)/h^2 = ((w j)^2+b^2)/h^2 at hij
    have hs : (w i)^2 = (w j)^2 := by
      field_simp at hij
      linarith
    have he : w i = w j := by
      have hm : (w i - w j)*(w i+w j) = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (add_pos (hwp i) (hwp j)).ne')
    have hed : cos (α i) = cos (α j) := by rw [← hwt i, ← hwt j, he]
    have hαe := Real.strictAntiOn_cos.injOn
      (show α i ∈ Icc 0 π from ⟨(hαpos i).le, hαhi i⟩)
      (show α j ∈ Icc 0 π from ⟨(hαpos j).le, hαhi j⟩) hed
    apply Fin.ext
    have he' : ((i.val+1 : ℕ) : ℝ) = ((j.val+1 : ℕ) : ℝ) := by
      exact mul_right_cancel₀ (show 2*h ≠ 0 by positivity) hαe
    exact_mod_cast (show (i.val : ℝ) = j.val by push_cast at he'; linarith)
  · intro j
    have hwu : w j ≤ U := (hw j).2
    have hwπ : w j < π/2 := hwu.trans_lt hUπ
    refine ⟨by dsimp [μ]; positivity, ?_, ?_⟩
    · have hkw : w j / h ≤ (k : ℝ) - a/4 := by
        apply (div_le_iff₀ hh).mpr
        have hUe : U = ((k : ℝ)-a/4)*h := by dsimp [U, b]; linarith [hπ]
        exact hwu.trans_eq hUe
      have hsq := pow_le_pow_left₀ (div_nonneg (hwp j).le hh.le) hkw 2
      have hμ : μ j = (w j / h)^2 + a^2 := by
        dsimp [μ]
        rw [add_div, ← div_pow, ← div_pow, hba]
      rw [hμ]
      nlinarith [le_abs_self C, sq_nonneg a]
    · apply eigen hk' hh hπ (hwp j) hwπ
      apply state_end (hwp j) hwπ hb (hwt j) _ (hαpos j) (hαhi j)
      have e : (k : ℝ)*α j = ((j.val+1 : ℕ) : ℝ)*π := by
        dsimp [α]
        rw [← hπ]
        ring
      rw [e, Real.sin_nat_mul_pi]
