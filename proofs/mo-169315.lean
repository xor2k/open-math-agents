import OMAStatements.S_mo_169315

open OMA.S_mo_169315

namespace Mo169315

noncomputable def rad (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

noncomputable def P : MvPolynomial (Fin 2) ℝ :=
  -MvPolynomial.X 1 + MvPolynomial.X 0 *
    (1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))

noncomputable def Q : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.X 1 *
    (1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))

@[simp] lemma evalP (p : ℝ × ℝ) : evalPoly P p = -p.2 + p.1 * (1 - rad p) := by
  simp [evalPoly, P, rad]

@[simp] lemma evalQ (p : ℝ × ℝ) : evalPoly Q p = p.1 + p.2 * (1 - rad p) := by
  simp [evalPoly, Q, rad]

noncomputable def f (p : ℝ × ℝ) : ℝ := rad p / 2

lemma smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
  unfold f rad
  fun_prop

lemma realTrig (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = a ∧ Real.sin t = b := by
  have ha₁ : -1 ≤ a := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
  have ha₂ : a ≤ 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have hc := Real.cos_arccos ha₁ ha₂
  have hs : Real.sin (Real.arccos a) ^ 2 = b ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.arccos a)]
  have he : Real.sin (Real.arccos a) = b ∨ Real.sin (Real.arccos a) = -b := by
    have hh : (Real.sin (Real.arccos a) - b) * (Real.sin (Real.arccos a) + b) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · exact Or.inl (sub_eq_zero.mp hh)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hh)
  rcases he with he | he
  · exact ⟨_, hc, he⟩
  · exact ⟨-Real.arccos a, by simpa, by simp [he]⟩

noncomputable def circle : Set (ℝ × ℝ) := {p | rad p = 1}

noncomputable def path (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)

@[simp] lemma pathRad (t : ℝ) : rad (path t) = 1 := by
  simp [rad, path]

lemma pathImage : Set.range path = circle := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact pathRad t
  · intro hp
    obtain ⟨t, h₁, h₂⟩ := realTrig p.1 p.2 hp
    exact ⟨t, Prod.ext h₁ h₂⟩

lemma circlePeriodic : IsPeriodicOrbit P Q circle := by
  refine ⟨path, 2 * Real.pi, by positivity, ?_, ?_, ?_, pathImage.symm⟩
  · intro t
    exact Prod.ext (Real.cos_add_two_pi t) (Real.sin_add_two_pi t)
  · intro t
    have hvec : polyVecField P Q (path t) = (-Real.sin t, Real.cos t) := by
      simp [polyVecField, show (path t).1 = Real.cos t from rfl,
        show (path t).2 = Real.sin t from rfl]
    rw [hvec]
    exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  · intro t h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [polyVecField, pathRad] at h₁ h₂
    have hr := pathRad t
    simp [rad, h₁, h₂] at hr

lemma radiusDeriv {c : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt c (polyVecField P Q (c t)) t) :
    HasDerivAt (fun s => rad (c s)) (2 * rad (c t) * (1 - rad (c t))) t := by
  have hx : HasDerivAt (fun s => (c s).1) (polyVecField P Q (c t)).1 t := by
    simpa using h.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun s => (c s).2) (polyVecField P Q (c t)).2 t := by
    simpa using h.hasFDerivAt.snd.hasDerivAt
  convert (hx.pow 2).add (hy.pow 2) using 1 <;>
    first | rfl | (simp [polyVecField, rad]; ring)

lemma periodicRadius {c : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic c T)
    (hd : ∀ t, HasDerivAt c (polyVecField P Q (c t)) t)
    (hn : ∀ t, polyVecField P Q (c t) ≠ (0, 0)) :
    ∀ t, rad (c t) = 1 := by
  let g : ℝ → ℝ := fun t => (rad (c t) - 1) ^ 2
  have hg (t : ℝ) : HasDerivAt g (-4 * rad (c t) * (rad (c t) - 1)^2) t := by
    convert ((radiusDeriv (hd t)).sub_const 1).pow 2 using 1 <;>
      first | rfl | ring
  have hmono : Antitone g := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hg t).differentiableAt
    · intro t
      rw [(hg t).deriv]
      have hr : 0 ≤ rad (c t) := by unfold rad; positivity
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  intro t
  have hflat : ∀ s ∈ Set.Ioo (t - T) (t + T), g s = g t := by
    intro s hs
    have he₁ : g (t - T) = g t := by
      have hh := hp (t - T)
      rw [sub_add_cancel] at hh
      simp [g, hh]
    have he₂ : g (t + T) = g t := by simp [g, hp t]
    exact le_antisymm (he₁ ▸ hmono hs.1.le) (he₂ ▸ hmono hs.2.le)
  have hz : HasDerivAt g 0 t := by
    apply (hasDerivAt_const t (g t)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by linarith : t - T < t) (by linarith : t < t + T)]
      with s hs
    exact hflat s hs
  have he := (hg t).unique hz
  have hr : rad (c t) ≠ 0 := by
    intro h
    have h₁ : (c t).1 = 0 := by unfold rad at h; nlinarith [sq_nonneg (c t).2]
    have h₂ : (c t).2 = 0 := by unfold rad at h; nlinarith [sq_nonneg (c t).1]
    apply hn t
    simp [polyVecField, h₁, h₂]
  rcases mul_eq_zero.mp he with he | he
  · rcases mul_eq_zero.mp he with he | he
    · norm_num at he
    · exact (hr he).elim
  · have hh : rad (c t) - 1 = 0 := by nlinarith
    exact sub_eq_zero.mp hh

lemma orbitOnCircle {c : ℝ → ℝ × ℝ}
    (hr : ∀ t, rad (c t) = 1)
    (hd : ∀ t, HasDerivAt c (polyVecField P Q (c t)) t) :
    Set.range c = circle := by
  let a : ℝ → ℝ := fun t => (c t).1 * Real.cos t + (c t).2 * Real.sin t
  let b : ℝ → ℝ := fun t => (c t).2 * Real.cos t - (c t).1 * Real.sin t
  have hx (t : ℝ) : HasDerivAt (fun s => (c s).1) (-(c t).2) t := by
    simpa [polyVecField, hr t] using (hd t).hasFDerivAt.fst.hasDerivAt
  have hy (t : ℝ) : HasDerivAt (fun s => (c s).2) (c t).1 t := by
    simpa [polyVecField, hr t] using (hd t).hasFDerivAt.snd.hasDerivAt
  have ha (t : ℝ) : HasDerivAt a 0 t := by
    convert ((hx t).mul (Real.hasDerivAt_cos t)).add
      ((hy t).mul (Real.hasDerivAt_sin t)) using 1 <;> first | rfl | ring
  have hb (t : ℝ) : HasDerivAt b 0 t := by
    convert ((hy t).mul (Real.hasDerivAt_cos t)).sub
      ((hx t).mul (Real.hasDerivAt_sin t)) using 1 <;> first | rfl | ring
  have hca (t : ℝ) : a t = a 0 :=
    is_const_of_deriv_eq_zero (fun s => (ha s).differentiableAt) (fun s => (ha s).deriv) t 0
  have hcb (t : ℝ) : b t = b 0 :=
    is_const_of_deriv_eq_zero (fun s => (hb s).differentiableAt) (fun s => (hb s).deriv) t 0
  obtain ⟨u, hu₁, hu₂⟩ := realTrig (c 0).1 (c 0).2 (hr 0)
  have hc (t : ℝ) : c t = path (t + u) := by
    have hh₁ := hca t
    have hh₂ := hcb t
    simp [a, b, ← hu₁, ← hu₂] at hh₁ hh₂
    have hi := Real.sin_sq_add_cos_sq t
    apply Prod.ext
    · change (c t).1 = Real.cos (t + u)
      rw [Real.cos_add]
      linear_combination Real.cos t * hh₁ - Real.sin t * hh₂ - (c t).1 * hi
    · change (c t).2 = Real.sin (t + u)
      rw [Real.sin_add]
      linear_combination Real.sin t * hh₁ + Real.cos t * hh₂ - (c t).2 * hi
  rw [← pathImage]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + u, (hc t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t - u, by rw [hc, sub_add_cancel]⟩

lemma circleLimit : IsLimitCycle P Q circle := by
  refine ⟨circlePeriodic, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
  rintro γ ⟨c, T, hT, hp, hd, hn, rfl⟩ _
  exact orbitOnCircle (periodicRadius hT hp hd hn) hd

lemma liftDeriv {g : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt g v t) :
    HasDerivAt (fun s => (g s : ℂ)) (v : ℂ) t := by
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h

noncomputable def cx (p : ℝ × ℝ) : ℂ := p.1
noncomputable def cy (p : ℝ × ℝ) : ℂ := p.2

@[simp] lemma partialX_const (z : ℂ) : partialX (fun _ => z) = fun _ => 0 := by
  funext p
  simp [partialX]

@[simp] lemma partialY_const (z : ℂ) : partialY (fun _ => z) = fun _ => 0 := by
  funext p
  simp [partialY]

@[simp] lemma fx : partialX (ofRealFn f) = cx := by
  funext p
  have h : HasDerivAt (fun s : ℝ => (s ^ 2 + p.2 ^ 2) / 2) p.1 p.1 := by
    convert (((hasDerivAt_id p.1).pow 2).add_const (p.2 ^ 2)).div_const 2 using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  exact (liftDeriv h).deriv

@[simp] lemma fy : partialY (ofRealFn f) = cy := by
  funext p
  have h : HasDerivAt (fun s : ℝ => (p.1 ^ 2 + s ^ 2) / 2) p.2 p.2 := by
    convert (((hasDerivAt_id p.2).pow 2).const_add (p.1 ^ 2)).div_const 2 using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  exact (liftDeriv h).deriv

@[simp] lemma cxx : partialX cx = fun _ => 1 := by
  funext p
  simpa [partialX, cx] using (liftDeriv (hasDerivAt_id p.1)).deriv

@[simp] lemma cxy : partialY cx = fun _ => 0 := by
  funext p
  simp [partialY, cx]

@[simp] lemma cyx : partialX cy = fun _ => 0 := by
  funext p
  simp [partialX, cy]

@[simp] lemma cyy : partialY cy = fun _ => 1 := by
  funext p
  simpa [partialY, cy] using (liftDeriv (hasDerivAt_id p.2)).deriv

lemma py (p : ℝ × ℝ) :
    partialY (ofRealFn (evalPoly P)) p = ((-1 - 2 * p.1 * p.2 : ℝ) : ℂ) := by
  have h : HasDerivAt (fun s : ℝ => -s + p.1 * (1 - (p.1 ^ 2 + s ^ 2)))
      (-1 - 2 * p.1 * p.2) p.2 := by
    convert (hasDerivAt_id p.2).neg.add
      (HasDerivAt.const_mul p.1 (((hasDerivAt_id p.2).pow 2).const_add (p.1 ^ 2) |>.const_sub 1))
      using 1 <;> first | rfl | (simp only [id_eq]; ring)
  simpa [partialY, ofRealFn, rad] using (liftDeriv h).deriv

lemma qx (p : ℝ × ℝ) :
    partialX (ofRealFn (evalPoly Q)) p = ((1 - 2 * p.1 * p.2 : ℝ) : ℂ) := by
  have h : HasDerivAt (fun s : ℝ => s + p.2 * (1 - (s ^ 2 + p.2 ^ 2)))
      (1 - 2 * p.1 * p.2) p.1 := by
    convert (hasDerivAt_id p.1).add
      (HasDerivAt.const_mul p.2 (((hasDerivAt_id p.1).pow 2).add_const (p.2 ^ 2) |>.const_sub 1))
      using 1 <;> first | rfl | (simp only [id_eq]; ring)
  simpa [partialX, ofRealFn, rad] using (liftDeriv h).deriv

@[simp] lemma iterateXZero (n : ℕ) :
    partialX^[n] (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, partialX_const, ih]

@[simp] lemma iterateYZero (n : ℕ) :
    partialY^[n] (fun _ : ℝ × ℝ => (0 : ℂ)) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, partialY_const, ih]

lemma mixedLinear {A : ℝ × ℝ → ℂ} {a b : ℂ}
    (hx : partialX A = fun _ => a) (hy : partialY A = fun _ => b)
    {m n : ℕ} (hmn : 2 ≤ m + n) :
    mixedPartial m n A = fun _ => 0 := by
  rcases n with _ | (_ | n)
  · rcases m with _ | (_ | m)
    · omega
    · omega
    · simp [mixedPartial, Function.iterate_succ_apply, hx]
  · cases m with
    | zero => omega
    | succ m => simp [mixedPartial, Function.iterate_succ_apply, hy]
  · simp [mixedPartial, Function.iterate_succ_apply, hy]

lemma starLinearRight {A : ℝ × ℝ → ℂ} {a b : ℂ}
    (hx : partialX A = fun _ => a) (hy : partialY A = fun _ => b)
    (B : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar A B p = A p * B p +
      (Complex.I / 2) * (a * partialY B p - b * partialX B p) := by
  rw [moyalStar, tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, moyalBidiff, mixedPartial, hx, hy]; ring
  · intro k hk
    have hk' : 2 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [moyalBidiff, Finset.sum_eq_zero, mul_zero]
    intro j hj
    have hj' : j ≤ k := by simpa using hj
    rw [mixedLinear hx hy (m := k - j) (n := j) (by omega)]
    simp

lemma starLinearLeft {A : ℝ × ℝ → ℂ} {a b : ℂ}
    (hx : partialX A = fun _ => a) (hy : partialY A = fun _ => b)
    (B : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar B A p = B p * A p +
      (Complex.I / 2) * (partialX B p * b - partialY B p * a) := by
  rw [moyalStar, tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, moyalBidiff, mixedPartial, hx, hy]; ring
  · intro k hk
    have hk' : 2 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [moyalBidiff, Finset.sum_eq_zero, mul_zero]
    intro j hj
    have hj' : j ≤ k := by simpa using hj
    rw [mixedLinear hx hy (m := j) (n := k - j) (by omega)]
    simp

lemma rightIm (p : ℝ × ℝ) : (moyalActionRight P Q f p).im = -1 := by
  rw [moyalActionRight, fx, fy, starLinearRight cxx cxy, starLinearRight cyx cyy, py, qx]
  simp [cx, cy, ofRealFn, Complex.mul_im]; ring

lemma leftIm (p : ℝ × ℝ) : (moyalActionLeft P Q f p).im = 1 := by
  rw [moyalActionLeft, fx, fy, starLinearLeft cxx cxy, starLinearLeft cyx cyy, py, qx]
  simp [cx, cy, ofRealFn, Complex.mul_im]; ring

end Mo169315

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169315.main) := by
  intro h
  rcases h with h | h
  · obtain ⟨p, _, hp⟩ := h Mo169315.P Mo169315.Q Mo169315.circle Mo169315.f
      Mo169315.circleLimit Mo169315.smooth
    have hi := Mo169315.rightIm p
    rw [hp, Complex.zero_im] at hi
    norm_num at hi
  · obtain ⟨p, _, hp⟩ := h Mo169315.P Mo169315.Q Mo169315.circle Mo169315.f
      Mo169315.circleLimit Mo169315.smooth
    have hi := Mo169315.leftIm p
    rw [hp, Complex.zero_im] at hi
    norm_num at hi
