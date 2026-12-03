import OMAStatements.S_mo_485209

namespace OMA.S_mo_485209_proof

open OMA.S_mo_485209

lemma continuous_phase_integrand (Ω : ℝ) :
    Continuous (fun s : ℝ => Complex.I * (Real.cos (Ω * s) : ℂ)) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

lemma hasDerivAt_phase (Ω t : ℝ) :
    HasDerivAt (phase Ω) (Complex.I * (Real.cos (Ω * t) : ℂ)) t := by
  have hc := continuous_phase_integrand Ω
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt

lemma continuous_phase (Ω : ℝ) : Continuous (phase Ω) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_phase Ω t).continuousAt

lemma continuous_forcing (k : ℝ) : Continuous (forcing k) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))

lemma step_zero_of_nonpos (Ω Γ d k : ℝ) : ∀ (n : ℕ) {t : ℝ}, t ≤ 0 → step Ω Γ d k n t = 0
  | 0, _, _ => rfl
  | n + 1, t, ht => by
      simp only [step, max_eq_right ht, intervalIntegral.integral_same, mul_zero]

lemma continuous_step (Ω Γ d k : ℝ) : ∀ n : ℕ, Continuous (step Ω Γ d k n)
  | 0 => continuous_const
  | n + 1 => by
      have hg : Continuous (fun s : ℝ =>
          Complex.exp (phase Ω s) * (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d))) :=
        (Complex.continuous_exp.comp (continuous_phase Ω)).mul
          ((continuous_forcing k).sub (continuous_const.mul ((continuous_step Ω Γ d k n).comp (continuous_id.sub continuous_const))))
      have hint : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u,
          Complex.exp (phase Ω s) * (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d))) :=
        continuous_iff_continuousAt.mpr fun u =>
          (intervalIntegral.integral_hasDerivAt_right
            (hg.intervalIntegrable 0 u)
            (hg.stronglyMeasurableAtFilter _ _)
            hg.continuousAt).continuousAt
      exact (Complex.continuous_exp.comp (continuous_phase Ω).neg).mul
        (hint.comp (continuous_id.max continuous_const))

lemma step_eq_of_le {Ω Γ d k : ℝ} (hd : 0 < d) :
    ∀ {n m : ℕ}, n ≤ m → ∀ {t : ℝ}, t ≤ (n : ℝ) * d → step Ω Γ d k m t = step Ω Γ d k n t
  | 0, m, _, t, ht => by
      have h0 : t ≤ 0 := by simpa using ht
      rw [step_zero_of_nonpos Ω Γ d k m h0, step_zero_of_nonpos Ω Γ d k 0 h0]
  | n + 1, 0, hnm, _, _ => by omega
  | n + 1, m + 1, hnm, t, ht => by
      have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
      simp only [step]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      have hmax : max t 0 ≤ ((n + 1 : ℕ) : ℝ) * d :=
        max_le ht (mul_nonneg (Nat.cast_nonneg _) hd.le)
      have hs_le : s ≤ ((n + 1 : ℕ) : ℝ) * d := by
        rw [Set.uIcc_of_le (le_max_right t 0)] at hs
        exact hs.2.trans hmax
      have hsd : s - d ≤ (n : ℝ) * d := by
        push_cast at hs_le
        linarith
      dsimp only
      rw [step_eq_of_le hd hnm' hsd]

lemma solution_eq_step {Ω Γ d k : ℝ} (hd : 0 < d) {M : ℕ} {t : ℝ}
    (htM : t ≤ (M : ℝ) * d) :
    solution Ω Γ d k t = step Ω Γ d k (M + 1) t := by
  unfold solution
  have hceil_le : ⌈t / d⌉₊ ≤ M := Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr htM)
  have hle_ceil : t ≤ (⌈t / d⌉₊ + 1 : ℕ) * d := by
    have h1 : t / d ≤ (⌈t / d⌉₊ : ℝ) := Nat.le_ceil (t / d)
    have h2 : t ≤ (⌈t / d⌉₊ : ℝ) * d := (div_le_iff₀ hd).mp h1
    push_cast
    linarith
  exact (step_eq_of_le hd (Nat.succ_le_succ hceil_le) hle_ceil).symm

lemma hasDerivWithinAt_step_succ (Ω Γ d k : ℝ) (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (step Ω Γ d k (M + 1))
      (-(Complex.I * (Real.cos (Ω * t) : ℂ)) * step Ω Γ d k (M + 1) t -
        (Γ : ℂ) * step Ω Γ d k M (t - d) + forcing k t)
      (Set.Ici 0) t := by
  let g : ℝ → ℂ := fun s =>
    Complex.exp (phase Ω s) * (forcing k s - (Γ : ℂ) * step Ω Γ d k M (s - d))
  have hg_cont : Continuous g :=
    (Complex.continuous_exp.comp (continuous_phase Ω)).mul
      ((continuous_forcing k).sub (continuous_const.mul ((continuous_step Ω Γ d k M).comp (continuous_id.sub continuous_const))))
  let G : ℝ → ℂ := fun u => ∫ s in (0 : ℝ)..u, g s
  have hG : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _)
      hg_cont.continuousAt
  have hexp : HasDerivAt (fun s => Complex.exp (-phase Ω s))
      (Complex.exp (-phase Ω t) * -(Complex.I * (Real.cos (Ω * t) : ℂ))) t :=
    (hasDerivAt_phase Ω t).neg.cexp
  have hprod : HasDerivAt (fun s => Complex.exp (-phase Ω s) * G s)
      ((Complex.exp (-phase Ω t) * -(Complex.I * (Real.cos (Ω * t) : ℂ))) * G t +
        Complex.exp (-phase Ω t) * g t) t :=
    hexp.mul hG
  have hval : (Complex.exp (-phase Ω t) * -(Complex.I * (Real.cos (Ω * t) : ℂ))) * G t +
      Complex.exp (-phase Ω t) * g t =
      -(Complex.I * (Real.cos (Ω * t) : ℂ)) * step Ω Γ d k (M + 1) t -
        (Γ : ℂ) * step Ω Γ d k M (t - d) + forcing k t := by
    have hstep : step Ω Γ d k (M + 1) t = Complex.exp (-phase Ω t) * G t := by
      simp only [step, max_eq_left ht, G, g]
    rw [hstep]
    simp only [g]
    have hcancel : Complex.exp (-phase Ω t) * Complex.exp (phase Ω t) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc
      Complex.exp (-phase Ω t) * -(Complex.I * ↑(Real.cos (Ω * t))) * G t +
          Complex.exp (-phase Ω t) * (Complex.exp (phase Ω t) * (forcing k t - ↑Γ * step Ω Γ d k M (t - d)))
        = -(Complex.I * ↑(Real.cos (Ω * t))) * (Complex.exp (-phase Ω t) * G t) +
            (Complex.exp (-phase Ω t) * Complex.exp (phase Ω t)) * (forcing k t - ↑Γ * step Ω Γ d k M (t - d)) := by ring
      _ = -(Complex.I * ↑(Real.cos (Ω * t))) * (Complex.exp (-phase Ω t) * G t) -
            ↑Γ * step Ω Γ d k M (t - d) + forcing k t := by rw [hcancel]; ring
  rw [← hval]
  refine hprod.hasDerivWithinAt.congr (fun s hs => ?_) ?_
  · simp only [step, max_eq_left (Set.mem_Ici.mp hs), G, g]
  · simp only [step, max_eq_left ht, G, g]

lemma solution_solves {Ω Γ d k : ℝ} (hd : 0 < d) :
    Solves Ω Γ d k (solution Ω Γ d k) := by
  refine ⟨?_, ?_⟩
  · rw [solution_eq_step hd (by simp : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) * d)]
    exact step_zero_of_nonpos Ω Γ d k 1 le_rfl
  · intro t ht
    have ht0 : 0 ≤ t := ht
    let M : ℕ := ⌈(t + 1) / d⌉₊
    have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (div_pos (by linarith) hd)
    have ht1_le : t + 1 ≤ (M : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil ((t + 1) / d))
    have h_ev : solution Ω Γ d k =ᶠ[nhdsWithin t (Set.Ici 0)] step Ω Γ d k (M + 1) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (lt_add_one t))] with s _ hs1
      exact solution_eq_step hd (hs1.le.trans ht1_le)
    have hsol_t : solution Ω Γ d k t = step Ω Γ d k (M + 1) t :=
      solution_eq_step hd (by linarith)
    have hderiv := (hasDerivWithinAt_step_succ Ω Γ d k M ht0).congr_of_eventuallyEq h_ev hsol_t
    rw [← hsol_t] at hderiv
    have hdelay : step Ω Γ d k M (t - d) = if d ≤ t then solution Ω Γ d k (t - d) else 0 := by
      split_ifs with hdt
      · have htdM : t - d ≤ ((M - 1 : ℕ) : ℝ) * d := by
          rw [Nat.cast_sub hM_pos, Nat.cast_one]
          linarith
        rw [solution_eq_step hd htdM, Nat.sub_add_cancel hM_pos]
      · exact step_zero_of_nonpos Ω Γ d k M (sub_nonpos.mpr (le_of_not_ge hdt))
    rwa [hdelay] at hderiv

lemma solves_eq_on_Icc {Ω Γ d k : ℝ} (hd : 0 < d) {f g : ℝ → ℂ}
    (hf : Solves Ω Γ d k f) (hg : Solves Ω Γ d k g) :
    ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * d), f t = g t
  | 0, t, ht => by
      simp only [Nat.cast_zero, zero_mul, Set.Icc_self, Set.mem_singleton_iff] at ht
      subst ht
      rw [hf.1, hg.1]
  | n + 1, t, ht => by
      have ih := solves_eq_on_Icc hd hf hg n
      let S : Set ℝ := Set.Icc 0 (((n + 1 : ℕ) : ℝ) * d)
      let h : ℝ → ℂ := fun s => Complex.exp (phase Ω s) * (f s - g s)
      have hderiv : ∀ s ∈ S, HasDerivWithinAt h 0 S s := by
        intro s hs
        have hs0 : s ∈ Set.Ici (0 : ℝ) := hs.1
        have hS_sub : S ⊆ Set.Ici 0 := fun x hx => hx.1
        have hfs := (hf.2 s hs0).mono hS_sub
        have hgs := (hg.2 s hs0).mono hS_sub
        have hdelay : (if d ≤ s then f (s - d) else 0) = if d ≤ s then g (s - d) else 0 := by
          split_ifs with hds
          · apply ih
            refine ⟨sub_nonneg.mpr hds, ?_⟩
            have hs_le := hs.2
            push_cast at hs_le
            linarith
          · rfl
        have hfg : HasDerivWithinAt (fun x => f x - g x)
            (-(Complex.I * (Real.cos (Ω * s) : ℂ)) * (f s - g s)) S s := by
          have hsub := hfs.sub hgs
          rw [hdelay] at hsub
          have heq :
              (-(Complex.I * (Real.cos (Ω * s) : ℂ)) * f s -
                  (Γ : ℂ) * (if d ≤ s then g (s - d) else 0) + forcing k s) -
                (-(Complex.I * (Real.cos (Ω * s) : ℂ)) * g s -
                  (Γ : ℂ) * (if d ≤ s then g (s - d) else 0) + forcing k s) =
                -(Complex.I * (Real.cos (Ω * s) : ℂ)) * (f s - g s) := by ring
          rwa [heq] at hsub
        have hexp : HasDerivWithinAt (fun x => Complex.exp (phase Ω x))
            (Complex.exp (phase Ω s) * (Complex.I * (Real.cos (Ω * s) : ℂ))) S s :=
          (hasDerivAt_phase Ω s).cexp.hasDerivWithinAt
        have hmul := hexp.mul hfg
        have heq0 :
            (Complex.exp (phase Ω s) * (Complex.I * (Real.cos (Ω * s) : ℂ))) * (f s - g s) +
              Complex.exp (phase Ω s) * (-(Complex.I * (Real.cos (Ω * s) : ℂ)) * (f s - g s)) = 0 := by
          ring
        rwa [heq0] at hmul
      have hS_uniq : UniqueDiffOn ℝ S :=
        uniqueDiffOn_Icc (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hd)
      have hconst : h t = h 0 :=
        (convex_Icc 0 (((n + 1 : ℕ) : ℝ) * d)).is_const_of_fderivWithin_eq_zero
          (fun s hs => (hderiv s hs).differentiableWithinAt)
          (fun s hs => by
            rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin (hS_uniq s hs)]
            simp)
          ht ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) hd.le⟩
      have h0 : h 0 = 0 := by simp [h, hf.1, hg.1]
      rw [h0] at hconst
      have hne : Complex.exp (phase Ω t) ≠ 0 := Complex.exp_ne_zero _
      exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left hne)

end OMA.S_mo_485209_proof

theorem OMA.solution : type_of% @OMA.S_mo_485209.main := by
  intro Ω Γ d k hd
  refine ⟨OMA.S_mo_485209_proof.solution_solves hd, ?_⟩
  intro f hf t ht
  have hsol := OMA.S_mo_485209_proof.solution_solves (Ω := Ω) (Γ := Γ) (k := k) hd
  exact OMA.S_mo_485209_proof.solves_eq_on_Icc hd hf hsol ⌈t / d⌉₊ t
    ⟨ht, (div_le_iff₀ hd).mp (Nat.le_ceil (t / d))⟩
