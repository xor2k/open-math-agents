import OMAStatements.S_mo_425001

open Metric

/-- The entire family `sin (π p z)` has slices with arbitrarily many distinct
zeros in the closed unit disk, while each of those slices is nonzero somewhere in the disk. -/
theorem OMA.solution : type_of% @OMA.S_mo_425001.main := by
  intro h
  let V := ball (0 : ℂ) 2
  let U := closedBall (0 : ℂ) 1
  let f : ℂ × (Fin 1 → ℂ) → ℂ :=
    fun x => Complex.sin (x.1 * x.2 0 * (Real.pi : ℂ))
  have hf : AnalyticOnNhd ℂ f (V ×ˢ Set.univ) := by
    intro x _
    have hcoord : AnalyticAt ℂ (fun y : ℂ × (Fin 1 → ℂ) => y.2 0) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt x.2).comp
        analyticAt_snd
    exact Complex.analyticAt_sin.comp ((analyticAt_fst.mul hcoord).mul analyticAt_const)
  obtain ⟨m, c₁, c₂, Q, hc₁, _, hdegree, happrox⟩ :=
    h V U 1 isOpen_ball isBounded_ball (isConnected_ball (by norm_num))
      (isCompact_closedBall _ _) (closedBall_subset_ball (by norm_num)) Nat.one_pos f hf
  let d : ℝ := (m : ℝ) + 1
  have hd : 0 < d := by
    dsimp [d]
    positivity
  let p : Fin 1 → ℂ := fun _ => (d : ℂ)
  let z (t : ℝ) : ℂ := ((t / d : ℝ) : ℂ)
  have hz (t : ℝ) (ht : 0 ≤ t) (htd : t ≤ d) : z t ∈ U := by
    change dist ((t / d : ℝ) : ℂ) 0 ≤ 1
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ht hd.le)]
    exact (div_le_one hd).mpr htd
  have hfz (t : ℝ) : f (z t, p) = Complex.sin ((t : ℂ) * (Real.pi : ℂ)) := by
    change Complex.sin (((t / d : ℝ) : ℂ) * (d : ℂ) * (Real.pi : ℂ)) = _
    rw [Complex.ofReal_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  let roots (i : Fin (m + 1)) := z (i : ℕ)
  have hinj : Function.Injective roots := by
    intro i j hij
    apply Fin.ext
    have heq : ((i : ℕ) : ℝ) / d = ((j : ℕ) : ℝ) / d :=
      Complex.ofReal_injective hij
    exact_mod_cast (div_left_inj' hd.ne').mp heq
  have hroot (i : Fin (m + 1)) : (Q p).eval (roots i) = 0 := by
    have hi : ((i : ℕ) : ℝ) ≤ d := by
      dsimp [d]
      exact_mod_cast i.isLt.le
    have hlower := (happrox (roots i) (hz (i : ℕ) (by positivity) hi) p).1
    have hzero : f (roots i, p) = 0 := by
      change f (z (i : ℕ), p) = 0
      rw [hfz, Complex.ofReal_natCast, Complex.sin_nat_mul_pi]
    rw [hzero, norm_zero] at hlower
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hlower hc₁) (norm_nonneg _))
  have hQ : Q p = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj hroot
      (by simpa using Nat.lt_succ_of_le (hdegree p))
  have hhalf : (1 / 2 : ℝ) ≤ d := by
    dsimp [d]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hvalue : f (z (1 / 2), p) = 1 := by
    rw [hfz]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, Complex.sin_pi_div_two]
  have hupper := (happrox (z (1 / 2)) (hz (1 / 2) (by norm_num) hhalf) p).2
  rw [hQ, hvalue] at hupper
  norm_num at hupper
