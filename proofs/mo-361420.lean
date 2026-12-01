import OMAStatements.S_mo_361420

open Set
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_361420.main := by
  intro n U _ V K hV ε hε p _ f g hf hg hf₀ hg₀ t ht
  have htime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s * t ∈ Ioo (-ε) ε :=
    (convex_Ioo (-ε) ε).smul_mem_of_zero_mem ⟨neg_lt_zero.mpr hε, hε⟩ ht hs
  let d : ℝ → OMA.S_mo_361420.Space n := fun s => f (s * t) - g (s * t)
  let velocity : ℝ → OMA.S_mo_361420.Space n :=
    fun s => t • (V (f (s * t)) - V (g (s * t)))
  let energy : ℝ → ℝ := fun s => ‖d s‖ ^ 2
  let rate : ℝ := 2 * |t| * (K : ℝ)
  have henergy (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt energy (2 * ⟪d s, velocity s⟫_ℝ) s := by
    have hscale : HasDerivAt (fun r : ℝ => r * t) t s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const t
    have hdiff := (hf _ (htime s hs)).2.sub (hg _ (htime s hs)).2
    exact (hdiff.scomp s hscale).norm_sq
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      2 * ⟪d s, velocity s⟫_ℝ ≤ rate * energy s := by
    have hst := htime s hs
    have hlip : ‖V (f (s * t)) - V (g (s * t))‖ ≤ (K : ℝ) * ‖d s‖ := by
      simpa only [dist_eq_norm, d] using hV.dist_le_mul _ (hf _ hst).1 _ (hg _ hst).1
    have hvelocity : ‖velocity s‖ ≤ |t| * ((K : ℝ) * ‖d s‖) := by
      simpa only [velocity, norm_smul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left hlip (abs_nonneg t)
    calc
      2 * ⟪d s, velocity s⟫_ℝ ≤ 2 * (‖d s‖ * ‖velocity s‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two
      _ ≤ 2 * (‖d s‖ * (|t| * ((K : ℝ) * ‖d s‖))) := by gcongr
      _ = rate * energy s := by
        dsimp [rate, energy]
        ring
  let weighted : ℝ → ℝ := fun s => Real.exp (-rate * s) * energy s
  have hweighted (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt weighted
        (Real.exp (-rate * s) * (2 * ⟪d s, velocity s⟫_ℝ - rate * energy s)) s := by
    have hlinear : HasDerivAt (fun r : ℝ => -rate * r) (-rate) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-rate)
    have hproduct : HasDerivAt weighted
        (Real.exp (-rate * s) * (-rate) * energy s +
          Real.exp (-rate * s) * (2 * ⟪d s, velocity s⟫_ℝ)) s :=
      hlinear.exp.mul (henergy s hs)
    convert hproduct using 1
    ring
  have hanti : AntitoneOn weighted (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs => (hweighted s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hweighted s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hweighted s (interior_subset hs)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hbound s (interior_subset hs)))
  have h₀ : weighted 0 = 0 := by simp [weighted, energy, d, hf₀, hg₀]
  have hle : weighted 1 ≤ 0 :=
    (hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one).trans h₀.le
  have hprod : Real.exp (-rate) * ‖f t - g t‖ ^ 2 ≤ 0 := by
    simpa [weighted, energy, d] using hle
  have hsq : ‖f t - g t‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod (Real.exp_pos _)
  exact sub_eq_zero.mp (norm_eq_zero.mp ((sq_nonpos_iff _).mp hsq))
