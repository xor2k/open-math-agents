import OMAStatements.S_mo_110304

open OMA.S_mo_110304

-- In Ghosh's binormal formula for the angle, both endpoint projections of a planar chord vanish.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) := by
  intro h
  let θ (s : ℝ) := (s ^ 2 + s) / 2
  let T (s : ℝ) : V := ![Real.cos (θ s), Real.sin (θ s), 0]
  let N (s : ℝ) : V := ![-Real.sin (θ s), Real.cos (θ s), 0]
  let B (_ : ℝ) : V := ![0, 0, 1]
  let κ (s : ℝ) := s + 1 / 2
  let τ (_ : ℝ) : ℝ := 0
  have phaseDeriv (s : ℝ) : HasDerivAt θ (κ s) s := by
    exact ((((hasDerivAt_id s).pow 2).add (hasDerivAt_id s)).div_const 2).congr_deriv (by
      dsimp [κ]
      ring)
  -- The trigonometric pair derivative follows TheWaler's Erdos36.erdos_36.variants.lower.lean.
  have trigDeriv (a b s : ℝ) :
      HasDerivAt (fun t => a * Real.cos (θ t) + b * Real.sin (θ t))
        ((-a * Real.sin (θ s) + b * Real.cos (θ s)) * κ s) s := by
    exact (((phaseDeriv s).cos.const_mul a).add ((phaseDeriv s).sin.const_mul b)).congr_deriv
      (by ring)
  have frame : Frenet 1 T N B κ τ := by
    intro s hs
    have hs₀ : 0 ≤ s := hs.1
    refine ⟨by dsimp [κ]; linarith, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dot, Fin.sum_univ_three, T, ← pow_two, Real.cos_sq_add_sin_sq]
    · simp [dot, Fin.sum_univ_three, N, ← pow_two]
    · simp [dot, Fin.sum_univ_three, T, N, mul_comm]
    · funext i
      fin_cases i
      · simp [B, cross, T, N]
      · simp [B, cross, T, N]
      · simp [B, cross, T, N, ← pow_two, mul_neg, sub_neg_eq_add, Real.cos_sq_add_sin_sq]
    · intro i
      fin_cases i
      · exact ⟨by simpa [T, N, neg_mul, mul_neg, mul_comm] using trigDeriv 1 0 s,
          by simpa [N, T, τ, neg_mul, mul_neg, mul_comm] using trigDeriv 0 (-1) s,
          by simpa [B, τ] using hasDerivAt_const s (0 : ℝ)⟩
      · exact ⟨by simpa [T, N, mul_comm] using trigDeriv 0 1 s,
          by simpa [N, T, τ, neg_mul, mul_neg, mul_comm] using trigDeriv 1 0 s,
          by simpa [B, τ] using hasDerivAt_const s (0 : ℝ)⟩
      · exact ⟨by simpa [T, N] using hasDerivAt_const s (0 : ℝ),
          by simpa [N, T, B, τ] using hasDerivAt_const s (0 : ℝ),
          by simpa [B, τ] using hasDerivAt_const s (1 : ℝ)⟩
  have cosPos (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < Real.cos (θ s) := by
    have hs₀ : 0 ≤ s := hs.1
    have hs₁ : s ≤ 1 := hs.2
    have hπ := Real.pi_gt_three
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · dsimp [θ]
      nlinarith [sq_nonneg s]
    · dsimp [θ]
      nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hs₁)]
  have chordPos : 0 < ∫ s in (0 : ℝ)..1, Real.cos (θ s) := by
    refine intervalIntegral.integral_pos zero_lt_one (by unfold θ; fun_prop) ?_ ?_
    · exact fun s hs => (cosPos s ⟨hs.1.le, hs.2⟩).le
    · exact ⟨0, by simp, by simp [θ]⟩
  have chordNe : chord 1 T ≠ 0 := by
    intro hz
    have hzero := congrFun hz 0
    change (∫ s in (0 : ℝ)..1, Real.cos (θ s)) = 0 at hzero
    exact chordPos.ne' hzero
  have projection (s : ℝ) : dot (B s) (chord 1 T) = 0 := by
    simp [dot, Fin.sum_univ_three, B, chord, T]
  have curvatureMono : MonotoneOn κ (Set.Icc 0 1) :=
    fun _ _ _ _ hst => add_le_add_left hst _
  have torsionMono : MonotoneOn τ (Set.Icc 0 1) := fun _ _ _ _ _ => le_rfl
  have constant := (h 1 T N B κ τ zero_lt_one frame curvatureMono torsionMono chordNe).2
    (by simp only [projection]) 1 (by simp)
  norm_num [κ] at constant
