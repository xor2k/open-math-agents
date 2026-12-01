import OMAStatements.S_mo_266213

open MeasureTheory Set OMA.S_mo_266213

private theorem integral_cos_half_int {z : ℤ} (hz : z ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((z : ℝ) / 2 * t)) = 0 := by
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [intervalIntegral.integral_comp_mul_left Real.cos (div_ne_zero hz' two_ne_zero),
    integral_cos]
  have hpi : (z : ℝ) / 2 * (2 * Real.pi) = z * Real.pi := by ring
  simp [hpi, Real.sin_int_mul_pi]

private theorem angular_orthogonal {m n : ℕ} (hmn : m ≠ n) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((m : ℝ) / 2 * t) * Real.cos ((n : ℝ) / 2 * t)) = 0 := by
  let d : ℤ := (m : ℤ) - (n : ℤ)
  let s : ℤ := (m : ℤ) + (n : ℤ)
  have hd : d ≠ 0 := by
    dsimp [d]
    omega
  have hs : s ≠ 0 := by
    dsimp [s]
    omega
  have hInt (z : ℤ) : IntervalIntegrable (fun t : ℝ => Real.cos ((z : ℝ) / 2 * t))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  calc
    _ = ∫ t in (0 : ℝ)..(2 * Real.pi), (1 / 2) *
        (Real.cos ((d : ℝ) / 2 * t) + Real.cos ((s : ℝ) / 2 * t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      have hsub : (d : ℝ) / 2 * t = (m : ℝ) / 2 * t - (n : ℝ) / 2 * t := by
        push_cast [d]
        ring
      have hadd : (s : ℝ) / 2 * t = (m : ℝ) / 2 * t + (n : ℝ) / 2 * t := by
        push_cast [s]
        ring
      rw [hsub, hadd, ← Real.two_mul_cos_mul_cos]
      ring
    _ = 0 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hInt d) (hInt s),
        integral_cos_half_int hd, integral_cos_half_int hs, add_zero, mul_zero]

private theorem radial_orthogonal {a v : ℝ} (ha : 0 < a) (B : Radial a v)
    {m n : ℕ} (hmn : m ≠ n) : (∫ r in (0 : ℝ)..a, r * B.R m r * B.R n r) = 0 := by
  let W : ℝ → ℝ := fun r => r * (deriv (B.R m) r * B.R n r - B.R m r * deriv (B.R n) r)
  let c : ℝ := B.k n ^ 2 - B.k m ^ 2
  have hderiv (r : ℝ) (hr : r ∈ Ioo 0 a) :
      HasDerivAt W (c * (r * B.R m r * B.R n r)) r := by
    have h := ((B.ode m r hr).mul (B.smooth n r hr).hasDerivAt).sub
      ((B.smooth m r hr).hasDerivAt.mul (B.ode n r hr))
    convert h using 1 <;> try rfl
    · funext t
      simp only [W, Pi.mul_apply, Pi.sub_apply]
      ring
    · dsimp [c]
      ring
  have hcont : ContinuousOn W (Icc 0 a) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · subst r
      exact B.flux m n
    rcases eq_or_lt_of_le hr.2 with h' | h'
    · subst r
      exact continuousWithinAt_id.mul
        (((B.edge m).mul (B.cont n a ⟨ha.le, le_rfl⟩)).sub
          ((B.cont m a ⟨ha.le, le_rfl⟩).mul (B.edge n)))
    · exact (hderiv r ⟨h, h'⟩).continuousAt.continuousWithinAt
  have hweight : ContinuousOn (fun r : ℝ => c * (r * B.R m r * B.R n r)) (Icc 0 a) :=
    continuousOn_const.mul ((continuousOn_id.mul (B.cont m)).mul (B.cont n))
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcont hderiv
    (hweight.intervalIntegrable_of_Icc ha.le)
  rw [intervalIntegral.integral_const_mul] at hzero
  have hc : c ≠ 0 := by
    intro heq
    have hs := (sq_eq_sq_iff_abs_eq_abs (B.k n) (B.k m)).mp (sub_eq_zero.mp heq)
    rw [abs_of_pos (B.pos n), abs_of_pos (B.pos m)] at hs
    exact hmn (B.inj hs.symm)
  apply (mul_eq_zero.mp ?_).resolve_left hc
  simpa [W, B.neumann] using hzero

theorem OMA.solution : type_of% @OMA.S_mo_266213.main := by
  intro a ha N _hN B
  dsimp only
  rintro ⟨p, m⟩ ⟨q, n⟩ hij
  unfold prodDisk
  calc
    _ = (∫ r in (0 : ℝ)..a, r * (B p).R m r * (B q).R n r) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((p : ℝ) / 2 * t) * Real.cos ((q : ℝ) / 2 * t)) := by
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = 0 := by
      by_cases hpq : p = q
      · subst q
        have hmn : m ≠ n := fun h => hij (congrArg (Prod.mk p) h)
        rw [radial_orthogonal ha (B p) hmn, zero_mul]
      · rw [angular_orthogonal hpq, mul_zero]
