import OMAStatements.S_mo_471592

open Set Filter MeasureTheory Topology
open OMA.S_mo_471592

private def quadratic (t x : ℝ) : ℝ := -x ^ 2 + t * x

private theorem quadratic_smooth (t : ℝ) : ContDiff ℝ 2 (quadratic t) := by
  unfold quadratic
  fun_prop

-- adapted from `quadratic_deriv` in proofs/DeGiorgi.DeGiorgi_two.lean
private theorem quadratic_deriv (t x : ℝ) : deriv (quadratic t) x = -2 * x + t := by
  apply HasDerivAt.deriv
  unfold quadratic
  apply ((hasDerivAt_pow 2 x).neg.add ((hasDerivAt_id' x).const_mul t)).congr_deriv
  simp

private theorem quadratic_deriv_deriv (t x : ℝ) :
    deriv (deriv (quadratic t)) x = -2 := by
  have hd : deriv (quadratic t) = fun y => -2 * y + t := funext (quadratic_deriv t)
  rw [hd]
  simp

private theorem quadratic_sobolev (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) :
    SobolevConverges (fun n => quadratic (t n)) (quadratic 0) := by
  intro k hk
  have ht2 : Tendsto (fun n => (t n) ^ 2) atTop (𝓝 0) := by
    simpa using ht.pow 2
  interval_cases k
  · have h (n : ℕ) :
        (∫ x in interval, (iteratedDeriv 0 (quadratic (t n)) x -
          iteratedDeriv 0 (quadratic 0) x) ^ 2) =
        (t n) ^ 2 * (∫ x in interval, x ^ 2) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      simp only [iteratedDeriv_zero, quadratic]
      ring
    simpa only [h, zero_mul] using ht2.mul_const (∫ x in interval, x ^ 2)
  · have h (n : ℕ) :
        (∫ x in interval, (iteratedDeriv 1 (quadratic (t n)) x -
          iteratedDeriv 1 (quadratic 0) x) ^ 2) =
        (t n) ^ 2 * (∫ _ in interval, (1 : ℝ)) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      simp only [iteratedDeriv_one, quadratic_deriv]
      ring
    simpa only [h, zero_mul] using ht2.mul_const (∫ _ in interval, (1 : ℝ))
  · have h (s : ℝ) : iteratedDeriv 2 (quadratic s) = fun _ => (-2 : ℝ) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact funext (quadratic_deriv_deriv s)
    simpa only [h, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

-- Adding a vanishing linear term moves the quadratic's maximum into the open interval.
theorem OMA.solution : type_of% @OMA.S_mo_471592.main := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨quadratic 0, (fun n => quadratic (t n)), (fun n => (t n / 2) ^ 2), 0,
    quadratic_smooth 0, (fun n => quadratic_smooth (t n)), ?_,
    quadratic_sobolev t ht, ?_, ?_, ?_⟩
  · intro x _ _
    rw [quadratic_deriv_deriv]
    norm_num
  · intro n
    refine ⟨t n / 2, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · dsimp [t]
      positivity
    · have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have h : t n ≤ 1 := by
        dsimp [t]
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · rw [quadratic_deriv]
      ring
    · rw [quadratic_deriv_deriv]
      norm_num
    · unfold quadratic
      ring
  · simpa using (ht.div_const 2).pow 2
  · have hempty : indexOneValues (quadratic 0) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, ⟨hx, hd, _⟩, _⟩
      rw [quadratic_deriv] at hd
      linarith [hx.1]
    simp [hempty]
