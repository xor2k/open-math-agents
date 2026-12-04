import OMAStatements.S_mo_209414

open OMA.S_mo_209414

theorem OMA.solution : type_of% @OMA.S_mo_209414.main := by
  constructor
  · intro g hg
    have hall : ∀ b : ℝ × ℝ, GreenIdentity g b := by
      intro b f hf
      rcases hf with ⟨hf, hf0, hf1, hd0, hd1⟩
      have hd : ContDiff ℝ 1 (deriv f) := by
        first
        | exact hf.contDiff_deriv (by norm_num)
        | exact (contDiff_succ_iff_deriv.mp hf).2
        | exact?
      have hd' : ContDiff ℝ 0 (deriv (deriv f)) := by
        first
        | exact hd.contDiff_deriv (by norm_num)
        | exact (contDiff_succ_iff_deriv.mp hd).2
        | exact?
      have hg' : ContDiff ℝ 0 (deriv g) := by
        first
        | exact hg.contDiff_deriv (by norm_num)
        | exact (contDiff_succ_iff_deriv.mp hg).2
        | exact?
      have hF (x : ℝ) :
          HasDerivAt (fun y => deriv f y * g y)
            (deriv f x * deriv g x + deriv (deriv f) x * g x) x := by
        simpa [Pi.mul_def, add_comm] using
          (((hd.differentiable (by norm_num) x).hasDerivAt).mul
            ((hg.differentiable (by norm_num) x).hasDerivAt))
      have hc : Continuous
          (fun x => deriv f x * deriv g x + deriv (deriv f) x * g x) :=
        (hd.continuous.mul hg'.continuous).add (hd'.continuous.mul hg.continuous)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hF x) (hc.intervalIntegrable 0 1)]
      simp [hd0, hd1]
    refine ⟨hall, ⟨(0, 0), (1, 0), ?_, hall _, hall _⟩⟩
    intro h
    have hh := congrArg Prod.fst h
    norm_num at hh
  · intro N hN hC
    obtain ⟨C, hC, hbound⟩ := hC
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
    let u : ℝ → ℝ := fun x => x ^ n
    have hu : ContDiff ℝ ⊤ u := contDiff_id.pow n
    have hu1 : |u 1| = 1 := by simp [u]
    let d : ℝ := (n : ℝ) + n + 1
    have hd : 0 < d := by dsimp [d]; positivity
    have hi : (∫ x in (0 : ℝ)..1, (u x) ^ 2) = 1 / d := by
      simp only [u, pow_two, ← pow_add]
      rw [integral_pow]
      simp [d, Nat.cast_add]
    have hle : 1 ≤ C * Real.sqrt (1 / d) := by
      have h := (hbound u hu).trans (mul_le_mul_of_nonneg_left (hN u hu) hC)
      rwa [hu1, hi] at h
    have hnonneg : 0 ≤ C * Real.sqrt (1 / d) := zero_le_one.trans hle
    have hsq : 1 ≤ (C * Real.sqrt (1 / d)) ^ 2 := by
      simpa only [one_mul, pow_two] using (mul_le_mul hle hle zero_le_one hnonneg)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_one_div] at hsq
    have hh := (le_div_iff₀ hd).mp hsq
    dsimp [d] at hh
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    linarith
