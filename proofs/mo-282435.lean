import OMAStatements.S_mo_282435

namespace OMA.Disproof_mo_282435

private lemma norm_add_nat_mul_eq {f : ℂ → ℂ} {a : ℂ}
    (h : ∀ w, ‖f (w + a)‖ = ‖f w‖) (n : ℕ) (w : ℂ) :
    ‖f (w + (n : ℂ) * a)‖ = ‖f w‖ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show w + ((n : ℂ) + 1) * a = (w + (n : ℂ) * a) + a by ring, h, ih]

private lemma norm_add_int_smul_eq {f : ℂ → ℂ} {a : ℂ}
    (h : ∀ w, ‖f (w + a)‖ = ‖f w‖) (k : ℤ) (w : ℂ) :
    ‖f (w + (k : ℂ) * a)‖ = ‖f w‖ := by
  cases k with
  | ofNat n =>
    simpa using norm_add_nat_mul_eq h n w
  | negSucc n =>
    have hsub : ∀ u, ‖f (u + (-a))‖ = ‖f u‖ := fun u => by
      have hu := (h (u + (-a))).symm
      rwa [neg_add_cancel_right] at hu
    have hk : ((Int.negSucc n : ℤ) : ℂ) * a = ((n + 1 : ℕ) : ℂ) * (-a) := by
      push_cast
      ring
    rw [hk]
    exact norm_add_nat_mul_eq hsub (n + 1) w

end OMA.Disproof_mo_282435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282435.main) := by
  intro h
  obtain ⟨f, hf_diff, hf_ne, hf_eq⟩ := h 0 (1 / 2)
  have hf_one : ∀ w, f (w + 1) = f w := by
    intro w
    have h1 := hf_eq false w
    simpa [OMA.S_mo_282435.mult] using h1
  have hf_I : ∀ w, f (w + Complex.I) = -f w := by
    intro w
    have h1 := hf_eq true w
    simp only [OMA.S_mo_282435.mult, ↓reduceIte, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h1
    have h2 : -(2 * ↑Real.pi * Complex.I * (1 / 2 : ℂ)) = -(↑Real.pi * Complex.I) := by ring
    rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I] at h1
    simpa using h1
  have hnorm_one : ∀ w, ‖f (w + 1)‖ = ‖f w‖ := fun w => by rw [hf_one]
  have hnorm_I : ∀ w, ‖f (w + Complex.I)‖ = ‖f w‖ := fun w => by rw [hf_I, norm_neg]
  let K : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let g : ℝ × ℝ → ℂ := fun p => f (p.1 + p.2 * Complex.I)
  have hg_cont : Continuous g :=
    hf_diff.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    let a : ℤ := ⌊z.re⌋
    let b : ℤ := ⌊z.im⌋
    let x : ℝ := Int.fract z.re
    let y : ℝ := Int.fract z.im
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg z.re, (Int.fract_lt_one z.re).le⟩
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg z.im, (Int.fract_lt_one z.im).le⟩
    have hz : z = ((x : ℂ) + y * Complex.I) + (a : ℂ) * 1 + (b : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [a, x, Int.fract_add_floor]
      · simp [b, y, Int.fract_add_floor]
    rw [hz, OMA.Disproof_mo_282435.norm_add_int_smul_eq hnorm_I b,
      OMA.Disproof_mo_282435.norm_add_int_smul_eq hnorm_one a]
    exact hC (x, y) ⟨hx, hy⟩
  have hconst : f (0 + Complex.I) = f 0 := hf_diff.apply_eq_apply_of_bounded hbdd (0 + Complex.I) 0
  rw [hf_I 0] at hconst
  have h0 : f 0 = 0 := by
    have : 2 * f 0 = 0 := by linear_combination -hconst
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  exact hf_ne 0 h0
