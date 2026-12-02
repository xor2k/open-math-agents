import OMAStatements.S_mo_476117

open Matrix
open OMA.S_mo_476117
open scoped Matrix.Norms.L2Operator

namespace OMA.Mo476117

-- As in proofs/mo-247291.lean, the identities for the two-by-two matrices follow
-- by expanding their entries.
private theorem rotation_mul_adjoint (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    rotation c s * (rotation c s)ᴴ = 1 := by
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring_nf <;> linear_combination hc

private theorem norm_projectionGap (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ‖projectionGap c s‖ = |s| := by
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  let R : Block := !![(s : ℂ), -(c : ℂ); -(c : ℂ), -(s : ℂ)]
  have hgap : projectionGap c s = (s : ℂ) • R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projectionGap, rotation, projector, R, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply] <;> ring_nf
    linear_combination hc
  have hR : Rᴴ * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      ring_nf <;> linear_combination hc
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self R
  rw [hR, norm_one] at hnorm
  have hnormR : ‖R‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [pow_two] using hnorm.symm
  rw [hgap, norm_smul, Complex.norm_real, Real.norm_eq_abs, hnormR, mul_one]

private theorem norm_phaseGap (c s : ℝ) (z : ℂ) (h : c ^ 2 + s ^ 2 = 1) :
    ‖phaseGap c s z‖ = |s| * ‖z - 1‖ := by
  have hgap : phaseGap c s z = (z - 1) • projectionGap c s := by
    simp only [phaseGap, phase, projectionGap, mul_add, add_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, rotation_mul_adjoint c s h, smul_sub,
      add_sub_add_left_eq_sub]
  rw [hgap, norm_smul, norm_projectionGap c s h, mul_comm]

private theorem cosine_sq_add_sine_sq (n : ℕ) : cosine n ^ 2 + sine n ^ 2 = 1 := by
  have hs₀ : 0 ≤ sine n := by
    unfold sine
    positivity
  have hs₁ : sine n ≤ 1 := by
    rw [sine, div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hs : sine n ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ hs₀ zero_le_one).2 hs₁
  rw [cosine, Real.sq_sqrt (sub_nonneg.mpr hs), sub_add_cancel]

private theorem norm_evolutionGap (n : ℕ) (t : ℝ) :
    ‖evolutionGap n t‖ =
      ‖Complex.exp (Complex.I * (↑((n + 1 : ℝ) ^ 2 * t) : ℂ)) - 1‖ / (n + 1 : ℝ) := by
  rw [evolutionGap, norm_phaseGap _ _ _ (cosine_sq_add_sine_sq n), sine,
    abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul]

private theorem norm_evolutionGap_le (n : ℕ) (t : ℝ) :
    ‖evolutionGap n t‖ ≤ Real.sqrt (2 * |t|) := by
  let a : ℝ := n + 1
  let d : ℝ := ‖Complex.exp (Complex.I * (↑(a ^ 2 * t) : ℂ)) - 1‖
  have ha : 0 < a := by
    dsimp [a]
    positivity
  -- The chord is bounded by both the diameter and its arc length.
  have h₂ : d ≤ 2 := by
    calc
      d ≤ ‖Complex.exp (Complex.I * (↑(a ^ 2 * t) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [Complex.norm_exp_I_mul_ofReal, norm_one]
        norm_num
  have ht : d ≤ a ^ 2 * |t| := by
    calc
      d ≤ ‖a ^ 2 * t‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = a ^ 2 * |t| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg a)]
  rw [norm_evolutionGap]
  change d / a ≤ _
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos ha)]
  calc
    d ^ 2 = d * d := pow_two d
    _ ≤ 2 * (a ^ 2 * |t|) := mul_le_mul h₂ ht (norm_nonneg _) (by norm_num)
    _ = _ := by ring

private theorem norm_generatorGap (n : ℕ) : ‖generatorGap n‖ = (n + 1 : ℝ) := by
  have ha : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [generatorGap, norm_smul, norm_projectionGap _ _ (cosine_sq_add_sine_sq n),
    sine, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by positivity)]
  field_simp

private theorem norm_evolutionGap_pi (n : ℕ) :
    ‖evolutionGap n (Real.pi / (n + 1 : ℝ) ^ 2)‖ = 2 / (n + 1 : ℝ) := by
  have ha : (n + 1 : ℝ) ≠ 0 := by positivity
  have htime : (n + 1 : ℝ) ^ 2 * (Real.pi / (n + 1 : ℝ) ^ 2) = Real.pi := by
    field_simp
  rw [norm_evolutionGap, htime, mul_comm Complex.I, Complex.exp_pi_mul_I]
  norm_num [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring]

end OMA.Mo476117

open OMA.Mo476117 in
theorem OMA.solution : type_of% @OMA.S_mo_476117.main := by
  refine ⟨norm_phaseGap, norm_evolutionGap_le, fun n => ⟨norm_generatorGap n, norm_evolutionGap_pi n⟩,
    fun t => ciSup_le (fun n => norm_evolutionGap_le n t), ?_⟩
  intro C η _ hη
  -- At t = π / a² the ratio of the block gap to t is 2a / π.
  obtain ⟨n, hn⟩ := exists_nat_gt (max (Real.pi / η) (C * Real.pi / 2))
  let a : ℝ := n + 1
  have ha₁ : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have hna : (n : ℝ) ≤ a := le_add_of_nonneg_right zero_le_one
  have hsmall : Real.pi / η < a := ((le_max_left _ _).trans_lt hn).trans_le hna
  have hlarge : C * Real.pi / 2 < a := ((le_max_right _ _).trans_lt hn).trans_le hna
  let t : ℝ := Real.pi / a ^ 2
  have ht : t < η := (div_lt_iff₀ (sq_pos_of_pos ha)).2 <| calc
    Real.pi < a * η := (div_lt_iff₀ hη).1 hsmall
    _ ≤ a ^ 2 * η := mul_le_mul_of_nonneg_right (le_self_pow₀ ha₁ (by decide)) hη.le
    _ = η * a ^ 2 := mul_comm _ _
  have hbounded : BddAbove (Set.range fun k : ℕ => ‖evolutionGap k t‖) := by
    refine ⟨Real.sqrt (2 * |t|), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact norm_evolutionGap_le k t
  refine ⟨t, div_pos Real.pi_pos (sq_pos_of_pos ha), ht, ?_⟩
  calc
    C * t = C * Real.pi / a ^ 2 := (mul_div_assoc _ _ _).symm
    _ < 2 / a := by
      apply (div_lt_div_iff₀ (sq_pos_of_pos ha) ha).2
      have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hlarge
      calc
        C * Real.pi * a < (a * 2) * a := mul_lt_mul_of_pos_right h ha
        _ = 2 * a ^ 2 := by ring
    _ = ‖evolutionGap n t‖ := (norm_evolutionGap_pi n).symm
    _ ≤ uniformGap t := le_ciSup hbounded n
