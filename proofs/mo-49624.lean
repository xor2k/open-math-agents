import OMAStatements.S_mo_49624

open OMA.S_mo_49624
open scoped Matrix

private theorem combination_hermitian {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (w : Fin k → ℝ) :
    (combination A w).IsHermitian := by
  unfold Matrix.IsHermitian combination
  simp [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (hA _).eq]

private theorem energy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ energy A x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem energy_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → ℂ) : energy A x = 0 ↔ A *ᵥ x = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      h i (Finset.mem_univ _)
    simpa using hi
  · intro h
    simp [energy, h]

private theorem continuous_energy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Continuous (energy A) := by
  unfold energy
  apply continuous_finsetSum
  intro i _
  simp only [Matrix.mulVec, dotProduct]
  exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).norm.pow 2

private theorem energy_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (r : ℝ) (x : Fin n → ℂ) : energy A (r • x) = r ^ 2 * energy A x := by
  rw [energy, energy, Matrix.mulVec_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, mul_pow, Real.norm_eq_abs, sq_abs]

theorem OMA.solution : type_of% @OMA.S_mo_49624.main := by
  constructor
  · intro n k A hA
    constructor
    · rintro ⟨w, hw, hu⟩
      refine ⟨w, 1, hw, one_pos, ?_⟩
      rw [Matrix.mem_unitaryGroup_iff, (combination_hermitian A hA w).star_eq] at hu
      simpa using hu
    · rintro ⟨w, t, hw, ht, hsq⟩
      let r : ℝ := (Real.sqrt t)⁻¹
      have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr ht)
      have hr_sq : r * r * t = 1 := by
        change (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * t = 1
        rw [← sq, inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
      have hr_sq_complex : (r : ℂ) * (r : ℂ) * (t : ℂ) = 1 := by
        exact_mod_cast hr_sq
      have hscale : combination A (fun i => r * w i) = (r : ℂ) • combination A w := by
        simp [combination, Finset.smul_sum, Complex.ofReal_mul, mul_smul]
      refine ⟨fun i => r * w i, fun i => mul_pos hr (hw i), ?_⟩
      rw [Matrix.mem_unitaryGroup_iff, (combination_hermitian A hA _).star_eq, hscale,
        Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul, hr_sq_complex, one_smul]
  · intro n p q P N
    constructor
    · intro h
      by_cases hzero : ∀ x : Fin n → ℂ, x = 0
      · exact ⟨fun x _ => hzero x, 0, le_rfl, zero_lt_one,
          fun x => by simp [hzero x, energy]⟩
      have hP : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x := by
        intro x hx
        exact (energy_nonneg N x).trans_lt (sub_pos.mp (h x hx))
      refine ⟨fun x hx => by
        by_contra hn
        exact (hP x hn).ne' ((energy_eq_zero_iff P x).mpr hx), ?_⟩
      let S := Metric.sphere (0 : Fin n → ℂ) 1
      have onSphere (x : Fin n → ℂ) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
        have hn := norm_pos_iff.mpr hx
        simp [S, norm_smul, inv_mul_cancel₀ hn.ne']
      have hS : S.Nonempty := by
        push Not at hzero
        obtain ⟨x, hx⟩ := hzero
        exact ⟨_, onSphere x hx⟩
      have sphere_ne_zero (x : Fin n → ℂ) (hx : x ∈ S) : x ≠ 0 := by
        rintro rfl
        simp [S] at hx
      have hcontinuous : ContinuousOn (fun x => energy N x / energy P x) S :=
        (continuous_energy N).continuousOn.div (continuous_energy P).continuousOn
          (fun x hx => (hP x (sphere_ne_zero x hx)).ne')
      obtain ⟨y, hy, hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn hS hcontinuous
      refine ⟨energy N y / energy P y, div_nonneg (energy_nonneg N y) (energy_nonneg P y),
        (div_lt_one (hP y (sphere_ne_zero y hy))).mpr (sub_pos.mp (h y (sphere_ne_zero y hy))),
        ?_⟩
      intro x
      by_cases hx : x = 0
      · simp [hx, energy]
      let r : ℝ := ‖x‖⁻¹
      have hbound := hmax (onSphere x hx)
      have hscaled := (div_le_iff₀ (hP (r • x) (sphere_ne_zero _ (onSphere x hx)))).mp hbound
      rw [energy_smul, energy_smul, mul_left_comm (energy N y / energy P y)] at hscaled
      exact le_of_mul_le_mul_left hscaled (sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)))
    · rintro ⟨hinj, ρ, _, hρ, hbound⟩ x hx
      have hp : 0 < energy P x := by
        refine lt_of_le_of_ne (energy_nonneg P x) ?_
        exact fun h => hx (hinj x ((energy_eq_zero_iff P x).mp h.symm))
      exact sub_pos.mpr ((hbound x).trans_lt (by simpa using mul_lt_mul_of_pos_right hρ hp))
