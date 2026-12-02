import OMAStatements.S_mo_357575

open Matrix

namespace OMA.S_mo_357575

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem phase_zero : phase 0 = 1 := by
  simp [phase]

private theorem phase_neg (s : ℝ) : phase (-s) = star (phase s) := by
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj]
  simp

private theorem angle_neg (t : ℝ) : angle (-t) = -angle t := by
  unfold angle
  ring

private theorem sample_neg (t : ℝ) : sample (-t) = (sample t)ᴴ := by
  simp only [sample, angle_neg, phase_neg, diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  fin_cases i <;> simp

end OMA.S_mo_357575

open OMA.S_mo_357575

theorem OMA.solution : type_of% @OMA.S_mo_357575.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    refine ⟨sample_neg t, ?_⟩
    rw [← sample_neg t, ← diagonal_one]
    simp only [sample, diagonal_mul_diagonal, angle_neg]
    apply congrArg diagonal
    funext i
    fin_cases i <;> simp [← phase_add, phase_zero]
  · intro t s
    exact (commute_diagonal _ _).eq
  · have h₁ : angle 1 = 0 := by norm_num [angle]
    have h₂ : angle 2 = Real.pi := by norm_num [angle]
    have hπ : phase Real.pi = -1 := by
      simpa only [phase, mul_comm Complex.I] using Complex.exp_pi_mul_I
    rintro ⟨c, hc⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hc
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hc
    have hc₁ : 1 = c := by simpa [sample] using h00
    subst c
    norm_num [sample, h₁, h₂, phase_zero, hπ] at h11
  · intro X _ n W hdiv hdet hmul x y
    obtain ⟨z, rfl⟩ := hdiv x
    obtain ⟨a, _, ha⟩ := hmul z y
    obtain ⟨b, hb, hba⟩ := hmul y z
    rw [add_comm y z] at hba
    let c : ℂ := a / b
    have hc : W z * W y = c • (W y * W z) := by
      rw [ha, hba, smul_smul, div_mul_cancel₀ _ hb]
    have hc_pow : c ^ (n + 1) = 1 := by
      have h := congrArg Matrix.det hc.symm
      simp only [det_smul, Fintype.card_fin, det_mul] at h
      exact mul_right_cancel₀ (mul_ne_zero (hdet y) (hdet z)) (by
        simpa only [one_mul, mul_comm (W z).det (W y).det] using h)
    have hcomm (k : ℕ) :
        W ((k + 1) • z) * W y = c ^ (k + 1) • (W y * W ((k + 1) • z)) := by
      induction k with
      | zero => simpa only [Nat.zero_add, one_nsmul, pow_one] using hc
      | succ k ih =>
        rw [succ_nsmul z (k + 1)]
        obtain ⟨d, hd, hprod⟩ := hmul ((k + 1) • z) z
        have hscaled : (W ((k + 1) • z) * W z) * W y =
            c ^ (k + 1 + 1) • (W y * (W ((k + 1) • z) * W z)) := by
          calc
            (W ((k + 1) • z) * W z) * W y = c • ((W ((k + 1) • z) * W y) * W z) := by
              rw [mul_assoc, hc, mul_smul_comm, mul_assoc]
            _ = _ := by
              rw [ih, smul_mul_assoc, smul_smul, mul_assoc, pow_succ' c (k + 1)]
        apply (IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr hd)).mp
        simpa only [hprod, smul_mul_assoc, mul_smul_comm, smul_comm (c ^ (k + 1 + 1)) d]
          using hscaled
    simpa only [hc_pow, one_smul] using hcomm n
  · intro X A _ _ _ q W hadd₁ hadd₂ hmul x y
    have hangle : q x x / 2 + (q y y / 2 + q x y) =
        (q x y - q y x) / 2 + q (x + y) (x + y) / 2 := by
      rw [hadd₁, hadd₂ x x y, hadd₂ y x y]
      ring
    simp only [gauge]
    rw [smul_mul_assoc, mul_smul_comm, hmul]
    simp only [smul_smul, ← phase_add, hangle]
