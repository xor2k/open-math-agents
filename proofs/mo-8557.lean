import OMAStatements.S_mo_8557

open Matrix Filter Topology

namespace OMA.P_mo_8557

open OMA.S_mo_8557

private theorem congruence_psd {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (B : Matrix (Fin m) (Fin n) ℝ) :
    (B * P * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same B

private theorem transpose_eq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) : Pᵀ = P := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.eq

section Riccati

variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
  (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)

private noncomputable def covariance (L : Matrix (Fin n) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :=
  (A - L * C) * P * (A - L * C)ᵀ + L * R * Lᵀ + Q

private theorem innovation_pos {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : (C * P * Cᵀ + R).PosDef :=
  hR.posSemidef_add (congruence_psd hP C)

private theorem complete_square {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (L : Matrix (Fin n) (Fin p) ℝ) :
    covariance A C Q R L P = riccatiOp A C Q R P +
      (L - kalmanGain A C R P) * (C * P * Cᵀ + R) * (L - kalmanGain A C R P)ᵀ := by
  let S := C * P * Cᵀ + R
  let K := kalmanGain A C R P
  have hS : S.PosDef := innovation_pos C R hP hR
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hK : K * S = A * P * Cᵀ :=
    Matrix.nonsing_inv_mul_cancel_right S (A * P * Cᵀ) hdet
  have hKt : S * Kᵀ = C * P * Aᵀ := by
    simpa only [transpose_mul, transpose_transpose, transpose_eq hS.isHermitian,
      transpose_eq hP.isHermitian, Matrix.mul_assoc] using congrArg Matrix.transpose hK
  change covariance A C Q R L P = A * P * Aᵀ - K * C * P * Aᵀ + Q +
    (L - K) * S * (L - K)ᵀ
  calc
    _ = A * P * Aᵀ - L * (C * P * Aᵀ) - (A * P * Cᵀ) * Lᵀ + L * S * Lᵀ + Q := by
      unfold covariance S
      simp only [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    _ = _ := by
      have hprod : A * P * Cᵀ * Kᵀ = K * C * P * Aᵀ := by
        rw [← hK, Matrix.mul_assoc, hKt]
        simp only [Matrix.mul_assoc]
      rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hK, Matrix.mul_assoc L S Kᵀ, hKt, hprod]
      abel

private theorem joseph {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) :
    riccatiOp A C Q R P = covariance A C Q R (kalmanGain A C R P) P := by
  simpa only [sub_self, Matrix.zero_mul, add_zero] using
    (complete_square A C Q R hP hR (kalmanGain A C R P)).symm

private theorem riccati_sub_Q_psd {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : (riccatiOp A C Q R P - Q).PosSemidef := by
  rw [joseph A C Q R hP hR, covariance, add_sub_cancel_right]
  exact (congruence_psd hP _).add (congruence_psd hR.posSemidef _)

private theorem riccati_psd {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (riccatiOp A C Q R P).PosSemidef := by
  simpa only [sub_add_cancel] using (riccati_sub_Q_psd A C Q R hP hR).add hQ

private theorem optimal {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (L : Matrix (Fin n) (Fin p) ℝ) :
    (covariance A C Q R L P - riccatiOp A C Q R P).PosSemidef := by
  rw [complete_square A C Q R hP hR, add_sub_cancel_left]
  exact congruence_psd (innovation_pos C R hP hR).posSemidef _

private theorem riccati_mono {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : P₁.PosSemidef) (h₂ : P₂.PosSemidef) (hR : R.PosDef)
    (h : (P₂ - P₁).PosSemidef) :
    (riccatiOp A C Q R P₂ - riccatiOp A C Q R P₁).PosSemidef := by
  let K := kalmanGain A C R P₂
  have hcov : (covariance A C Q R K P₂ - covariance A C Q R K P₁).PosSemidef := by
    convert congruence_psd h (A - K * C) using 1
    unfold covariance
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [joseph A C Q R h₂ hR]
  rw [← sub_add_sub_cancel (covariance A C Q R K P₂) (covariance A C Q R K P₁)]
  exact hcov.add (optimal A C Q R h₁ hR K)

end Riccati

section Lyapunov

variable {n : ℕ}

private abbrev energy (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :=
  v ⬝ᵥ (P *ᵥ v)

private theorem energy_sub (P Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    energy (P - Q) v = energy P v - energy Q v := by
  simp only [energy, Matrix.sub_mulVec, dotProduct_sub]

private theorem energy_smul (a : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    energy (a • P) v = a * energy P v := by
  simp only [energy, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem energy_congr (P B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    energy (Bᵀ * P * B) v = energy P (B *ᵥ v) := by
  simp only [energy, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  exact dotProduct_comm _ _

private theorem energy_nonneg {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (v : Fin n → ℝ) : 0 ≤ energy P v := by
  simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg v

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem scalar_lower {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (P - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨c, hc, h⟩ :=
      (CFC.exists_pos_algebraMap_le_iff hP.isHermitian.isSelfAdjoint).mpr
        (fun _ hx => hP.isStrictlyPositive.spectrum_pos hx)
    have h' : (P - algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c).PosSemidef :=
      Matrix.le_iff.mp h
    exact ⟨c, hc, by simpa only [Algebra.algebraMap_eq_smul_one] using h'⟩
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    refine ⟨1, zero_lt_one, ?_⟩
    rw [Subsingleton.elim (P - (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0]
    exact Matrix.PosSemidef.zero

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem scalar_upper {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) :
    ∃ b : ℝ, 0 ≤ b ∧ (b • (1 : Matrix (Fin n) (Fin n) ℝ) - P).PosSemidef := by
  obtain ⟨b, hb⟩ := (Set.finite_range hP.eigenvalues).bddAbove
  refine ⟨max 0 b, le_max_left _ _, ?_⟩
  have h : P ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (max 0 b) := by
    apply le_algebraMap_of_spectrum_le (ha := hP.isSelfAdjoint)
    intro x hx
    rw [hP.spectrum_real_eq_range_eigenvalues] at hx
    exact (hb hx).trans (le_max_right _ _)
  have := Matrix.le_iff.mp h
  simpa only [Algebra.algebraMap_eq_smul_one] using this

private theorem contract_covariance {F P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hD : (P - F * P * Fᵀ).PosDef) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (ρ • P - F * P * Fᵀ).PosSemidef := by
  obtain ⟨c, hc, hlow⟩ := scalar_lower hD
  obtain ⟨b, hb, hupp⟩ := scalar_upper hP.isHermitian
  let ε := min (1 / 2 : ℝ) (c / (b + 1))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hc (by positivity))
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεc : ε * (b + 1) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hcε : 0 ≤ c - ε * b := by linarith
  refine ⟨1 - ε, by linarith, by linarith, ?_⟩
  have h := (hlow.add (hupp.smul hε.le)).add
    (Matrix.PosSemidef.one.smul hcε :
      ((c - ε * b) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
  convert h using 1
  simp only [sub_smul, one_smul, smul_sub, smul_smul]
  abel

/-- The two Schur complements of the block matrix with diagonal blocks
`P` and `ρ • P⁻¹` give equivalent contraction inequalities. -/
private theorem contract_inverse {F P : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hP : P.PosDef) (hρ : 0 < ρ) (h : (ρ • P - F * P * Fᵀ).PosSemidef) :
    (ρ • P⁻¹ - Fᵀ * P⁻¹ * F).PosSemidef := by
  let H := ρ • P⁻¹
  have hH : H.PosDef := hP.inv.smul hρ
  have hdet := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hHi : H⁻¹ = ρ⁻¹ • P := by
    apply Matrix.inv_eq_right_inv
    change (ρ • P⁻¹) * (ρ⁻¹ • P) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul,
      Matrix.nonsing_inv_mul P hdet]
  let _ : Invertible P := hP.isUnit.invertible
  let _ : Invertible H := hH.isUnit.invertible
  have h' : (P - F * H⁻¹ * Fᴴ).PosSemidef := by
    rw [hHi, conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.smul_mul]
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul] using
      h.smul (inv_nonneg.mpr hρ.le)
  have hblock := (Matrix.PosDef.fromBlocks₂₂ P F hH).mpr h'
  simpa only [H, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.fromBlocks₁₁ F H hP).mp hblock

private theorem energy_pow_bound {F P : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : (ρ • P - Fᵀ * P * F).PosSemidef) (k : ℕ) (v : Fin n → ℝ) :
    energy P (F ^ k *ᵥ v) ≤ ρ ^ k * energy P v := by
  have hstep (w : Fin n → ℝ) : energy P (F *ᵥ w) ≤ ρ * energy P w := by
    have := energy_nonneg h w
    rw [energy_sub, energy_smul, energy_congr] at this
    exact sub_nonneg.mp this
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ' F, ← mulVec_mulVec, pow_succ' ρ, mul_assoc]
      exact (hstep _).trans (mul_le_mul_of_nonneg_left ih hρ)

private theorem coordinate_bound {P : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : (P - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (v : Fin n → ℝ) (i : Fin n) : c * (v i)^2 ≤ energy P v := by
  have hq := energy_nonneg h v
  simp only [energy_sub, energy_smul, energy, one_mulVec] at hq
  have hcoord : (v i)^2 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, pow_two]
    exact Finset.single_le_sum (f := fun j => v j * v j)
      (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_left hcoord hc).trans (sub_nonneg.mp hq)

private theorem powers_tendsto_zero {F P : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hP : P.PosDef) (hρ : 0 ≤ ρ) (hρlt : ρ < 1)
    (h : (ρ • P - Fᵀ * P * F).PosSemidef) :
    Tendsto (fun k : ℕ => F ^ k) atTop (𝓝 0) := by
  obtain ⟨c, hc, hlower⟩ := scalar_lower hP
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun k : ℕ => (F ^ k) i j) atTop (𝓝 0)
  let v : Fin n → ℝ := Pi.single j 1
  have hbound (k : ℕ) :
      ((F ^ k) i j)^2 ≤ (ρ ^ k * energy P v) / c := by
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    have hcol : (F ^ k *ᵥ v) i = (F ^ k) i j := by simp [v]
    rw [← hcol]
    exact (coordinate_bound hc.le hlower _ _).trans (energy_pow_bound hρ h k v)
  have hlim : Tendsto (fun k : ℕ => (ρ ^ k * energy P v) / c) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρlt).mul_const (energy P v)).div_const c
  have hsq : Tendsto (fun k : ℕ => ((F ^ k) i j)^2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _) hbound hlim
  have hnorm : Tendsto (fun k : ℕ => ‖(F ^ k) i j‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private theorem schur_of_powers_tendsto_zero {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : Tendsto (fun k : ℕ => F ^ k) atTop (𝓝 0)) : IsSchurStable F := by
  intro μ v hv hμ
  let G := F.map (algebraMap ℝ ℂ)
  have hmap : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ =>
      M.map (algebraMap ℝ ℂ)) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have hzero : (0 : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ) = 0 :=
    Matrix.map_zero _ (map_zero (algebraMap ℝ ℂ))
  have hG : Tendsto (fun k : ℕ => G ^ k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Matrix.map_pow, hzero, G] using
      hmap.continuousAt.tendsto.comp hF
  have hpow (k : ℕ) : G ^ k *ᵥ v = μ ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ' G, ← mulVec_mulVec, ih, Matrix.mulVec_smul, hμ, smul_smul,
          pow_succ]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => (M *ᵥ v) i) :=
    (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
  have hlim : Tendsto (fun k : ℕ => μ ^ k * v i) atTop (𝓝 0) := by
    convert hcont.continuousAt.tendsto.comp hG using 1
    · funext k
      simp only [Function.comp_apply, hpow, Pi.smul_apply, smul_eq_mul]
    · simp
  have hlim' : Tendsto (fun k : ℕ => μ ^ k) atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_inv_cancel₀ hi, mul_one, zero_mul] using hlim.mul_const (v i)⁻¹
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hlim'

private theorem lyapunov (F P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hD : (P - F * P * Fᵀ).PosDef) :
    IsSchurStable F ∧ Tendsto (fun k : ℕ => F ^ k) atTop (𝓝 0) ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (v : Fin n → ℝ),
      energy ((F ^ k)ᵀ * P⁻¹ * (F ^ k)) v ≤ ρ ^ k * energy P⁻¹ v := by
  obtain ⟨ρ, hρ, hρlt, hcov⟩ := contract_covariance hP hD
  have h := contract_inverse hP hρ hcov
  have hlim := powers_tendsto_zero hP.inv hρ.le hρlt h
  refine ⟨schur_of_powers_tendsto_zero hlim, hlim, ρ, hρ.le, hρlt, fun k v => ?_⟩
  rw [energy_congr]
  exact energy_pow_bound hρ.le h k v

end Lyapunov

section Transient

variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
  (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
  (P₀ : Matrix (Fin n) (Fin n) ℝ)

private theorem iter_psd (h₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) (t : ℕ) :
    (riccatiIter A C Q R P₀ t).PosSemidef := by
  induction t with
  | zero => exact h₀
  | succ t ih => exact riccati_psd A C Q R ih hQ hR

private theorem iter_decreasing (h₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstep : (P₀ - riccatiOp A C Q R P₀).PosSemidef) (t : ℕ) :
    (riccatiIter A C Q R P₀ t - riccatiIter A C Q R P₀ (t + 1)).PosSemidef := by
  induction t with
  | zero => exact hstep
  | succ t ih =>
      exact riccati_mono A C Q R (iter_psd A C Q R P₀ h₀ hQ hR (t + 1))
        (iter_psd A C Q R P₀ h₀ hQ hR t) hR ih

private theorem iter_lower (h₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstep : (P₀ - riccatiOp A C Q R P₀).PosSemidef) (t : ℕ) :
    (riccatiIter A C Q R P₀ t - Q).PosSemidef := by
  cases t with
  | zero =>
      simpa only [riccatiIter, sub_add_sub_cancel] using
        hstep.add (riccati_sub_Q_psd A C Q R h₀ hR)
  | succ t =>
      exact riccati_sub_Q_psd A C Q R (iter_psd A C Q R P₀ h₀ hQ hR t) hR

private theorem gap_psd {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (hstep : (P - riccatiOp A C Q R P).PosSemidef) :
    let F := closedLoop A C R P
    (P - F * P * Fᵀ - Q).PosSemidef := by
  rw [joseph A C Q R hP hR, covariance] at hstep
  dsimp only [closedLoop]
  convert hstep.add (congruence_psd hR.posSemidef (kalmanGain A C R P)) using 1
  abel

private theorem transient (h₀ : P₀.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef)
    (hstep : (P₀ - riccatiOp A C Q R P₀).PosSemidef) (t : ℕ) :
    let P := riccatiIter A C Q R P₀ t
    let F := closedLoop A C R P
    (P - riccatiIter A C Q R P₀ (t + 1)).PosSemidef ∧
    (P - Q).PosSemidef ∧ P.PosDef ∧
    (P - F * P * Fᵀ - Q).PosSemidef ∧ (P - F * P * Fᵀ).PosDef ∧
    IsSchurStable F ∧ Tendsto (fun k : ℕ => F ^ k) atTop (𝓝 0) := by
  let P := riccatiIter A C Q R P₀ t
  let F := closedLoop A C R P
  have hdec := iter_decreasing A C Q R P₀ h₀ hQ.posSemidef hR hstep t
  have hlow := iter_lower A C Q R P₀ h₀ hQ.posSemidef hR hstep t
  have hP : P.PosDef :=
    sub_add_cancel P Q ▸ hQ.posSemidef_add hlow
  have hgap := gap_psd A C Q R hP.posSemidef hR hdec
  have hD : (P - F * P * Fᵀ).PosDef :=
    sub_add_cancel (P - F * P * Fᵀ) Q ▸ hQ.posSemidef_add hgap
  have hF := lyapunov F P hP hD
  exact ⟨hdec, hlow, hP, hgap, hD, hF.1, hF.2.1⟩

private theorem iter_increasing (hQ : Q.PosSemidef) (hR : R.PosDef) (t : ℕ) :
    (riccatiIter A C Q R 0 (t + 1) - riccatiIter A C Q R 0 t).PosSemidef := by
  induction t with
  | zero => simpa [riccatiIter, riccatiOp] using hQ
  | succ t ih =>
      exact riccati_mono A C Q R (iter_psd A C Q R 0 .zero hQ hR t)
        (iter_psd A C Q R 0 .zero hQ hR (t + 1)) hR ih

end Transient

section Convergence

variable {n : ℕ}

private theorem energy_le {P Q : Matrix (Fin n) (Fin n) ℝ}
    (h : (P - Q).PosSemidef) (v : Fin n → ℝ) : energy Q v ≤ energy P v := by
  have := energy_nonneg h v
  rwa [energy_sub, sub_nonneg] at this

/-- Polarization recovers each entry from evaluations on standard basis vectors and their sum. -/
private theorem entry_energy {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (i j : Fin n) :
    let ei : Fin n → ℝ := Pi.single i 1
    let ej : Fin n → ℝ := Pi.single j 1
    P i j = (energy P (ei + ej) - energy P ei - energy P ej) / 2 := by
  have hs : P j i = P i j := by simpa only [star_trivial] using hP.apply i j
  simp only [energy, Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_one_dotProduct,
    mulVec_single_one, Matrix.col_apply, hs]
  ring

private theorem matrix_limit_of_decreasing (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ t, (S t).IsHermitian) (hdec : ∀ t, (S t - S (t + 1)).PosSemidef)
    (hlow : ∀ t, (S t - Q).PosSemidef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto S atTop (𝓝 P) := by
  let E (v : Fin n → ℝ) := ⨅ t, energy (S t) v
  have hE (v : Fin n → ℝ) : Tendsto (fun t => energy (S t) v) atTop (𝓝 (E v)) := by
    apply tendsto_atTop_ciInf
    · exact antitone_nat_of_succ_le fun t => energy_le (hdec t) v
    · exact ⟨energy Q v, Set.forall_mem_range.mpr fun t => energy_le (hlow t) v⟩
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  refine ⟨Matrix.of fun i j => (E (e i + e j) - E (e i) - E (e j)) / 2, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he := (((hE (e i + e j)).sub (hE (e i))).sub (hE (e j))).div_const 2
  exact he.congr fun t => (entry_energy (hs t) i j).symm

private theorem psd_limit {S : ℕ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hS : Tendsto S atTop (𝓝 P)) (h : ∀ t, (S t).PosSemidef) : P.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · have ht : Tendsto (fun t => (S t)ᴴ) atTop (𝓝 Pᴴ) :=
      (continuous_id.matrix_conjTranspose.continuousAt (x := P)).tendsto.comp hS
    exact tendsto_nhds_unique ht (hS.congr fun t => (h t).isHermitian.eq.symm)
  · intro v
    have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => energy M v) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    simpa only [star_trivial] using
      ge_of_tendsto' (hc.continuousAt.tendsto.comp hS) (fun t => energy_nonneg (h t) v)

variable {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
  (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
  (P₀ : Matrix (Fin n) (Fin n) ℝ)

private theorem riccati_continuousAt {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) : ContinuousAt (riccatiOp A C Q R) P := by
  have hinv : ContinuousAt Inv.inv (C * P * Cᵀ + R) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (innovation_pos C R hP hR).det_pos.ne'
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => C * M * Cᵀ + R) := by
    fun_prop
  have hci : ContinuousAt (fun M => (C * M * Cᵀ + R)⁻¹) P :=
    hinv.comp (f := fun M => C * M * Cᵀ + R) (x := P) hc.continuousAt
  unfold riccatiOp
  fun_prop

private theorem riccati_convergence (h₀ : P₀.PosSemidef) (hQ : Q.PosDef) (hR : R.PosDef)
    (hstep : (P₀ - riccatiOp A C Q R P₀).PosSemidef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      Tendsto (riccatiIter A C Q R P₀) atTop (𝓝 P) ∧ (P - Q).PosSemidef ∧
      P.PosDef ∧ riccatiOp A C Q R P = P ∧ IsSchurStable (closedLoop A C R P) := by
  let S := riccatiIter A C Q R P₀
  have hlow := iter_lower A C Q R P₀ h₀ hQ.posSemidef hR hstep
  obtain ⟨P, hS⟩ := matrix_limit_of_decreasing S Q
    (fun t => (iter_psd A C Q R P₀ h₀ hQ.posSemidef hR t).isHermitian)
    (iter_decreasing A C Q R P₀ h₀ hQ.posSemidef hR hstep) hlow
  have hPQ : (P - Q).PosSemidef := psd_limit (hS.sub tendsto_const_nhds) hlow
  have hP : P.PosDef := sub_add_cancel P Q ▸ hQ.posSemidef_add hPQ
  have hsucc : Tendsto (fun t => S (t + 1)) atTop (𝓝 P) :=
    (tendsto_add_atTop_iff_nat 1).mpr hS
  have hOp : Tendsto (fun t => S (t + 1)) atTop (𝓝 (riccatiOp A C Q R P)) :=
    (riccati_continuousAt A C Q R hP.posSemidef hR).tendsto.comp hS
  have hfix := tendsto_nhds_unique hOp hsucc
  have hgap := gap_psd A C Q R hP.posSemidef hR (show (P - riccatiOp A C Q R P).PosSemidef by
    rw [hfix, sub_self]
    exact .zero)
  let F := closedLoop A C R P
  have hD : (P - F * P * Fᵀ).PosDef :=
    sub_add_cancel (P - F * P * Fᵀ) Q ▸ hQ.posSemidef_add hgap
  exact ⟨P, hS, hPQ, hP, hfix, (lyapunov F P hP hD).1⟩

end Convergence

section Scalar

private theorem scalar_psd (a : ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ↔ 0 ≤ a := by
  rw [← Matrix.diagonal_fin_one (fun _ : Fin 1 => a), posSemidef_diagonal_iff]
  simp

private theorem scalar_one_pd : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [← Matrix.diagonal_fin_one (fun _ : Fin 1 => (1 : ℝ)), posDef_diagonal_iff]
  simp

private theorem scalar_loop (a : ℝ) :
    (closedLoop !![(2 : ℝ)] !![1] !![1] !![a]) 0 0 = 2 - 2 * a * (a + 1)⁻¹ := by
  norm_num only [closedLoop, kalmanGain, Matrix.mul_apply, Fin.sum_univ_one, Matrix.inv_def,
    Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul]

private theorem scalar_unstable (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    ¬ IsSchurStable (closedLoop !![(2 : ℝ)] !![1] !![1] !![a]) := by
  intro h
  let r : ℝ := 2 - 2 * a * (a + 1)⁻¹
  let v : Fin 1 → ℂ := fun _ => 1
  have hv : v ≠ 0 := by
    intro he
    have := congrFun he 0
    simp [v] at this
  have hev : (closedLoop !![(2 : ℝ)] !![1] !![1] !![a]).map (algebraMap ℝ ℂ) *ᵥ v =
      (r : ℂ) • v := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Matrix.mulVec, dotProduct, v, r, scalar_loop]
  have hr : 1 ≤ r := by
    have hdiv : 2 * a / (a + 1) ≤ 1 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    change 1 ≤ 2 - 2 * a * (a + 1)⁻¹
    rw [← div_eq_mul_inv]
    linarith
  have hlt := h (r : ℂ) v hv hev
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hlt
  exact (not_lt_of_ge hr) hlt

private theorem scalar_five_bound :
    (!![(5 : ℝ)] - riccatiOp !![2] !![1] !![1] !![1] !![5]).PosSemidef := by
  have he : !![(5 : ℝ)] - riccatiOp !![2] !![1] !![1] !![1] !![5] = !![(2 / 3 : ℝ)] := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    norm_num only [riccatiOp, Matrix.mul_apply, Fin.sum_univ_one, Matrix.inv_def,
      Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul]
  rw [he, scalar_psd]
  norm_num

end Scalar

end OMA.P_mo_8557

open OMA.S_mo_8557 OMA.P_mo_8557 in
theorem OMA.solution : type_of% @OMA.S_mo_8557.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p A C Q R hQ hR
    refine ⟨?_, fun P₁ P₂ h₁ h₂ h => riccati_mono A C Q R h₁ h₂ hR h⟩
    intro P hP
    exact ⟨innovation_pos C R hP hR, complete_square A C Q R hP hR, joseph A C Q R hP hR,
      riccati_sub_Q_psd A C Q R hP hR, riccati_psd A C Q R hP hQ hR, optimal A C Q R hP hR⟩
  · intro n F P
    exact lyapunov F P
  · intro n p A C Q R P₀
    exact transient A C Q R P₀
  · intro n p A C Q R P₀ h₀ hQ hR hL
    obtain ⟨L, hL⟩ := hL
    have hstep : (P₀ - riccatiOp A C Q R P₀).PosSemidef := by
      change (P₀ - covariance A C Q R L P₀).PosSemidef at hL
      simpa only [sub_add_sub_cancel] using hL.add (optimal A C Q R h₀ hR L)
    refine ⟨hstep, fun t => ?_⟩
    have ht := transient A C Q R P₀ h₀ hQ hR hstep t
    exact ⟨ht.1, ht.2.2.2.2.2.1⟩
  · intro n p A C Q R P₀
    exact riccati_convergence A C Q R P₀
  · constructor
    · intro n p A C Q R
      exact iter_increasing A C Q R
    · have h₅ := (scalar_psd 5).mpr (by norm_num)
      refine ⟨fun a ha ha' => ⟨(scalar_psd a).mpr ha, scalar_unstable a ha ha'⟩,
        h₅, scalar_five_bound, fun t => ?_⟩
      exact (transient !![2] !![1] !![1] !![1] !![5] h₅ scalar_one_pd scalar_one_pd
        scalar_five_bound t).2.2.2.2.2.1
