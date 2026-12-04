import OMAStatements.S_mo_302741

open OMA.S_mo_302741
open Matrix Complex

lemma mo302741_norm_one {z : ℂ} {m : ℕ} (hm : 0 < m)
    (hz : ‖z ^ m‖ = 1) : ‖z‖ = 1 := by
  rw [norm_pow] at hz
  have he : ‖z‖ ^ m = (1 : ℝ) ^ m := by simpa using hz
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one (Nat.ne_of_gt hm)).mp he

lemma mo302741_root {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ c : ℂ, c ^ m = z ∧ ‖c‖ = 1 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq z hm
  exact ⟨c, hc, mo302741_norm_one hm (by rw [hc, hz])⟩

lemma mo302741_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) {c : ℂ} (hc : ‖c‖ = 1) :
    (c • U)ᴴ * (c • U) = 1 := by
  have h : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]
    norm_num
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, one_smul, hU]

lemma mo302741_congruence {n : ℕ} (c : ℂ) (U A : Matrix (Fin n) (Fin n) ℂ) :
    (c • U) * A * (c • U)ᵀ = c ^ 2 • (U * A * Uᵀ) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pow_two]

theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  constructor
  · rintro ⟨U, d, hU, hd, hdiag⟩ ζ hζ
    have hζnorm : ‖ζ‖ = 1 := mo302741_norm_one hk (by rw [hζ, norm_one])
    have hdet : star U.det * U.det = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] using
        congrArg Matrix.det hU
    have hUnorm : ‖U.det‖ = 1 := by
      apply mo302741_norm_one (m := 2) (by decide)
      simpa only [norm_mul, norm_star, ← pow_two, norm_one, norm_pow] using
        congrArg norm hdet
    obtain ⟨c, hc, hcnorm⟩ :=
      mo302741_root hn (z := ζ / U.det) (by rw [norm_div, hζnorm, hUnorm, div_one])
    have hUne : U.det ≠ 0 := by
      intro he
      simp [he] at hUnorm
    let W := c • U
    have hWdet : W.det = ζ := by
      dsimp only [W]
      rw [Matrix.det_smul, Fintype.card_fin, hc, div_mul_cancel₀ _ hUne]
    have hWdiag : W * A * Wᵀ = c ^ 2 • diagonal (fun i => (d i : ℂ)) := by
      dsimp only [W]
      rw [mo302741_congruence, hdiag]
    refine ⟨W, d, c ^ 2, mo302741_unitary hU hcnorm, hWdet, hd, ?_, hWdiag, ?_⟩
    · simp [norm_pow, hcnorm]
    · have h := congrArg Matrix.det hWdiag
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hWdet, Matrix.det_smul,
        Fintype.card_fin] at h
      rw [← h, pow_two]
      ring
  · intro h
    obtain ⟨W, d, phase, hW, _, hd, hp, hdiag, _⟩ := h 1 (one_pow k)
    obtain ⟨c, hc, hcnorm⟩ :=
      mo302741_root (m := 2) (by decide) (z := phase⁻¹) (by rw [norm_inv, hp, inv_one])
    have hpne : phase ≠ 0 := by
      intro he
      simp [he] at hp
    refine ⟨c • W, d, mo302741_unitary hW hcnorm, hd, ?_⟩
    rw [mo302741_congruence, hdiag, smul_smul, hc, inv_mul_cancel₀ hpne, one_smul]
