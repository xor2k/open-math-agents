import OMAStatements.S_mo_75514

/-!
# Proof for mo-75514
-/

open OMA.S_mo_75514 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_75514.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Determinant scaling identity
    intro K _ d F r hr
    have hmat : (1 : Matrix (Fin d) (Fin d) K) - r⁻¹ • F =
        r⁻¹ • (r • (1 : Matrix (Fin d) (Fin d) K) - F) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, inv_pow]
  · -- (2) Split torus local Tamagawa factor
    intro q n d hq hn
    have hqn_gt : (1 : ℚ) < (q : ℚ) ^ n := by
      have hq_gt : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
      exact one_lt_pow₀ hq_gt (by omega)
    have hqn_pos : (0 : ℚ) < (q : ℚ) ^ n := by linarith
    have hqn_ne : (q : ℚ) ^ n ≠ 0 := ne_of_gt hqn_pos
    have hident : ((q : ℚ) ^ (n * d))⁻¹ * ((q : ℚ) ^ n - 1) ^ d =
        (1 - ((q : ℚ) ^ n)⁻¹) ^ d := by
      rw [pow_mul, ← inv_pow, ← mul_pow]
      congr 1
      field_simp [hqn_ne]
    refine ⟨hident, ?_⟩
    intro hd
    have hinv_pos : (0 : ℚ) < ((q : ℚ) ^ n)⁻¹ := inv_pos.mpr hqn_pos
    have hinv_lt : ((q : ℚ) ^ n)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      exact Or.inr hqn_gt
    have hbase_pos : (0 : ℚ) < 1 - ((q : ℚ) ^ n)⁻¹ := by linarith
    have hbase_lt : 1 - ((q : ℚ) ^ n)⁻¹ < 1 := by linarith
    exact ⟨pow_pos hbase_pos d, pow_lt_one₀ (le_of_lt hbase_pos) hbase_lt (by omega)⟩
  · -- (3) Exact agreement locus of q^{-n-d} vs q^{-n*d}
    intro q n d
    have hq_pos_fn : ∀ (hq : 2 ≤ q) (hn : 1 ≤ n) (hd : 1 ≤ d),
        (((q : ℚ) ^ (n + d))⁻¹ * ((q : ℚ) ^ n - 1) ^ d =
          ((q : ℚ) ^ (n * d))⁻¹ * ((q : ℚ) ^ n - 1) ^ d) ↔
        (n = 2 ∧ d = 2) := by
      intro hq hn hd
      have hq_gt : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
      have hqn_gt : (1 : ℚ) < (q : ℚ) ^ n := one_lt_pow₀ hq_gt (by omega)
      have hfac_ne : ((q : ℚ) ^ n - 1) ^ d ≠ 0 := pow_ne_zero d (by linarith)
      constructor
      · intro h
        have hinv : ((q : ℚ) ^ (n + d))⁻¹ = ((q : ℚ) ^ (n * d))⁻¹ :=
          mul_right_cancel₀ hfac_ne h
        have hpow : (q : ℚ) ^ (n + d) = (q : ℚ) ^ (n * d) := inv_injective hinv
        have hexp : n + d = n * d := (pow_right_injective₀ (by linarith) (ne_of_gt hq_gt)) hpow
        have hfactor : (n - 1) * (d - 1) = 1 := by
          zify [hn, hd] at hexp ⊢
          linarith
        have hn1 : n - 1 = 1 := Nat.eq_one_of_mul_eq_one_right hfactor
        have hd1 : d - 1 = 1 := Nat.eq_one_of_mul_eq_one_left hfactor
        omega
      · rintro ⟨rfl, rfl⟩
        norm_num
    exact hq_pos_fn
