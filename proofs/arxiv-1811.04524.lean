import OMAStatements.S_arxiv_1811_04524

open OMA.S_arxiv_1811_04524

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_04524.main := by
  intro d V _ _ ρ H Hup Hdown _ _ _ da db φ hφ
  have card_ne_zero (K : Subgroup (Equiv.Perm (Fin d))) [Fintype K] :
      (Fintype.card K : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have haverage (v : V) : φ (average ρ H v) = φ v := by
    rw [average, map_smul, map_sum, smul_eq_mul]
    simp only [hφ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (card_ne_zero H), one_mul]
  have adjoint (K : Subgroup (Equiv.Perm (Fin d))) [Fintype K]
      (a b : ℕ) (v : V) (hv : ∀ g : K, ρ g.1 v = v) :
      (b : ℂ) * dualAverage ρ K φ v =
        ((b : ℂ) / ((a : ℂ) + 1)) * φ (((a : ℂ) + 1) • average ρ H v) := by
    have hdual : dualAverage ρ K φ v = φ v := by
      have hinv (g : K) : ρ g.1⁻¹ v = v := hv g⁻¹
      simp only [dualAverage, hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (card_ne_zero K), one_mul]
    have ha : (a : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero a
    rw [hdual, map_smul, haverage, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ ha]
  exact ⟨fun _ => adjoint Hup da db, fun _ => adjoint Hdown db da⟩
