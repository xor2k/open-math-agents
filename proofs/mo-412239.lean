import OMAStatements.S_mo_412239

open OMA.S_mo_412239

theorem OMA.solution : type_of% @OMA.S_mo_412239.main := by
  intro u v a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [sigma] <;> ring
  · ext <;> simp [sigma] <;> ring
  · ext <;> simp [sigma]
  · simp [hnormSq, sigma, Complex.normSq_neg, Complex.normSq_conj, add_comm]
  · intro hv lam hfix
    have h0 : -starRingEnd ℂ v.2 = lam * v.1 := congrArg Prod.fst hfix
    have h1 : starRingEnd ℂ v.1 = lam * v.2 := congrArg Prod.snd hfix
    have hsq0 : Complex.normSq v.2 = Complex.normSq lam * Complex.normSq v.1 := by
      have := congrArg Complex.normSq h0
      simpa [Complex.normSq_neg, Complex.normSq_conj, Complex.normSq_mul] using this
    have hsq1 : Complex.normSq v.1 = Complex.normSq lam * Complex.normSq v.2 := by
      have := congrArg Complex.normSq h1
      simpa [Complex.normSq_conj, Complex.normSq_mul] using this
    have hpos : 0 < hnormSq v := by
      unfold hnormSq
      by_cases hv1 : v.1 = 0
      · have hv2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext hv1 h2)
        have : 0 < Complex.normSq v.2 := Complex.normSq_pos.mpr hv2
        linarith [Complex.normSq_nonneg v.1]
      · have : 0 < Complex.normSq v.1 := Complex.normSq_pos.mpr hv1
        linarith [Complex.normSq_nonneg v.2]
    have hlam_norm : Complex.normSq lam = 1 := by
      have hsum : hnormSq v = Complex.normSq lam * hnormSq v := by
        unfold hnormSq
        linarith
      nlinarith
    have hneg0 : -v.1 = (lam * starRingEnd ℂ lam) * v.1 := by
      have h1c := congrArg (starRingEnd ℂ) h1
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul] at h1c
      calc
        -v.1 = -(starRingEnd ℂ lam * starRingEnd ℂ v.2) := by rw [← h1c]
        _ = starRingEnd ℂ lam * (-starRingEnd ℂ v.2) := by ring
        _ = starRingEnd ℂ lam * (lam * v.1) := by rw [h0]
        _ = (lam * starRingEnd ℂ lam) * v.1 := by ring
    have hneg1 : -v.2 = (lam * starRingEnd ℂ lam) * v.2 := by
      have h0c := congrArg (starRingEnd ℂ) h0
      simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul] at h0c
      calc
        -v.2 = starRingEnd ℂ lam * starRingEnd ℂ v.1 := by
          linear_combination h0c
        _ = starRingEnd ℂ lam * (lam * v.2) := by rw [h1]
        _ = (lam * starRingEnd ℂ lam) * v.2 := by ring
    have hmul_one : lam * starRingEnd ℂ lam = 1 := by
      rw [Complex.mul_conj, ← Complex.ofReal_one]
      exact_mod_cast hlam_norm
    rw [hmul_one, one_mul] at hneg0 hneg1
    have hv1 : v.1 = 0 := by
      have : (2 : ℂ) * v.1 = 0 := by linear_combination -hneg0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hv2 : v.2 = 0 := by
      have : (2 : ℂ) * v.2 = 0 := by linear_combination -hneg1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact hv (Prod.ext hv1 hv2)
