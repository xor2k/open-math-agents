import OMAStatements.S_mo_264616

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_264616.main := by
  intro n
  have hsurj1 : Function.Surjective (fun p : ℂ[X] => derivative p) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by simp only [derivative_add] at *; rw [ha, hb]⟩
    | monomial k c =>
      refine ⟨monomial (k + 1) (c / (k + 1)), ?_⟩
      have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      simp only [derivative_monomial, Nat.add_sub_cancel]
      congr 1
      push_cast
      field_simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact Function.Surjective.iterate hsurj1 (n + 1)
  · intro p
    rw [Polynomial.mem_degreeLT]
    constructor
    · intro h
      by_cases hp : p = 0
      · rw [hp, degree_zero]; exact WithBot.bot_lt_coe _
      rw [← natDegree_lt_iff_degree_lt hp]
      by_contra hlt
      have hc : (derivative^[n + 1] p).coeff (p.natDegree - (n + 1)) = 0 := by
        rw [h, coeff_zero]
      rw [coeff_iterate_derivative, Nat.sub_add_cancel (by omega), nsmul_eq_mul] at hc
      rcases mul_eq_zero.1 hc with h1 | h1
      · have := Nat.cast_eq_zero.1 h1
        rw [Nat.descFactorial_eq_zero_iff_lt] at this
        omega
      · exact hp (leadingCoeff_eq_zero.1 h1)
    · intro h
      by_cases hp : p = 0
      · rw [hp, iterate_derivative_zero]
      exact iterate_derivative_eq_zero ((natDegree_lt_iff_degree_lt hp).2 h)
  · rw [(Polynomial.degreeLTEquiv ℂ (n + 1)).finrank_eq, Module.finrank_fin_fun]
  · rintro ⟨f, hf, h⟩
    have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hall : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) {0}ᶜ := by
      intro m
      induction m with
      | zero => simpa using hf
      | succ m ih =>
        rw [iteratedDeriv_succ]
        exact ((ih.analyticOnNhd hopen).deriv).differentiableOn
    have hd : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
        HasDerivWithinAt (iteratedDeriv n f) z⁻¹ (Metric.sphere (0 : ℂ) 1) z := by
      intro z hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        simp at hz
      have h1 := ((hall n).differentiableAt (hopen.mem_nhds hz0)).hasDerivAt
      rw [← iteratedDeriv_succ, h z hz0] at h1
      exact h1.hasDerivWithinAt
    have h0 := circleIntegral.integral_eq_zero_of_hasDerivWithinAt zero_le_one hd
    have h1 := circleIntegral.integral_sub_center_inv (0 : ℂ) (one_ne_zero (α := ℝ))
    simp only [sub_zero] at h1
    rw [h1] at h0
    exact Complex.two_pi_I_ne_zero h0
