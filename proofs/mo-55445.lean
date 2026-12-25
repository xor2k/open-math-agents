import OMAStatements.S_mo_55445

open OMA.S_mo_55445

namespace OMA.P55445

variable {p : ℕ} [Fact p.Prime]

theorem norm_add_small {a t : ℤ_[p]} (h : ‖t‖ < ‖a‖) : ‖a + t‖ = ‖a‖ := by
  rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt h)]
  exact max_eq_left h.le

theorem norm_mul_le_left (x y : ℤ_[p]) : ‖x * y‖ ≤ ‖x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one y)

theorem deriv_norm (P : Polynomial ℤ_[p]) (z : ℤ_[p]) (hz : ‖z‖ < ‖slopeAt P‖) :
    ‖Polynomial.eval z (Polynomial.derivative P)‖ = ‖slopeAt P‖ := by
  obtain ⟨e, he⟩ := Polynomial.sub_dvd_eval_sub z 0 (Polynomial.derivative P)
  rw [sub_zero] at he
  have h1 : Polynomial.eval z (Polynomial.derivative P) = slopeAt P + z * e := by
    unfold slopeAt
    linear_combination he
  rw [h1]
  exact norm_add_small (lt_of_le_of_lt (norm_mul_le_left z e) hz)

theorem diff_norm (P : Polynomial ℤ_[p]) (z z' : ℤ_[p]) (hz : ‖z‖ < ‖slopeAt P‖)
    (hz' : ‖z'‖ < ‖slopeAt P‖) :
    ‖Polynomial.eval z P - Polynomial.eval z' P‖ = ‖slopeAt P‖ * ‖z - z'‖ := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P z' (z - z')
  obtain ⟨e, he⟩ := Polynomial.sub_dvd_eval_sub z' 0 (Polynomial.derivative P)
  rw [sub_zero] at he
  have h0 : z' + (z - z') = z := by ring
  rw [h0] at hk
  have h1 : Polynomial.eval z P - Polynomial.eval z' P
      = (slopeAt P + (z' * e + k * (z - z'))) * (z - z') := by
    unfold slopeAt
    linear_combination hk + (z - z') * he
  rw [h1, norm_mul]
  congr 1
  apply norm_add_small
  have hzz : ‖z - z'‖ < ‖slopeAt P‖ := by
    have h2 := PadicInt.nonarchimedean z (-z')
    rw [norm_neg, ← sub_eq_add_neg] at h2
    exact lt_of_le_of_lt h2 (max_lt hz hz')
  refine lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (norm_mul_le_left z' e) hz'
  · rw [mul_comm]
    exact lt_of_le_of_lt (norm_mul_le_left _ k) hzz

theorem section_exists (P : Polynomial ℤ_[p]) (h0 : Polynomial.eval 0 P = 0) (w : ℤ_[p])
    (hw : ‖w‖ < ‖slopeAt P‖ ^ 2) : ∃ z : ℤ_[p], ‖z‖ < ‖slopeAt P‖ ∧ Polynomial.eval z P = w := by
  have hn : ‖Polynomial.aeval (0 : ℤ_[p]) (P - Polynomial.C w)‖ <
      ‖Polynomial.aeval (0 : ℤ_[p]) (Polynomial.derivative (P - Polynomial.C w))‖ ^ 2 := by
    simp only [Polynomial.coe_aeval_eq_eval]
    simpa [h0, slopeAt] using hw
  obtain ⟨z, hz, hd, -, -⟩ := hensels_lemma hn
  simp only [Polynomial.coe_aeval_eq_eval] at hz hd
  refine ⟨z, by simpa [slopeAt] using hd, ?_⟩
  have h1 : Polynomial.eval z P - w = 0 := by simpa using hz
  exact sub_eq_zero.1 h1

theorem sharp (hp : p ≠ 2) (a : ℤ_[p]) :
    slopeAt (Polynomial.C a * Polynomial.X + Polynomial.X ^ 2) = a ∧
      ∃ z : ℤ_[p], ‖z‖ = ‖a‖ ∧
        Polynomial.eval z (Polynomial.derivative (Polynomial.C a * Polynomial.X + Polynomial.X ^ 2)) = 0 ∧
        ‖Polynomial.eval z (Polynomial.C a * Polynomial.X + Polynomial.X ^ 2)‖ = ‖a‖ ^ 2 := by
  have hd : ∀ z : ℤ_[p],
      Polynomial.eval z (Polynomial.derivative (Polynomial.C a * Polynomial.X + Polynomial.X ^ 2))
        = a + 2 * z := by
    intro z
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      Polynomial.derivative_X_sq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_X, mul_one]
  have hcop : p.Coprime 2 := (Nat.coprime_primes Fact.out Nat.prime_two).2 hp
  have h2 : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hcop)
  obtain ⟨u, hu⟩ := h2
  have hv : (2 : ℤ_[p]) * (↑u⁻¹ : ℤ_[p]) = 1 := by
    have h3 : ((2 : ℕ) : ℤ_[p]) * (↑u⁻¹ : ℤ_[p]) = 1 := by
      rw [← hu]
      exact u.mul_inv
    exact_mod_cast h3
  have hvn : ‖(↑u⁻¹ : ℤ_[p])‖ = 1 := PadicInt.norm_units _
  refine ⟨?_, -(a * (↑u⁻¹ : ℤ_[p])), ?_, ?_, ?_⟩
  · unfold slopeAt
    rw [hd]
    ring
  · rw [norm_neg, norm_mul, hvn, mul_one]
  · rw [hd]
    linear_combination (-a) * hv
  · have h4 : Polynomial.eval (-(a * (↑u⁻¹ : ℤ_[p])))
        (Polynomial.C a * Polynomial.X + Polynomial.X ^ 2) = -(a ^ 2 * (↑u⁻¹ : ℤ_[p]) ^ 2) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      linear_combination (a ^ 2 * (↑u⁻¹ : ℤ_[p])) * hv
    rw [h4, norm_neg, norm_mul, norm_pow, norm_pow, hvn, one_pow, mul_one]

end OMA.P55445

open OMA.P55445

theorem OMA.solution : type_of% @OMA.S_mo_55445.main := by
  refine ⟨?_, fun p _ hp a => sharp hp a⟩
  intro p _ P h0
  refine ⟨?_, fun z z' hz hz' => diff_norm P z z' hz hz', fun z hz => deriv_norm P z hz⟩
  intro w hw
  obtain ⟨z, hz, hzw⟩ := section_exists P h0 w hw
  refine ⟨z, ⟨hz, hzw⟩, ?_⟩
  rintro z' ⟨hz', hzw'⟩
  have h1 := diff_norm P z' z hz' hz
  rw [hzw', hzw, sub_self, norm_zero] at h1
  have ha : ‖slopeAt P‖ ≠ 0 := ne_of_gt (lt_of_le_of_lt (norm_nonneg z) hz)
  have h2 : ‖z' - z‖ = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd h ha
    · exact h
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)
