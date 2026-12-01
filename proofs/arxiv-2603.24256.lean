import OMAStatements.S_arxiv_2603_24256

open Complex OMA.S_arxiv_2603_24256
open scoped BigOperators Real

private lemma gamma_pair {z : ℂ} (hz : z ≠ 0) (hs : sin (π * z) ≠ 0) :
    Gamma z * Gamma (-z) = -(π : ℂ) / (z * sin (π * z)) := by
  apply (eq_div_iff (mul_ne_zero hz hs)).2
  calc
    Gamma z * Gamma (-z) * (z * sin (π * z)) =
        -(Gamma z * Gamma (1 - z)) * sin (π * z) := by
      rw [sub_eq_add_neg, add_comm 1 (-z), Gamma_add_one _ (neg_ne_zero.mpr hz)]
      ring
    _ = -(π : ℂ) := by
      rw [Gamma_mul_Gamma_one_sub]
      field_simp [hs]

private lemma gamma_shifted_pair {z : ℂ} (hz : z ≠ 0) :
    Gamma (z + 1) * Gamma (-z + 1) = (π : ℂ) * z / sin (π * z) := by
  rw [Gamma_add_one z hz, ← sub_eq_neg_add, mul_assoc, Gamma_mul_Gamma_one_sub]
  ring

private lemma sin_signed_shift (z : ℂ) (p k : ℤ) :
    sin ((-1 : ℂ) ^ p * z + (k : ℂ) * π) = (-1 : ℂ) ^ (p + k) * sin z := by
  have hcos : cos ((k : ℂ) * π) = (-1 : ℂ) ^ k := by
    simpa only [ofReal_cos, ofReal_mul, ofReal_intCast, ofReal_zpow, ofReal_neg, ofReal_one]
      using congrArg Complex.ofReal (Real.cos_int_mul_pi k)
  have hsin : sin ((-1 : ℂ) ^ p * z) = (-1 : ℂ) ^ p * sin z := by
    rw [neg_one_zpow_eq_ite]
    split <;> simp
  rw [sin_add, sin_int_mul_pi, hcos, hsin, mul_zero, add_zero,
    zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  ring

private lemma sin_matched {e a c : ℂ} (he : e ≠ 0) (m : ℕ) {p f : ℤ}
    (h : a = (-1 : ℂ) ^ p * c + (f : ℂ) * e) :
    sin (π * ((m : ℂ) / e * a)) = (-1 : ℂ) ^ (p + f * (m : ℤ)) *
      sin (π * ((m : ℂ) / e * c)) := by
  have harg : (π : ℂ) * ((m : ℂ) / e * a) =
      (-1 : ℂ) ^ p * ((π : ℂ) * ((m : ℂ) / e * c)) + ((f * (m : ℤ) : ℤ) : ℂ) * π := by
    rw [h, Int.cast_mul, Int.cast_natCast]
    field_simp [he]
  rw [harg, sin_signed_shift]

private lemma gamma_factor {t a b c d s : ℂ} (ht : t ≠ 0)
    (ha : sin (π * (t * a)) ≠ 0) (hb : sin (π * (t * b)) ≠ 0)
    (hc : sin (π * (t * c)) ≠ 0) (hd : sin (π * (t * d)) ≠ 0)
    (hs : sin (π * (t * a)) * sin (π * (t * b)) =
      s * (sin (π * (t * c)) * sin (π * (t * d)))) :
    t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
        ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
         (Gamma (t * b + 1) * Gamma (-(t * b) + 1))) =
      s * (a * b * c * d)⁻¹ := by
  have hweight (x : ℂ) (hx : sin (π * (t * x)) ≠ 0) : x ≠ 0 := by
    rintro rfl
    simp at hx
  have ha' := hweight a ha
  have hb' := hweight b hb
  have hc' := hweight c hc
  have hd' := hweight d hd
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [gamma_pair (mul_ne_zero ht hc') hc, gamma_pair (mul_ne_zero ht hd') hd,
    gamma_shifted_pair (mul_ne_zero ht ha'), gamma_shifted_pair (mul_ne_zero ht hb')]
  calc
    _ = (sin (π * (t * a)) * sin (π * (t * b))) /
        (a * b * c * d * (sin (π * (t * c)) * sin (π * (t * d)))) := by
      field_simp [ht, ha', hb', hc', hd', ha, hb, hc, hd, hpi]
    _ = _ := by
      rw [hs, mul_div_mul_right _ _ (mul_ne_zero hc hd), div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24256.main := by
  intro n parts e a b c d p q f g hparts he hmatch hsin
  have hneg : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let k (i : Fin n) : ℤ := p + q + (f + g) * (parts i : ℤ)
  have hfactor (i : Fin n) :
      (let t := (parts i : ℂ) / e
       t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
         ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
          (Gamma (t * b + 1) * Gamma (-(t * b) + 1)))) =
      (-1 : ℂ) ^ k i * (a * b * c * d)⁻¹ := by
    apply gamma_factor (div_ne_zero (Nat.cast_ne_zero.mpr (hparts i).ne') he)
    · exact hsin i a (by simp)
    · exact hsin i b (by simp)
    · exact hsin i c (by simp)
    · exact hsin i d (by simp)
    have hexp : p + f * (parts i : ℤ) + (q + g * (parts i : ℤ)) = k i := by
      dsimp [k]
      ring
    rw [← hexp, zpow_add₀ hneg]
    rcases hmatch with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · rw [sin_matched he (parts i) hac, sin_matched he (parts i) hbd]
      ac_rfl
    · rw [sin_matched he (parts i) had, sin_matched he (parts i) hbc]
      ac_rfl
  have hprod (s : Finset (Fin n)) :
      (∏ i ∈ s, (-1 : ℂ) ^ k i) = (-1 : ℂ) ^ (∑ i ∈ s, k i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
      exact (zpow_add₀ hneg _ _).symm
  have hsum : ∑ i, k i = (p + q) * (n : ℤ) + (f + g) * (∑ i, (parts i : ℤ)) := by
    simp only [k, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum]
    ring
  unfold edgeFactor
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, hprod, hsum, Fin.prod_const, inv_pow, zpow_neg, zpow_natCast,
    div_eq_mul_inv]
  ac_rfl
