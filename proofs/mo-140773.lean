import OMAStatements.S_mo_140773
import Mathlib

namespace OMA.S_mo_140773.Aux
open Polynomial
noncomputable def QQ : ℤ[X] := X ^ 4 - X ^ 3 - X ^ 2 - X + 1

lemma QQ_monic : QQ.Monic := by
  unfold QQ; monicity!

lemma neg1 : (-1 : ZMod 2) = 1 := by decide

lemma two4 : ((2 : ℕ) : ZMod 5) ^ 4 = ((1 : (ZMod 5)ˣ) : ZMod 5) := by decide
lemma two1 : ¬ (((2 : ℕ) : ZMod 5) ^ 1 = ((1 : (ZMod 5)ˣ) : ZMod 5)) := by decide
lemma two2 : ¬ (((2 : ℕ) : ZMod 5) ^ 2 = ((1 : (ZMod 5)ˣ) : ZMod 5)) := by decide
lemma two3 : ¬ (((2 : ℕ) : ZMod 5) ^ 3 = ((1 : (ZMod 5)ˣ) : ZMod 5)) := by decide

lemma QQ_irr : Irreducible QQ := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmap : QQ.map (Int.castRingHom (ZMod 2)) = cyclotomic 5 (ZMod 2) := by
    rw [cyclotomic_prime]
    simp only [QQ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
    have : (-1 : ZMod 2) = 1 := neg1
    simp [Finset.sum_range_succ]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero ((ZMod 2)[X]) 2
    linear_combination (-(X ^ 3 + X ^ 2 + X : (ZMod 2)[X])) * h2
  have hirr : Irreducible (cyclotomic 5 (ZMod 2)) := by
    apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (n := 5) (by norm_num) dvd_rfl
    rw [natDegree_cyclotomic]
    rw [show Nat.totient 5 = 4 by decide]
    symm
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      exact two4
    · intro m hm hm0
      rw [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      interval_cases m
      · exact two1
      · exact two2
      · exact two3
  rw [← hmap] at hirr
  exact QQ_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hirr

lemma unit_root (y : ℝ) (hy : y ^ 2 < 4) (w : ℂ) (h : w ^ 2 - (y : ℂ) * w + 1 = 0) : ‖w‖ = 1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have hn : w.re * w.re + w.im * w.im = 1 := by
    by_cases hi : w.im = 0
    · exfalso
      rw [hi] at hre
      nlinarith [sq_nonneg (2 * w.re - y)]
    · have : 2 * w.re = y := by
        have : w.im * (2 * w.re - y) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hi
        · linarith
      have hy : y = 2 * w.re := this.symm
      rw [hy] at hre
      nlinarith
  have : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; exact hn
  nlinarith [norm_nonneg w]

lemma QQ_roots : ∃ a : ℝ, 1 < a ∧ IsIntegral ℤ a ∧ QQ = minpoly ℤ a ∧
        (∀ z : ℂ, QQ.eval₂ (Int.castRingHom ℂ) z = 0 → z ≠ (a : ℂ) → ‖z‖ ≤ 1) ∧
        (∃ z : ℂ, QQ.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ = 1) := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 13 := ⟨Real.sqrt 13, Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩
  have hs3 : 3 < s := by nlinarith
  have hs5 : s < 5 := by nlinarith
  set y1 : ℝ := (1 + s) / 2 with hy1
  set y2 : ℝ := (1 - s) / 2 with hy2
  have hy1' : 2 < y1 := by rw [hy1]; linarith
  have hy2' : y2 ^ 2 < 4 := by rw [hy2]; nlinarith
  set r : ℝ := Real.sqrt (y1 ^ 2 - 4) with hr
  have hr2 : r ^ 2 = y1 ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set a : ℝ := (y1 + r) / 2 with ha
  have ha1 : 1 < a := by rw [ha]; linarith
  have ha0 : a ≠ 0 := by positivity
  have haq : a ^ 2 - y1 * a + 1 = 0 := by rw [ha]; nlinarith
  have hQa : a ^ 4 - a ^ 3 - a ^ 2 - a + 1 = 0 := by
    have : y1 + y2 = 1 := by rw [hy1, hy2]; ring
    linear_combination (a ^ 2 - y2 * a + 1) * haq + (a ^ 2 / 4) * hs
  have hev : ∀ w : ℂ, QQ.eval₂ (Int.castRingHom ℂ) w = w ^ 4 - w ^ 3 - w ^ 2 - w + 1 := by
    intro w; simp [QQ]
  have hid : ∀ w : ℂ, w ^ 4 - w ^ 3 - w ^ 2 - w + 1 = (w ^ 2 - (y1 : ℂ) * w + 1) * (w ^ 2 - (y2 : ℂ) * w + 1) := by
    intro w
    have hsc : (s : ℂ) ^ 2 = 13 := by exact_mod_cast hs
    simp only [hy1, hy2]; push_cast
    linear_combination (w ^ 2 / 4) * hsc
  have hint : IsIntegral ℤ a := by
    refine ⟨QQ, QQ_monic, ?_⟩
    simp [QQ, Polynomial.eval₂_sub, Polynomial.eval₂_add]
    linear_combination hQa
  refine ⟨a, ha1, hint, ?_, ?_, ?_⟩
  · have hdvd : minpoly ℤ a ∣ QQ := by
      apply minpoly.isIntegrallyClosed_dvd hint
      simp [QQ]
      linear_combination hQa
    exact (Polynomial.eq_of_monic_of_associated (minpoly.monic hint) QQ_monic
      ((minpoly.irreducible hint).associated_of_dvd QQ_irr hdvd)).symm
  · intro z hz hza
    rw [hev, hid] at hz
    rcases mul_eq_zero.1 hz with h | h
    · have hinv : (a : ℂ) + (a⁻¹ : ℝ) = y1 := by
        have : a + a⁻¹ = y1 := by field_simp; linarith
        exact_mod_cast this
      have hfac : (z - a) * (z - ((a⁻¹ : ℝ) : ℂ)) = 0 := by
        have : (z - a) * (z - ((a⁻¹ : ℝ) : ℂ)) = z ^ 2 - (y1 : ℂ) * z + 1 := by
          rw [← hinv]; push_cast; 
          have : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
          field_simp; ring
        rw [this]; exact h
      rcases mul_eq_zero.1 hfac with h' | h'
      · exact absurd (sub_eq_zero.1 h') hza
      · rw [sub_eq_zero.1 h', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ ha1.le
    · exact (unit_root y2 hy2' z h).le
  · have hdisc : ∃ t : ℂ, discrim (1 : ℂ) (-(y2 : ℂ)) 1 = t * t := by
      refine ⟨(Real.sqrt (4 - y2 ^ 2) : ℝ) * Complex.I, ?_⟩
      have : (Real.sqrt (4 - y2 ^ 2)) ^ 2 = 4 - y2 ^ 2 := Real.sq_sqrt (by linarith)
      have hc : ((Real.sqrt (4 - y2 ^ 2) : ℝ) : ℂ) ^ 2 = 4 - (y2 : ℂ) ^ 2 := by exact_mod_cast this
      unfold discrim
      linear_combination hc - (((Real.sqrt (4 - y2 ^ 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
    obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (one_ne_zero : (1 : ℂ) ≠ 0) hdisc
    have hz' : z ^ 2 - (y2 : ℂ) * z + 1 = 0 := by linear_combination hz
    refine ⟨z, ?_, unit_root y2 hy2' z hz'⟩
    rw [hev, hid, hz']; ring

lemma P_rev : (2 - X : ℤ[X]).reverse = 2 * X - 1 := by
  have hd : (2 - X : ℤ[X]).natDegree = 1 := by compute_degree!
  rw [Polynomial.reverse, hd]
  have : (2 - X : ℤ[X]) = C 2 - X := by simp
  have hX : reflect 1 (X : ℤ[X]) = 1 := by
    have := reflect_C_mul_X_pow (R := ℤ) 1 1 (c := 1)
    simpa [revAt] using this
  rw [this, reflect_sub, reflect_C, hX]
  simp

lemma hPQ : (1 - X) * QQ = X ^ 4 * (2 - X : ℤ[X]) - (2 - X : ℤ[X]).reverse := by
  rw [P_rev]; simp only [QQ]; ring

lemma P_nonmonic : ¬ (2 - X : ℤ[X]).Monic := by
  intro h
  have hd : (2 - X : ℤ[X]).natDegree = 1 := by compute_degree!
  have := h.leadingCoeff
  rw [Polynomial.leadingCoeff, hd] at this
  simp at this

end OMA.S_mo_140773.Aux

open OMA.S_mo_140773.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_140773.main := by
  intro H
  obtain ⟨b, hb1, hbint, hPb, -⟩ := H _ _ 4 hPQ QQ_roots
  have hm := minpoly.monic hbint
  rw [← hPb] at hm
  exact P_nonmonic hm
