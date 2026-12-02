import OMAStatements.S_mo_504020

open ComplexOrder Matrix

namespace OMA.S_mo_504020

-- adapted from `Complex.neg_norm_le_re` in proofs/Erdos233.erdos_233.variants.upper_bound.R1.H2.lean
private lemma neg_norm_le_re (z : ℂ) : -‖z‖ ≤ z.re :=
  neg_le_of_abs_le (Complex.abs_re_le_norm z)

private lemma circle_criterion (a b c : ℂ) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + b * z + c * star z) ↔
      c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a := by
  constructor
  · intro h
    have h₁ := (Complex.nonneg_iff.mp (h 1 (by simp))).2
    have hneg := (Complex.nonneg_iff.mp (h (-1) (by simp))).2
    have hᵢ := (Complex.nonneg_iff.mp (h Complex.I (by simp))).2
    simp [Complex.add_im, Complex.mul_im] at h₁ hneg hᵢ
    have ha : a.im = 0 := by linarith
    have hc : c = star b := by
      apply Complex.ext
      · simpa [Complex.star_def] using (show c.re = b.re by linarith)
      · simpa [Complex.star_def] using (show c.im = -b.im by linarith)
    refine ⟨hc, Complex.le_def.mpr ⟨?_, by simpa using ha.symm⟩⟩
    obtain ⟨z, hz, hphase⟩ := Complex.exists_norm_eq_mul_self (-b)
    have hzre : (b * z).re = -‖b‖ := by
      have hre := congrArg Complex.re hphase
      simp only [norm_neg, Complex.ofReal_re, mul_neg, Complex.neg_re, mul_comm z b] at hre
      linarith
    have hmin := (Complex.nonneg_iff.mp (h z hz)).1
    rw [hc, ← star_mul, mul_comm z b] at hmin
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, hzre] at hmin
    simp only [Complex.ofReal_re]
    linarith
  · rintro ⟨rfl, ha⟩ z hz
    have hbz := neg_norm_le_re (b * z)
    rw [norm_mul, hz, mul_one] at hbz
    have hreal := Complex.le_def.mp ha
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hreal
    rw [← star_mul, mul_comm z b, Complex.nonneg_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    constructor <;> linarith [hreal.1, hreal.2]

private lemma matrix_criterion (a b c : ℂ) :
    (!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ↔
      c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a := by
  constructor
  · intro h
    apply (circle_criterion a b c).mp
    intro z hz
    have hzz : star z * z = 1 := by
      simp [Complex.conj_mul', hz]
    have hquad := h.dotProduct_mulVec_nonneg ![1, z]
    have heq :
        star (![1, z] : Fin 2 → ℂ) ⬝ᵥ
            ((!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, z]) =
          2 * (a + b * z + c * star z) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      simp only [starRingEnd_apply]
      calc
        _ = 2 * (a + b * z + c * star z) + a * (star z * z - 1) := by ring
        _ = _ := by rw [hzz, sub_self, mul_zero, add_zero]
    rw [heq, Complex.nonneg_iff, ← Complex.ofReal_ofNat,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hquad
    exact Complex.nonneg_iff.mpr ⟨by linarith [hquad.1], by linarith [hquad.2]⟩
  · rintro ⟨rfl, ha⟩
    obtain ⟨u, hu, hb⟩ := Complex.exists_norm_mul_eq_self b
    let r : ℝ := 2 * ‖b‖
    let v : Fin 2 → ℂ := ![u, 1]
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have ha' : r ≤ a.re := (Complex.le_def.mp ha).1
    have hare : a = (a.re : ℂ) := Complex.eq_re_of_ofReal_le ha
    have huu : u * star u = 1 := by simp [Complex.mul_conj', hu]
    have hentry : (r : ℂ) * u = 2 * b := by
      simp only [r, Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc
        _ = 2 * (u * (‖b‖ : ℂ)) := by ring
        _ = _ := by rw [hb]
    have hentry' : (r : ℂ) * star u = 2 * star b := by
      simpa [star_mul, mul_comm] using congrArg star hentry
    have hdecomp :
        (!![a, 2 * b; 2 * star b, a] : Matrix (Fin 2) (Fin 2) ℂ) =
          (a.re - r) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + r • vecMulVec v (star v) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
        Complex.real_smul, Matrix.one_apply]
      have hdiag : a = ((a.re - r : ℝ) : ℂ) + (r : ℂ) := by
        rw [← Complex.ofReal_add, sub_add_cancel]
        exact hare
      fin_cases i <;> fin_cases j
      · change a = ↑(a.re - r) * 1 + (r : ℂ) * (u * star u)
        simpa only [huu, mul_one] using hdiag
      · change 2 * b = ↑(a.re - r) * 0 + (r : ℂ) * (u * star 1)
        simpa only [star_one, mul_one, mul_zero, zero_add] using hentry.symm
      · change 2 * star b = ↑(a.re - r) * 0 + (r : ℂ) * (1 * star u)
        simpa only [one_mul, mul_zero, zero_add] using hentry'.symm
      · change a = ↑(a.re - r) * 1 + (r : ℂ) * (1 * star 1)
        simpa only [star_one, mul_one] using hdiag
    rw [hdecomp]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ha')).add
      ((Matrix.posSemidef_vecMulVec_self_star v).smul hr)

end OMA.S_mo_504020

theorem OMA.solution : type_of% @OMA.S_mo_504020.main := by
  intro a b c
  exact ⟨OMA.S_mo_504020.circle_criterion a b c, OMA.S_mo_504020.matrix_criterion a b c⟩
