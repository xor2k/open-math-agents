import OMAStatements.S_mo_141826
import Mathlib

open MvPolynomial OMA.S_mo_141826 in
theorem OMA.solution : type_of% @OMA.S_mo_141826.main := by
  refine ⟨fun t => ⟨?_, fun ht => ?_⟩, fun t w ht hw => ?_⟩
  · rintro ⟨p, hp, -, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp [hesse, pderiv_X, Pi.single_apply] at h0 h1 h2
    have e0 : p 0 ^ 2 = t * p 1 * p 2 := by linear_combination h0 / 3
    have e1 : p 1 ^ 2 = t * p 0 * p 2 := by linear_combination h1 / 3
    have e2 : p 2 ^ 2 = t * p 0 * p 1 := by linear_combination h2 / 3
    by_cases hx : p 0 * p 1 * p 2 = 0
    · exfalso
      apply hp
      have k0 : p 0 ^ 3 = 0 := by linear_combination p 0 * e0 + t * hx
      have k1 : p 1 ^ 3 = 0 := by linear_combination p 1 * e1 + t * hx
      have k2 : p 2 ^ 3 = 0 := by linear_combination p 2 * e2 + t * hx
      funext i
      fin_cases i
      · exact pow_eq_zero_iff (three_ne_zero) |>.1 k0
      · exact pow_eq_zero_iff (three_ne_zero) |>.1 k1
      · exact pow_eq_zero_iff (three_ne_zero) |>.1 k2
    · have h : (p 0 * p 1 * p 2) ^ 2 * (t ^ 3 - 1) = 0 := by
        have : p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 2
            = (t * p 1 * p 2) * (t * p 0 * p 2) * (t * p 0 * p 1) := by rw [e0, e1, e2]
        linear_combination -this
      have := (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 hx)
      linear_combination this
  · refine ⟨![1, t, t], fun h => one_ne_zero (congrFun h 0), ?_, ?_⟩
    · simp [hesse]
      linear_combination -ht
    · intro i
      fin_cases i <;> simp [hesse, pderiv_X, Pi.single_apply]
      · linear_combination -3 * ht
      · ring
      · ring
  · have hs : w ^ 2 + w + 1 = 0 := by
      have h := hw.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at h
      linear_combination h
    constructor
    · have hT : (C t : MvPolynomial (Fin 3) ℂ) ^ 3 = 1 := by rw [← C_pow, ht, C_1]
      have hW : (C w : MvPolynomial (Fin 3) ℂ) ^ 2 + C w + 1 = 0 := by
        rw [← C_pow, ← C_1, ← C_add, ← C_add, hs, C_0]
      have h2 : (C (w ^ 2) : MvPolynomial (Fin 3) ℂ) = -1 - C w := by
        rw [C_pow]; linear_combination hW
      have h3 : (C (3 * t) : MvPolynomial (Fin 3) ℂ) = 3 * C t := by
        rw [C_mul]; rfl
      unfold hesse linForm
      rw [h2, h3, C_1]
      linear_combination (-X 0 ^ 3) * hT - (C t * X 0 + X 1 + X 2) *
        (2 * X 1 * X 2 - X 1 ^ 2 - X 2 ^ 2) * hW
    · intro p h1 h2 h3
      simp [linForm] at h1 h2 h3
      have t0 : t ≠ 0 := by rintro rfl; norm_num at ht
      have w0 : w ≠ 0 := hw.ne_zero (by norm_num)
      have w1 : w ≠ 1 := hw.ne_one (by norm_num)
      have a0 : p 0 = 0 := by
        have : t * p 0 = 0 := by
          linear_combination (h1 + h2 + h3) / 3 - (p 1 + p 2) / 3 * hs
        exact (mul_eq_zero.1 this).resolve_left t0
      rw [a0] at h1 h2
      have a1 : p 1 = 0 := by
        have : w * (w - 1) * p 1 = 0 := by linear_combination w ^ 2 * h1 - h2
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero w0 (sub_ne_zero.2 w1))
      have a2 : p 2 = 0 := by rw [a1] at h1; linear_combination h1
      funext i
      fin_cases i
      · exact a0
      · exact a1
      · exact a2
