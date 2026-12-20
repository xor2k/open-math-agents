import OMAStatements.S_mo_500209
import Mathlib

namespace OMA_Helpers

theorem key (c : ℚ) (hc : ¬ IsSquare c) (r q : ℚ) (h : r*r = c*(q*q)) : q = 0 := by
  by_contra hq
  apply hc
  refine ⟨r/q, ?_⟩
  field_simp
  linarith

end OMA_Helpers

open OMA.S_mo_500209 in
theorem OMA.solution : type_of% @OMA.S_mo_500209.main := by
  have n3 : ¬ IsSquare (3:ℚ) := by norm_num
  have n2 : ¬ IsSquare (2:ℚ) := by norm_num
  have n6 : ¬ IsSquare (6:ℚ) := by norm_num
  have n32 : ¬ IsSquare ((3:ℚ)/2) := by norm_num
  refine ⟨⟨0, 1, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro p q (⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩)
    · refine ⟨?_, OMA_Helpers.key 3 n3 r q (by linarith)⟩
      have := OMA_Helpers.key 3 n3 (3*s) p (by nlinarith)
      exact this
    · refine ⟨OMA_Helpers.key 2 n2 s p (by nlinarith), OMA_Helpers.key 2 n2 r q (by linarith)⟩
    · refine ⟨?_, OMA_Helpers.key 6 n6 r q (by linarith)⟩
      have hs := OMA_Helpers.key (3/2) n32 p s (by nlinarith)
      subst hs
      nlinarith
  · intro a b m n D hD
    have hQ : ∀ x y z, 0 ≤ a*(x*x+y*y) + b*z*z - 2*z*(m*x+n*y) := by
      intro x y z
      have := hD x y z
      unfold degree at this
      have h0 : (0:ℤ) ≤ D x y z := Int.natCast_nonneg _
      linarith
    have ha := hQ 1 0 0
    have hb := hQ 0 0 1
    rcases lt_or_eq_of_le (show 0 ≤ a by linarith) with ha | ha
    · have := hQ m n a
      have h2 : 0 ≤ a * (a*b - m*m - n*n) := by nlinarith
      have := nonneg_of_mul_nonneg_right h2 ha
      linarith
    · subst ha
      have := hQ (m*(b+1)) (n*(b+1)) 1
      have hb' : 0 ≤ b := by linarith
      have ht : 0 ≤ m*m+n*n := by nlinarith [sq_nonneg m, sq_nonneg n]
      by_contra hc
      have ht1 : 1 ≤ m*m+n*n := by linarith
      have : b + 1 ≤ (b+1)*(m*m+n*n) := by nlinarith
      nlinarith
