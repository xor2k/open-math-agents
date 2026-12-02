import OMAStatements.S_oeis_a286430
import Mathlib

namespace A286430H
open PowerSeries

theorem key (a : ℕ → ℕ)
    (h2 : ∀ (n : ℕ), 2 < n → (a n:ℤ) = 3*(a (n-1):ℤ)-3*(a (n-2):ℤ)+a (n-3))
    (h3 : PowerSeries.mk (fun n => (a n : ℤ)) * (1-X)^3 = 2*X^4*(18-15*X+5*X^2)) : False := by
  set A := PowerSeries.mk (fun n => (a n : ℤ)) with hA
  have e : A * ((1:PowerSeries ℤ)-X)^3 = A - C (3:ℤ) * (A * X) + C (3:ℤ) * (A * X^2) - A * X^3 := by
    simp only [map_ofNat]; ring
  have e2 : (2*X^4*(18-15*X+5*X^2) : PowerSeries ℤ) = C (36:ℤ) * X^4 - C (30:ℤ) * X^5 + C (10:ℤ) * X^6 := by
    simp only [map_ofNat]; ring
  rw [e, e2] at h3
  have c4 := congrArg (coeff 4) h3
  have c3 := congrArg (coeff 3) h3
  have c2 := congrArg (coeff 2) h3
  have c1 := congrArg (coeff 1) h3
  have c0 := congrArg (coeff 0) h3
  have r := h2 4 (by norm_num)
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow', hA, coeff_mk] at c4 c3 c2 c1 c0
  norm_num [PowerSeries.coeff_succ_mul_X, coeff_mk] at c4 c3 c2 c1 c0 r
  rw [map_ofNat] at c4
  omega
end A286430H

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286430.main) := by
  rintro ⟨-, h2, h3⟩
  exact A286430H.key OMA.S_oeis_a286430.leastWater h2 h3
