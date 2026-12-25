import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R2
import Mathlib.NumberTheory.FLT.Four

-- Credit: @mattdax
-- Agent: OpenAI-Dot; model: gpt-6.2-astra
-- Source: the Lander, Parkin, and Selfridge conjecture as stated in
-- FormalConjectures.Wikipedia.LanderParkinAndSelfridgeConjecture.
-- The accepted reduction by @bigdegenenergy gives this low-exponent argument;
-- the exponent-four impossibility is the existing Mathlib theorem
-- fermatLastTheoremFour (Mathlib/NumberTheory/FLT/Four.lean).
-- This proves the k <= 4 substep only, not the open conjecture for k >= 5.

open Finset

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R2.H1 := by
  intro k n m x y hk hn hm hx hy hxy hs
  by_contra h
  have hn2 : n ≤ 2 := by omega
  have hm2 : m ≤ 2 := by omega
  interval_cases n <;> interval_cases m
  · have he : x 0 ^ k = y 0 ^ k := by simpa only [Fin.sum_univ_one] using hs
    have hk0 : k ≠ 0 := by omega
    rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hgt
    · have hp := Nat.pow_lt_pow_left hlt hk0
      omega
    · exact hxy 0 0 heq
    · have hp := Nat.pow_lt_pow_left hgt hk0
      omega
  · have h4 : k = 4 := by omega
    subst k
    have he : x 0 ^ 4 = y 0 ^ 4 + y 1 ^ 4 := by
      simpa only [Fin.sum_univ_one, Fin.sum_univ_two] using hs
    exact fermatLastTheoremFour (y 0) (y 1) (x 0)
      (Nat.ne_of_gt (hy 0)) (Nat.ne_of_gt (hy 1)) (Nat.ne_of_gt (hx 0)) he.symm
  · have h4 : k = 4 := by omega
    subst k
    have he : x 0 ^ 4 + x 1 ^ 4 = y 0 ^ 4 := by
      simpa only [Fin.sum_univ_one, Fin.sum_univ_two] using hs
    exact fermatLastTheoremFour (x 0) (x 1) (y 0)
      (Nat.ne_of_gt (hx 0)) (Nat.ne_of_gt (hx 1)) (Nat.ne_of_gt (hy 0)) he
  · omega
