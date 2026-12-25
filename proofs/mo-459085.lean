import OMAStatements.S_mo_459085
import Mathlib

open OMA.S_mo_459085

theorem OMA.solution : type_of% @OMA.S_mo_459085.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 3 | p1, p1 != +-1, |p1| >= 3 if nonzero, p1 = 3 => sigma = 1
    intro σ p1 h
    refine ⟨⟨σ, by omega⟩, by omega, by omega, fun hne => ?_, by omega⟩
    by_cases hp : 0 ≤ p1
    · rw [abs_of_nonneg hp]; omega
    · rw [abs_of_neg (by omega)]; omega
  · -- (2) Connected sum and orientation reversal preserve 3 * sigma = p1
    intro s1 p1 s2 p2 h1 h2
    exact ⟨by omega, by omega⟩
  · -- (3) Parity congruence: Even (bp + bm) <-> Even (3 * (bp - bm))
    intro bp bm p1 h
    subst h
    constructor
    · rintro ⟨k, hk⟩; exact ⟨3 * (k - bm), by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k - bp + 2 * bm, by omega⟩
  · -- (4) Rokhlin mod-16 signature divisibility implies 48 | p1
    intro σ p1 h ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · -- (5) CP^2, S^2 x S^2, and K3-lattice signature / p_1 values
    dsimp only; refine ⟨by norm_num, by norm_num, by norm_num, ⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩⟩
