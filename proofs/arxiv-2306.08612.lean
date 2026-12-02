import OMAStatements.S_arxiv_2306_08612
import Mathlib

namespace XS2306

open Polynomial OMA.S_arxiv_2306_08612

lemma cubic_eq {K : Type} [Field K] {e3 e2 e1 e0 f3 f2 f1 f0 : K}
    (h : C e3 * X ^ 3 + C e2 * X ^ 2 + C e1 * X + C e0 = C f3 * X ^ 3 + C f2 * X ^ 2 + C f1 * X + C f0) :
    e3 = f3 ∧ e2 = f2 ∧ e1 = f1 ∧ e0 = f0 := by
  have h3 := congrArg (fun P => coeff P 3) h
  have h2 := congrArg (fun P => coeff P 2) h
  have h1 := congrArg (fun P => coeff P 1) h
  have h0 := congrArg (fun P => coeff P 0) h
  simp [coeff_X, coeff_C, coeff_X_pow] at h3 h2 h1 h0
  exact ⟨h3, h2, h1, h0⟩

lemma shape_nf {K : Type} [Field K] (μ a b c d : K) :
    shapeAt μ (C a*X+C b) (C c*X+C d) =
      C 0 * X ^ 3 + C (a^2 - μ*c^2) * X ^ 2 + C (2*a*b - 2*μ*c*d) * X + C (b^2 - μ*d^2) := by
  simp only [shapeAt, map_sub, map_mul, map_pow, map_ofNat, map_zero]; ring

lemma shape_nf' {K : Type} [Field K] (l μ : K) :
    C l * shape μ = C 0 * X ^ 3 + C l * X ^ 2 + C 0 * X + C (-(l*μ)) := by
  simp only [shape, map_neg, map_mul, map_zero]; ring

lemma pos_nf {K : Type} [Field K] (q : Standard K) (a b c d : K) :
    positionAt q (C a*X+C b) (C c*X+C d) =
      C (q.h * cubeFirst q.μ a c + q.k * cubeSecond q.μ a c) * X ^ 3
      + C (q.h * (3*a^2*b + 3*q.μ*(b*c^2 + 2*a*c*d)) + q.k * (3*(2*a*b*c + a^2*d) + 3*q.μ*c^2*d)) * X ^ 2
      + C (q.h * (3*a*b^2 + 3*q.μ*(a*d^2 + 2*b*c*d)) + q.k * (3*(b^2*c + 2*a*b*d) + 3*q.μ*c*d^2)) * X
      + C (q.h * (b^3 + 3*q.μ*b*d^2) + q.k * (3*b^2*d + q.μ*d^3)) := by
  simp only [positionAt, cubeFirst, cubeSecond, map_add, map_mul, map_pow, map_ofNat]; ring

lemma cubic_congr {K : Type} [Field K] {e3 e2 e1 e0 f3 f2 f1 f0 : K}
    (h3 : e3 = f3) (h2 : e2 = f2) (h1 : e1 = f1) (h0 : e0 = f0) :
    C e3 * X ^ 3 + C e2 * X ^ 2 + C e1 * X + C e0 = C f3 * X ^ 3 + C f2 * X ^ 2 + C f1 * X + C f0 := by
  rw [h3, h2, h1, h0]

lemma pos_nf' {K : Type} [Field K] (p : Standard K) (l : K) :
    C l * position p = C (l * p.h) * X ^ 3 + C (l * (3 * p.k)) * X ^ 2 + C (l * (3 * p.μ * p.h)) * X
      + C (l * (p.μ * p.k)) := by
  simp only [position, map_add, map_mul]; ring

end XS2306

open Polynomial XS2306 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08612.main := by
  intro K _ h2 p q hp hq
  constructor
  · rintro ⟨a, b, c, d, l, hdet, hl, hs, hpos⟩
    rw [shape_nf, shape_nf'] at hs
    rw [pos_nf, pos_nf'] at hpos
    obtain ⟨-, s2, s1, s0⟩ := cubic_eq hs
    obtain ⟨p3, -, -, p0⟩ := cubic_eq hpos
    have hab : a * b = q.μ * c * d := by
      have : (2 : K) * (a * b - q.μ * c * d) = 0 := by linear_combination s1
      have := (mul_eq_zero.1 this).resolve_left h2
      linear_combination this
    obtain ⟨s, hb, hd⟩ : ∃ s, b = q.μ * c * s ∧ d = a * s := by
      by_cases ha : a = 0
      · have hc : c ≠ 0 := by rintro rfl; apply hl; rw [← s2, ha]; ring
        have hd0 : d = 0 := by
          rw [ha, zero_mul] at hab
          rcases mul_eq_zero.1 hab.symm with h | h
          · rcases mul_eq_zero.1 h with h' | h'
            · exact absurd h' hq.1
            · exact absurd h' hc
          · exact h
        refine ⟨b / (q.μ * c), ?_, ?_⟩
        · field_simp [hq.1, hc]
        · rw [hd0, ha, zero_mul]
      · refine ⟨d / a, ?_, ?_⟩
        · field_simp
          linear_combination hab
        · field_simp
    have hμ : p.μ = q.μ * s ^ 2 := by
      have : l * (p.μ - q.μ * s ^ 2) = 0 := by
        rw [hb, hd] at s0
        linear_combination s0 + q.μ * s ^ 2 * s2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hl)
    refine ⟨s, a, c, hμ, ?_, ?_, ?_⟩
    · rw [OMA.S_arxiv_2306_08612.norm, s2]; exact hl
    · rw [OMA.S_arxiv_2306_08612.norm, s2]; exact p3.symm
    · rw [OMA.S_arxiv_2306_08612.norm, s2]
      have hpm : p.μ ≠ 0 := hp.1
      have : p.μ * (l * p.k - s * (q.μ*q.h * OMA.S_arxiv_2306_08612.cubeSecond q.μ a c + q.k * OMA.S_arxiv_2306_08612.cubeFirst q.μ a c)) = 0 := by
        rw [hb, hd] at p0
        simp only [OMA.S_arxiv_2306_08612.cubeFirst, OMA.S_arxiv_2306_08612.cubeSecond]
        rw [hμ] at p0 ⊢
        linear_combination -p0
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hpm)
  · rintro ⟨s, a, c, hμ, hn, h1, h2'⟩
    have hs : s ≠ 0 := by rintro rfl; apply hp.1; rw [hμ]; ring
    simp only [OMA.S_arxiv_2306_08612.norm, OMA.S_arxiv_2306_08612.cubeFirst,
      OMA.S_arxiv_2306_08612.cubeSecond] at hn h1 h2'
    refine ⟨a, q.μ * c * s, c, a * s, a ^ 2 - q.μ * c ^ 2, ?_, hn, ?_, ?_⟩
    · have : a * (a * s) - q.μ * c * s * c = s * (a ^ 2 - q.μ * c ^ 2) := by ring
      rw [this]; exact mul_ne_zero hs hn
    · rw [shape_nf, shape_nf']
      apply cubic_congr
      · rfl
      · rfl
      · ring
      · linear_combination (a^2 - q.μ*c^2) * hμ
    · rw [pos_nf, pos_nf']
      simp only [OMA.S_arxiv_2306_08612.cubeFirst, OMA.S_arxiv_2306_08612.cubeSecond]
      apply cubic_congr
      · linear_combination -h1
      · linear_combination (-3) * h2'
      · linear_combination (-3*q.μ*s^2) * h1 + (-3*(a ^ 2 - q.μ * c ^ 2)*p.h) * hμ
      · linear_combination (-q.μ*s^2) * h2' + (-(a ^ 2 - q.μ * c ^ 2)*p.k) * hμ
