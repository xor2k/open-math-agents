import OMAStatements.S_mo_111708
import Mathlib

open OMA.S_mo_111708

namespace QuadricProof

lemma kernel7 {R : Type} [CommRing R] (x : Fin 7 → R) (g : ∀ i, gradE7 x i = 0) :
    (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 3 = x 5 ∧ x 6 = x 5) ∧
    qE7 x = x 5 * x 5 := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  simp only [gradE7] at g0 g1 g2 g3 g4 g5 g6
  have e : x 0 = 2 * x 5 := by
    linear_combination -g1 - 2 * g2 - g6 - 2 * g3 - 2 * g4 - 2 * g5
  have t : 2 * x 5 = 0 := by
    linear_combination 2 * g0 + g1 - 3 * e - g3 - 2 * g4 - 3 * g5
  have h0 := e.trans t
  have h1 : x 1 = 0 := by linear_combination 2 * h0 - g0
  have h2 : x 2 = 0 := by linear_combination -h0 + 2 * h1 - g1
  have h4 : x 4 = 0 := by linear_combination t - g5
  have h3 : x 3 = x 5 := by linear_combination -g4 + 2 * h4 - t
  have h6 : x 6 = x 5 := by linear_combination -g2 - h1 + 2 * h2 - h3 - t
  refine ⟨⟨h0, h1, h2, h4, h3, h6⟩, ?_⟩
  unfold qE7
  rw [h0, h1, h2, h3, h4, h6]
  linear_combination x 5 * t

lemma kernel8 (R : Type) [CommRing R] (x : Fin 8 → R) (g : ∀ i, gradE8 x i = 0) :
    ∀ i, x i = 0 := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  simp only [gradE8] at g0 g1 g2 g3 g4 g5 g6 g7
  have e : x 0 = 2 * x 6 := by
    linear_combination -g1 - 2 * g2 - g7 - 2 * g3 - 2 * g4 - 2 * g5 - 2 * g6
  have h6 : x 6 = 0 := by
    linear_combination 2 * g0 + g1 - 3 * e - g3 - 2 * g4 - 3 * g5 - 4 * g6
  have h0 : x 0 = 0 := by linear_combination e + 2 * h6
  have h1 : x 1 = 0 := by linear_combination 2 * h0 - g0
  have h2 : x 2 = 0 := by linear_combination -h0 + 2 * h1 - g1
  have h5 : x 5 = 0 := by linear_combination 2 * h6 - g6
  have h4 : x 4 = 0 := by linear_combination 2 * h5 - h6 - g5
  have h3 : x 3 = 0 := by linear_combination 2 * h4 - h5 - g4
  have h7 : x 7 = 0 := by linear_combination -h1 + 2 * h2 - h3 - g2
  intro i
  fin_cases i <;> assumption

lemma integral8 (x : Fin 8 → ℤ) (hq : qE8 x = 0) : ∀ i, x i = 0 := by
  have h :
      (x 0 - 2 * x 1 + 2 * x 7)^2 + (-x 0 + 2 * x 1 - 2 * x 2 + 2 * x 7)^2 +
      (-x 0 + 2 * x 2 - 2 * x 3)^2 + (-x 0 + 2 * x 3 - 2 * x 4)^2 +
      (-x 0 + 2 * x 4 - 2 * x 5)^2 + (-x 0 + 2 * x 5 - 2 * x 6)^2 +
      (-x 0 + 2 * x 6)^2 + (x 0)^2 = 0 := by
    unfold qE8 at hq
    linear_combination 8 * hq
  simp (disch := positivity) only [add_eq_zero_iff_of_nonneg, sq_eq_zero_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h0⟩
  intro i
  fin_cases i
  · exact h0
  · change x 1 = 0
    omega
  · change x 2 = 0
    omega
  · change x 3 = 0
    omega
  · change x 4 = 0
    omega
  · change x 5 = 0
    omega
  · change x 6 = 0
    omega
  · change x 7 = 0
    omega

lemma integral7 (x : Fin 7 → ℤ) (hq : qE7 x = 0) : ∀ i, x i = 0 := by
  let y : Fin 8 → ℤ := ![x 0, x 1, x 2, x 3, x 4, x 5, 0, x 6]
  have hy : qE8 y = 0 := by
    simpa [qE8, y, qE7] using hq
  have h := integral8 y hy
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 7

lemma point7 (R : Type) [CommRing R] (i : R) (hi : i * i + 1 = 0) :
    ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0 := by
  refine ⟨![1, 0, i, 0, 0, 0, 0], rfl, ?_⟩
  simpa [qE7, add_comm] using hi

lemma point8 (R : Type) [CommRing R] (i : R) (hi : i * i + 1 = 0) :
    ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0 := by
  refine ⟨![1, 0, i, 0, 0, 0, 0, 0], rfl, ?_⟩
  simpa [qE8, add_comm] using hi

lemma binary (a b c : ℤ) (h : 4 * a * c - b * b = 1 ∨ 4 * a * c - b * b = -1) :
    4 * a * c - b * b = -1 ∧ ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ qBin a b c x y = 0 := by
  have hd : 4 * a * c - b * b = -1 := by
    rcases h with h | h
    · rw [mul_assoc] at h
      have hb : b * b % 4 = 0 ∨ b * b % 4 = 1 := by
        rw [Int.mul_emod]
        have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr <;> norm_num [hr]
      omega
    · exact h
  refine ⟨hd, ?_⟩
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [qBin, ha]⟩
  refine ⟨1 - b, 2 * a, Or.inr (by omega), ?_⟩
  unfold qBin
  linear_combination a * hd

end QuadricProof

open QuadricProof

theorem OMA.solution : type_of% @OMA.S_mo_111708.main := by
  refine ⟨⟨?_, ?_, integral7, ⟨?_, point7⟩, ?_⟩,
    ⟨kernel8, integral8, ⟨?_, point8⟩⟩, binary⟩
  · intro R _ _ x hq g i
    obtain ⟨⟨h0, h1, h2, h4, h3, h6⟩, he⟩ := kernel7 x g
    have h5 : x 5 = 0 := mul_self_eq_zero.mp (he.symm.trans hq)
    replace h3 := h3.trans h5
    replace h6 := h6.trans h5
    fin_cases i <;> assumption
  · intro R _ ht x
    refine ⟨⟨fun g => (kernel7 x g).1, ?_⟩, fun g => (kernel7 x g).2⟩
    rintro ⟨h0, h1, h2, h4, h3, h6⟩ j
    have hn : -x 5 = x 5 := by linear_combination -x 5 * ht
    fin_cases j <;> simp [gradE7, h0, h1, h2, h3, h4, h6, ht, hn]
  · intro R _ ht
    exact point7 R 1 (by rw [one_mul, one_add_one_eq_two, ht])
  · intro k
    constructor
    · rintro ⟨x, y, hq, ⟨i, hi⟩, _⟩
      exact hi (integral7 x hq i)
    · intro R _ i hi
      obtain ⟨x, hx, hq⟩ := point7 R i hi
      exact ⟨x, fun _ => 1, hx, rfl, hq⟩
  · intro R _ ht
    exact point8 R 1 (by rw [one_mul, one_add_one_eq_two, ht])
