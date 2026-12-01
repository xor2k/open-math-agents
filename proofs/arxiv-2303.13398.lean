import OMAStatements.S_arxiv_2303_13398

open OMA.S_arxiv_2303_13398

private theorem translate_comp (r : ℕ) (a b c d : ℤ)
    (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (magneticTranslate r a b φ) p q =
      phase r ^ (a * d - b * c) * magneticTranslate r (a + c) (b + d) φ p q := by
  have shift (x : ℝ) (u v : ℤ) :
      (x + (v : ℝ) / (2 * (r : ℝ) + 1)) + (u : ℝ) / (2 * (r : ℝ) + 1) =
        x + ((u + v : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by
    push_cast
    simp only [div_eq_mul_inv]
    ring
  simp only [magneticTranslate, phase]
  rw [shift p a c, shift q b d, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 2
  push_cast
  simp only [div_eq_mul_inv]
  ring

private theorem translate_curve (r : ℕ) (a b c d : ℤ)
    (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (curve r a b φ) p q =
      -(magneticTranslate r c d (magneticTranslate r a b φ) p q +
        magneticTranslate r c d (magneticTranslate r (-a) (-b) φ) p q) := by
  simp only [magneticTranslate, curve, mul_neg, mul_add]

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  simp only [curve, translate_curve, translate_comp]
  rw [show -a * d - -b * c = b * c - a * d by ring,
    show a * -d - b * -c = b * c - a * d by ring,
    show -a * -d - -b * -c = a * d - b * c by ring]
  rw [show -a + c = -(a - c) by ring, show -b + d = -(b - d) by ring,
    show a + -c = a - c by ring, show b + -d = b - d by ring,
    show -a + -c = -(a + c) by ring, show -b + -d = -(b + d) by ring]
  ring
