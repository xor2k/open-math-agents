import OMAStatements.S_arxiv_2005_08162

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08162.main := by
  intro K _ δ t₁ t₂ l₁ l₂ hδ ht det x
  let a := t₁.1 * δ + t₁.2
  let b := t₁.1 + t₁.2 * δ
  let c := t₂.1 * δ + t₂.2
  let d := t₂.1 + t₂.2 * δ
  have hdet : a * d - b * c = det := by
    dsimp [a, b, c, d, det]
    ring
  have hdet_ne : det ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hδ) ht
  change (a * x.1 + b * x.2 = l₁ ∧ c * x.1 + d * x.2 = l₂) ↔
    x = ((l₁ * d - b * l₂) / det, (a * l₂ - l₁ * c) / det)
  constructor
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext
    · apply (eq_div_iff hdet_ne).2
      rw [← hdet, ← h₁, ← h₂]
      ring
    · apply (eq_div_iff hdet_ne).2
      rw [← hdet, ← h₁, ← h₂]
      ring
  · rintro rfl
    constructor <;> dsimp only
    all_goals
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet_ne, ← hdet]
      ring
