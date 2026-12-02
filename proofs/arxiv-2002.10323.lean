import OMAStatements.S_arxiv_2002_10323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_10323.main := by
  intro G _ φ hφ
  have key : ∀ a b : G, |φ a + φ b - φ (a * b)| ≤ OMA.S_arxiv_2002_10323.defect φ := fun a b =>
    le_ciSup (f := fun p : G × G => |φ p.1 + φ p.2 - φ (p.1 * p.2)|) hφ (a, b)
  have D0 : 0 ≤ OMA.S_arxiv_2002_10323.defect φ := le_trans (abs_nonneg _) (key 1 1)
  have lists : ∀ l : List G, l ≠ [] →
      |(l.map φ).sum - φ l.prod| ≤ ((l.length : ℝ) - 1) * OMA.S_arxiv_2002_10323.defect φ := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      by_cases ht : t = []
      · subst ht; simp
      · have h1 := ih ht
        have h2 := key a t.prod
        have hl : (1:ℝ) ≤ t.length := by
          exact_mod_cast List.length_pos_iff.mpr ht
        simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons]
        push_cast
        have : φ a + ((t.map φ).sum) - φ (a * t.prod)
            = (φ a + φ t.prod - φ (a * t.prod)) + ((t.map φ).sum - φ t.prod) := by ring
        rw [this]
        calc _ ≤ |φ a + φ t.prod - φ (a * t.prod)| + |(t.map φ).sum - φ t.prod| := abs_add_le _ _
          _ ≤ _ := by nlinarith
  have comm : ∀ g h : G, |φ (g * h * g⁻¹ * h⁻¹)| ≤ 3 * OMA.S_arxiv_2002_10323.defect φ := by
    intro g h
    have e1 := key (g * h * g⁻¹ * h⁻¹) (h * g)
    have e2 := key g h
    have e3 := key h g
    have : g * h * g⁻¹ * h⁻¹ * (h * g) = g * h := by group
    rw [this] at e1
    rw [abs_le] at *
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  refine ⟨lists, fun _ g h => comm g h, fun g h => ?_⟩
  linarith [comm g h]
