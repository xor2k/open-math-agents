import OMAStatements.S_arxiv_2503_04255
open OMA.S_arxiv_2503_04255
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  change (∫ z : ℝ × ℝ, (f i z.1 * g i z.2) * (r j z.1 * u j z.2)) =
    (∫ x : ℝ, f i x * r j x) * (∫ y : ℝ, g i y * u j y)
  calc
    _ = ∫ z : ℝ × ℝ, (f i z.1 * r j z.1) * (g i z.2 * u j z.2) := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_mul_mul_comm _ _ _ _)
    _ = _ := by
      exact integral_prod_mul (fun x : ℝ => f i x * r j x) (fun y : ℝ => g i y * u j y)
