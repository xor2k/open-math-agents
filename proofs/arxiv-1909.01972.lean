import OMAStatements.S_arxiv_1909_01972
import Mathlib

open MeasureTheory

private lemma sum_green_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    (f : ℝ → V → ℝ) (hf_sum : ∀ t, ∑ i, f t i = 1)
    (hf_int : ∀ i, IntegrableOn (fun t => f t i - (Fintype.card V : ℝ)⁻¹) (Set.Ioi 0)) :
    ∑ i, (∫ t in Set.Ioi (0 : ℝ), f t i - (Fintype.card V : ℝ)⁻¹) = 0 := by
  rw [← integral_finsetSum _ (fun i _ => hf_int i)]
  have hzero : (fun t => ∑ i : V, (f t i - (Fintype.card V : ℝ)⁻¹)) = 0 := by
    ext t
    simp [Finset.sum_sub_distrib, hf_sum t]
  rw [hzero]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hintP hintφ hcov
  have h1 : ∀ x, ∑ y, OMA.S_arxiv_1909_01972.green P x y = 0 :=
    fun x => sum_green_eq_zero (fun t y => P t x y) (fun t => hrow t x) (hintP x)
  have h2 : ∀ y, ∑ x, OMA.S_arxiv_1909_01972.green P x y = 0 :=
    fun y => sum_green_eq_zero (fun t x => P t x y) (fun t => hcol t y) (fun x => hintP x y)
  refine ⟨h1, h2, ?_⟩
  have h_sq : (fun ω => (∑ x, φ x ω) ^ 2) = fun ω => ∑ x, ∑ y, φ x ω * φ y ω := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
  have hint_sq : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    rw [h_sq]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hintφ x y
  have hint_eq : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    rw [h_sq, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hintφ x y]
    simp_rw [integral_finsetSum _ fun y _ => hintφ _ y, hcov, h1, Finset.sum_const_zero]
  have hae : ∀ᵐ ω ∂μ, (∑ x, φ x ω) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint_sq).mp hint_eq
  filter_upwards [hae] with ω hω
  rw [sq_eq_zero_iff.mp hω, zero_div]
