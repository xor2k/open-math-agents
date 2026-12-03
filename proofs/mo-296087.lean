import OMAStatements.S_mo_296087
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hw hsum heq
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum_int : (∑ i : Fin n, ∫ ω, w i ω ∂μ) = ∫ ω, ∑ i : Fin n, w i ω ∂μ :=
    (integral_finsetSum Finset.univ (fun i _ => hw i)).symm
  have hint_sum_eq_one : (∫ ω, ∑ i : Fin n, w i ω ∂μ) = 1 := by
    rw [integral_congr_ae hsum]
    simp
  have hc : ∀ i : Fin n, (∫ ω, w i ω ∂μ) = (n : ℝ)⁻¹ := by
    have hconst : (∑ i : Fin n, ∫ ω, w i ω ∂μ) = (n : ℝ) * ∫ ω, w i₀ ω ∂μ := by
      calc
        (∑ i : Fin n, ∫ ω, w i ω ∂μ) = ∑ _i : Fin n, ∫ ω, w i₀ ω ∂μ :=
          Finset.sum_congr rfl (fun i _ => heq i i₀)
        _ = (n : ℝ) * ∫ ω, w i₀ ω ∂μ := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hprod : (n : ℝ) * ∫ ω, w i₀ ω ∂μ = 1 := by
      rw [← hconst, hsum_int, hint_sum_eq_one]
    have hi₀ : (∫ ω, w i₀ ω ∂μ) = (n : ℝ)⁻¹ :=
      (eq_inv_of_mul_eq_one_right hprod)
    intro i
    rw [heq i i₀, hi₀]
  have hp_int : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun ω => p i * w i ω) μ :=
    fun i _ => (hw i).const_mul (p i)
  calc
    (∫ ω, ∑ i : Fin n, p i * w i ω ∂μ)
        = ∑ i : Fin n, ∫ ω, p i * w i ω ∂μ := integral_finsetSum Finset.univ hp_int
    _ = ∑ i : Fin n, p i * ∫ ω, w i ω ∂μ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact integral_const_mul (p i) (w i)
    _ = ∑ i : Fin n, p i * (n : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hc i]
    _ = (∑ i : Fin n, p i) * (n : ℝ)⁻¹ := (Finset.sum_mul Finset.univ p (n : ℝ)⁻¹).symm
    _ = (∑ i : Fin n, p i) / (n : ℝ) := (div_eq_mul_inv (∑ i : Fin n, p i) (n : ℝ)).symm
