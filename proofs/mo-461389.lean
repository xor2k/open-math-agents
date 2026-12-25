import OMAStatements.S_mo_461389
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_461389.main := by
  intro Ω _ μ X t ht hi hX hE
  obtain ⟨E, hE, hb⟩ := hE
  obtain ⟨n, hn⟩ := exists_nat_gt ((∫ w, E w ∂μ) / t)
  have h1 : (∫ w, (∑ i ∈ Finset.range n, X i w ^ 2) ∂μ) ≤ ∫ w, E w ∂μ :=
    integral_mono (integrable_finset_sum _ (fun i _ => hi i)) hE (fun w => hb n w)
  rw [integral_finset_sum _ (fun i _ => hi i)] at h1
  simp only [hX, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [div_lt_iff₀ ht] at hn
  linarith
