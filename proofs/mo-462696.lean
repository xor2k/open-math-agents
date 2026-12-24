import OMAStatements.S_mo_462696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462696.main := by
  intro X G I act J σ a x₀ i₀ _ hact hlt P
  refine ⟨fun g x => ?_, fun h => ?_⟩
  · change (∑' i, a i (act g x)) = J g x * ∑' i, a i x
    simp_rw [hact]
    rw [tsum_mul_left, (σ g).tsum_eq (fun i => a i x)]
  · change (∑' i, a i x₀) = 0 at h
    rw [h, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
