import OMAStatements.S_mo_352320

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [OMA.S_mo_352320.fiber]
  · intro s hs
    rw [Ideal.eq_top_iff_one]
    have hX : (X : ℚ[X]) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (by simp)
    have hXs : (X + C s : ℚ[X]) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (by simp)
    have hCs : C s ∈ OMA.S_mo_352320.fiber s := by
      simpa using Ideal.sub_mem _ hXs hX
    have h1 : C s⁻¹ * C s = (1 : ℚ[X]) := by
      rw [← map_mul, inv_mul_cancel₀ hs, map_one]
    rw [← h1]
    exact Ideal.mul_mem_left _ (C s⁻¹) hCs
