import OMAStatements.S_mo_492457
import Mathlib

open Filter Set Topology OMA.S_mo_492457

theorem OMA.solution : type_of% @OMA.S_mo_492457.main := by
  have hne : projection (Real.sqrt 2) ≠ 0 := by
    intro h
    have : Real.sqrt 2 ∈ rationalSubgroup := (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨q, hq⟩ := this
    exact irrational_sqrt_two ⟨q, hq⟩
  refine ⟨⟨0, 0, projection (Real.sqrt 2), projection (Real.sqrt 2),
    fun _ => projection (Real.sqrt 2), 0, fun _ => 0, contDiffOn_const, rfl, rfl, rfl, rfl,
    fun _ _ => ⟨rfl, rfl⟩, tendsto_const_nhds, tendsto_const_nhds, hne, hne⟩, ?_⟩
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  intro τ hc hT
  letI := τ
  have hcl : IsClosed (projection ⁻¹' {(0 : Character)}) :=
    (isClosed_singleton (x := (0 : Character))).preimage hc
  have hsub : range ((↑) : ℚ → ℝ) ⊆ projection ⁻¹' {(0 : Character)} := by
    rintro _ ⟨q, rfl⟩
    show projection (q : ℝ) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨q, rfl⟩
  have h2 : Real.sqrt 2 ∈ projection ⁻¹' {(0 : Character)} := by
    have := closure_minimal hsub hcl
    exact this (hd.closure_range ▸ mem_univ _)
  exact hne h2
