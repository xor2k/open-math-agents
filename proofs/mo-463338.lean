import OMAStatements.S_mo_463338
open OMA.S_mo_463338
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  classical
  intro n d hnd v
  let A : Set (Fin d → ℝ) := {x | ‖x‖ ≤ 1 ∧
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}
  change interior A = ∅ ∧ volume A = 0
  let F : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    ∑ i, (LinearMap.proj i).smulRight (v i)
  have hF (c : Fin n → ℝ) : F c = ∑ i, c i • v i := by
    simp [F, LinearMap.sum_apply]
  have hproper : LinearMap.range F ≠ ⊤ := by
    intro htop
    have hrank := LinearMap.finrank_range_le F
    rw [htop] at hrank
    simp [finrank_top] at hrank
    omega
  have hsubset : A ⊆ (LinearMap.range F : Set (Fin d → ℝ)) := by
    rintro x ⟨_, c, _, hx⟩
    exact ⟨c, (hF c).trans hx.symm⟩
  have hnull : volume A = 0 :=
    measure_mono_null hsubset (Measure.addHaar_submodule volume _ hproper)
  refine ⟨?_, hnull⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hpos : 0 < volume (interior A) :=
    isOpen_interior.measure_pos volume ⟨x, hx⟩
  exact (ne_of_gt hpos) (measure_mono_null interior_subset hnull)
