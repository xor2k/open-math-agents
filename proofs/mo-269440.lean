import OMAStatements.S_mo_269440

open MeasureTheory Set
open OMA.S_mo_269440

/-- Changing the zero control at one interior time preserves its cost and
almost-everywhere maximality while spoiling maximality at that time. -/
theorem OMA.solution : type_of% @OMA.S_mo_269440.main := by
  let midpoint : ℝ := 1 / 2
  let u : ℝ → ℝ := ({midpoint} : Set ℝ).indicator (fun _ => 1)
  -- adapted from `ae_ne'` in proofs/Erdos510.erdos_510.lean
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ midpoint := by
    rw [ae_iff]
    simp
  have hzero : u =ᵐ[(volume : Measure ℝ)] fun _ => 0 := by
    filter_upwards [hne] with t ht
    simp [u, ht]
  refine ⟨u, ⟨measurable_const.indicator (measurableSet_singleton midpoint), ?_⟩, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = midpoint <;> simp [u, ht]
  · intro v hv
    have hu : (∫ t in (0 : ℝ)..1, u t) = 0 := by
      calc
        _ = ∫ t in (0 : ℝ)..1, (0 : ℝ) :=
          intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hzero)
        _ = 0 := by simp
    rw [hu]
    exact intervalIntegral.integral_nonneg_of_forall (by norm_num) fun t => by
      rcases hv.2 t with ht | ht <;> simp [ht]
  · intro κ hκ
    filter_upwards [ae_restrict_of_ae hzero] with t ht
    intro v hv
    have hv_nonneg : 0 ≤ v := by
      rcases hv with hv | hv <;> simp [hv]
    simpa [ht] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hv_nonneg
  · intro κ hκ
    refine ⟨midpoint, by norm_num [midpoint, mem_Ioo], ?_⟩
    intro hmax
    have h : 0 ≤ -κ := by simpa [u] using hmax 0 (Or.inl rfl)
    exact (neg_lt_zero.mpr hκ).not_ge h
