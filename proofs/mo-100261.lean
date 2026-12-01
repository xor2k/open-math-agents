import OMAStatements.S_mo_100261

open Set MeasureTheory
open scoped Pointwise

namespace OMA

open S_mo_100261 (sample)

private theorem mem_sample {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} {t : ℝ} {c p : E} :
    p ∈ sample B t c ↔ ∃ x ∈ B, (1 - t) • c + t • x = p := by
  simp only [sample, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hp⟩
    exact ⟨x, hx, hp⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨t • x, ⟨x, hx, rfl⟩, hp⟩

end OMA

/-- A homothety scales volume by the dimension-dependent power of its ratio.
Solving its membership equation for the center gives the event whose volume is sought. -/
theorem OMA.solution : type_of% @OMA.S_mo_100261.main := by
  intro E _ _ _ _ _ _ μ _ B v hcompact hconvex hvolume hv0 hv1 t
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have ht1 : t < 1 := Real.rpow_lt_one hv0.le hv1 (one_div_pos.mpr hn)
  have hscale : 0 < 1 - t := sub_pos.mpr ht1
  have hpow : t ^ Module.finrank ℝ E = v := by
    dsimp only [t]
    rw [← Real.rpow_mul_natCast hv0.le, div_mul_cancel₀ _ hn.ne', Real.rpow_one]
  refine ⟨?_, ?_, ?_⟩
  · -- adapted from `isProbabilityMeasure_unitSquare` in mo-71945.lean
    exact ⟨by rw [Measure.restrict_apply_univ, hvolume]⟩
  · intro c hc
    refine ⟨(hcompact.smul t).vadd _, (hconvex.smul t).vadd _, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_sample.mp hp
      exact hconvex hc hx hscale.le ht0.le (sub_add_cancel 1 t)
    · -- adapted from `halfBody_volume_transfer` in mo-29000.lean
      rw [S_mo_100261.sample, measure_vadd, Measure.addHaar_smul_of_nonneg μ ht0.le,
        hpow, hvolume, mul_one]
  · intro p _
    have hcenters : {c | p ∈ S_mo_100261.sample B t c} =
        (fun x ↦ (1 - t)⁻¹ • (p - t • x)) '' B := by
      ext c
      change p ∈ S_mo_100261.sample B t c ↔ _
      rw [mem_sample, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hp⟩
        exact ⟨x, hx, by rw [← hp, add_sub_cancel_right, inv_smul_smul₀ hscale.ne']⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by rw [smul_inv_smul₀ hscale.ne', sub_add_cancel]⟩
    rw [Measure.restrict_apply' hcompact.measurableSet, hcenters, inter_comm]
