import OMAStatements.S_mo_262524

open OMA.S_mo_262524

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ h_extend h_range z hz
  rw [spectrum.mem_iff, spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective]
  apply not_congr
  let R₁ := algebraMap ℂ (Seq 1 →L[ℂ] Seq 1) z - T₁
  let R₂ := algebraMap ℂ (Seq 2 →L[ℂ] Seq 2) z - T₂
  change Function.Bijective R₂ ↔ Function.Bijective R₁
  have inclusion_injective : Function.Injective inclusion := by
    intro x y h
    exact lp.ext (congrArg (fun w : Seq 2 => (w : ℕ → ℂ)) h)
  have hR (x : Seq 1) : R₂ (inclusion x) = inclusion (R₁ x) := by
    simp only [R₁, R₂, sub_apply, ContinuousLinearMap.algebraMap_apply,
      map_sub, map_smul, h_extend]
  -- A preimage of a vector from ℓ¹ under the shifted operator is again in ℓ¹.
  have lift (y : Seq 2) (x : Seq 1) (hy : R₂ y = inclusion x) :
      ∃ w, inclusion w = y := by
    obtain ⟨t, ht⟩ := h_range y
    refine ⟨z⁻¹ • (x + t), ?_⟩
    rw [map_smul, map_add, ← hy, ht]
    simp only [R₂, sub_apply, ContinuousLinearMap.algebraMap_apply,
      sub_add_cancel, inv_smul_smul₀ hz]
  constructor
  · intro h₂
    constructor
    · intro x x' h
      apply inclusion_injective
      apply h₂.1
      rw [hR, hR, h]
    · intro x
      obtain ⟨y, hy⟩ := h₂.2 (inclusion x)
      obtain ⟨w, rfl⟩ := lift y x hy
      exact ⟨w, inclusion_injective (by rw [← hR, hy])⟩
  · intro h₁
    constructor
    · refine (injective_iff_map_eq_zero R₂).2 fun y hy => ?_
      obtain ⟨x, rfl⟩ := lift y 0 (by simpa only [map_zero] using hy)
      have hx : R₁ x = 0 := inclusion_injective (by rw [← hR, hy, map_zero])
      rw [(injective_iff_map_eq_zero R₁).1 h₁.1 x hx, map_zero]
    · intro y
      obtain ⟨t, ht⟩ := h_range (z⁻¹ • y)
      obtain ⟨x, hx⟩ := h₁.2 t
      refine ⟨z⁻¹ • y + inclusion x, ?_⟩
      rw [map_add, hR, hx, ht]
      simp only [R₂, sub_apply, ContinuousLinearMap.algebraMap_apply,
        smul_inv_smul₀ hz, sub_add_cancel]
