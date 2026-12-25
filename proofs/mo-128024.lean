import OMAStatements.S_mo_128024
import Mathlib

open OMA.S_mo_128024

theorem OMA.solution : type_of% @OMA.S_mo_128024.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Euler characteristic of 3-term cochain complex
    intro V0 V1 V2 _ _ _ _ _ _ _ _ _ d0 d1 hd
    have h0 := LinearMap.finrank_range_add_finrank_ker d0
    have h1 := LinearMap.finrank_range_add_finrank_ker d1
    let d0' : V0 →ₗ[ℝ] LinearMap.ker d1 := d0.codRestrict (LinearMap.ker d1) fun x =>
      LinearMap.mem_ker.mpr (congr_arg (fun f : V0 →ₗ[ℝ] V2 => f x) hd)
    have hr0 : Module.finrank ℝ (LinearMap.range d0') = Module.finrank ℝ (LinearMap.range d0) := by
      have hmap : Submodule.map (LinearMap.ker d1).subtype (LinearMap.range d0') = LinearMap.range d0 := by
        ext y; constructor
        · rintro ⟨⟨_, _⟩, ⟨x, hx⟩, rfl⟩; exact ⟨x, congr_arg Subtype.val hx⟩
        · rintro ⟨x, rfl⟩
          exact ⟨d0' x, ⟨x, rfl⟩, rfl⟩
      rw [← hmap]
      exact (Submodule.finrank_map_subtype_eq (LinearMap.ker d1) (LinearMap.range d0')).symm
    have hq1 := Submodule.finrank_quotient_add_finrank (LinearMap.range d0')
    have hq2 := Submodule.finrank_quotient_add_finrank (LinearMap.range d1)
    change (Module.finrank ℝ (LinearMap.ker d0) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker d1 ⧸ LinearMap.range d0') : ℤ) +
        (Module.finrank ℝ (V2 ⧸ LinearMap.range d1) : ℤ) =
        (Module.finrank ℝ V0 : ℤ) - (Module.finrank ℝ V1 : ℤ) + (Module.finrank ℝ V2 : ℤ)
    omega
  · -- (2) Hodge star splitting on R^3 x R^3
    intro a b
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · apply Prod.ext <;> (funext i; simp; ring)
    · apply Prod.ext <;> (funext i; simp; ring)
    · simp only [Fin.sum_univ_three]; ring
  · -- (3) Bochner vanishing criterion
    intro V _ _ inner Δ c R v hpos hΔ hc hR hlin h0 hv
    have hzero : inner (Δ v) v + c * R * inner v v = 0 := by rw [← hlin, hv]; exact h0 hv
    have hcR : 0 < c * R := mul_pos hc hR
    have hv_nn : 0 ≤ inner v v := (hpos v).1
    have hv0 : inner v v = 0 := by
      by_contra hne
      have hgt : 0 < inner v v := lt_of_le_of_ne hv_nn (Ne.symm hne)
      linarith [mul_pos hcR hgt]
    exact (hpos v).2 hv0
  · -- (4) SU(2) instanton dimension arithmetic
    intro k _; constructor <;> omega
