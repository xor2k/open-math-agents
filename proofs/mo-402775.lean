import OMAStatements.S_mo_402775

open OMA.S_mo_402775

theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ S
    have hpres : preserves S (setStabilizer S : Subgroup G) := by
      intro g hg x hx
      exact (hg x).2 hx
    have hle (H : Subgroup G) (hH : preserves S H) : H ≤ setStabilizer S := by
      intro g hg
      change ∀ x : M, g • x ∈ S ↔ x ∈ S
      intro x
      constructor
      · intro hx
        simpa [smul_smul] using hH g⁻¹ (H.inv_mem hg) (g • x) hx
      · exact hH g hg x
    refine ⟨hpres, hle, ?_⟩
    constructor
    · rintro ⟨H, hH, hcovers⟩ x hx y hy
      obtain ⟨g, hg, hxy⟩ := hcovers x hx y hy
      exact ⟨g, hle H hH hg, hxy⟩
    · intro hcovers
      exact ⟨setStabilizer S, hpres, hcovers⟩
  · intro G M N _ _ _ h f hf b
    refine ⟨MulAction.stabilizer G b, ?_, ?_⟩
    · intro g hg x hx
      change f x = b at hx
      change f (g • x) = b
      rw [hf, hx, MulAction.mem_stabilizer_iff.mp hg]
    · intro x hx y hy
      change f x = b at hx
      change f y = b at hy
      obtain ⟨g, hg⟩ := h x y
      refine ⟨g, MulAction.mem_stabilizer_iff.mpr ?_, hg⟩
      calc
        g • b = f (g • x) := by rw [hf, hx]
        _ = b := by rw [hg, hy]
  · rintro ⟨H, hpres, hcovers⟩
    have hx : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
    have hy : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
    obtain ⟨g, hg, hxy⟩ := hcovers _ hx _ hy
    have hupper := (hpres g hg _ hy).2
    linarith
