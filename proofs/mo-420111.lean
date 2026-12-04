import OMAStatements.S_mo_420111

open OMA.S_mo_420111

theorem OMA.solution : type_of% @OMA.S_mo_420111.main := by
  intro 𝕜 V _ _ _ d δ hd hδ μ hμ
  let L : Module.End 𝕜 V := d * δ + δ * d
  let E := Module.End.eigenspace L μ
  have hmem (x : V) : x ∈ E ↔ L x = μ • x :=
    Module.End.mem_eigenspace_iff
  have hL (x : V) : L x = d (δ x) + δ (d x) := rfl
  have hcomm_d (x : V) : L (d x) = d (L x) := by
    simp [hL, hd]
  have hcomm_δ (x : V) : L (δ x) = δ (L x) := by
    simp [hL, hδ]
  have hd_mem (x : V) (hx : x ∈ E) : d x ∈ E := by
    rw [hmem, hcomm_d, (hmem x).mp hx, map_smul]
  have hδ_mem (x : V) (hx : x ∈ E) : μ⁻¹ • δ x ∈ E := by
    apply E.smul_mem
    rw [hmem, hcomm_δ, (hmem x).mp hx, map_smul]
  have hhom (x : V) (hx : x ∈ E) : d (μ⁻¹ • δ x) + μ⁻¹ • δ (d x) = x := by
    rw [map_smul, ← smul_add, ← hL, (hmem x).mp hx, smul_smul,
      inv_mul_cancel₀ hμ, one_smul]
  refine ⟨hd_mem, hδ_mem, hhom, ?_⟩
  intro x hx
  constructor
  · intro hx0
    exact ⟨μ⁻¹ • δ x, hδ_mem x hx, by simpa [hx0] using hhom x hx⟩
  · rintro ⟨y, _, rfl⟩
    exact hd y
