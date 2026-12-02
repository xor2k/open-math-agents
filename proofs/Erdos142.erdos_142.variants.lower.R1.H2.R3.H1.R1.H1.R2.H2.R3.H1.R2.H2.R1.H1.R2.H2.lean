import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2
import Mathlib

/-! Division by three indexes the elements below the largest multiple of three at most `N`.
The remaining interval has length `N % 3`. -/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2.H2 := by
  intro N A hN hA
  refine ⟨fun r hr => by omega, ?_⟩
  let covered := Finset.range ((N / 3) * 3)
  let fiber (r : ℕ) := (Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)
  have hcovered : (A ∩ covered).card ≤ ((Finset.range 3).sigma fiber).card := by
    refine Finset.card_le_card_of_injOn
      (fun x : ℕ => (⟨x % 3, x / 3⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
    · intro x hx
      have ⟨hxA, hxCovered⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hx)
      have hxlt : x < (N / 3) * 3 := Finset.mem_range.mp hxCovered
      have hrem : x % 3 < 3 := by omega
      have hquot : x / 3 < N / 3 := by omega
      have hxEq : x % 3 + x / 3 * 3 = x := by omega
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr hrem,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hquot, hxEq.symm ▸ hxA⟩⟩
    · intro x _ y _ hxy
      have h := congrArg (fun p : Σ _ : ℕ, ℕ => p.1 + p.2 * 3) hxy
      change x % 3 + x / 3 * 3 = y % 3 + y / 3 * 3 at h
      omega
  have htail : (A \ covered).card ≤ 2 := by
    have hsub : covered ⊆ Finset.range N := by
      intro x hx
      have hxlt : x < (N / 3) * 3 := Finset.mem_range.mp hx
      exact Finset.mem_range.mpr (by omega)
    have hle : (A \ covered).card ≤ (Finset.range N \ covered).card :=
      Finset.card_le_card fun _ hx =>
        Finset.mem_sdiff.mpr ⟨hA (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, show covered.card = N / 3 * 3
      from Finset.card_range _] at hle
    omega
  rw [← Finset.card_inter_add_card_sdiff A covered, ← Finset.card_sigma (Finset.range 3) fiber]
  exact Nat.add_le_add hcovered htail
