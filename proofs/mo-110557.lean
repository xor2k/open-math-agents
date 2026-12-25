import OMAStatements.S_mo_110557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_110557.main := by
  refine ⟨fun g ↦ by omega, ?_, ?_, ?_⟩
  · intro k g h1
    constructor
    · intro hlt
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin k, g i ≤ ∑ _i : Fin k, 1 :=
        Finset.sum_le_sum fun i _ ↦ by have := hall i; omega
      simp at hsum; omega
    · rintro ⟨i0, hi0⟩
      have hrest : ∑ i ∈ Finset.univ.erase i0, 1 ≤ ∑ i ∈ Finset.univ.erase i0, g i :=
        Finset.sum_le_sum fun i _ ↦ h1 i
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrest
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i0)]
      have : 1 ≤ k := i0.2 |> Nat.lt_of_le_of_lt (Nat.zero_le _)
      omega
  · intro K _ V W _ _ _ _ _ _ f hlt
    have hr := LinearMap.finrank_range_add_finrank_ker f
    have hle : Module.finrank K (LinearMap.range f) ≤ Module.finrank K W :=
      Submodule.finrank_le _
    have hpos : 0 < Module.finrank K (LinearMap.ker f) := by omega
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨v.1, fun h0 ↦ hv (Subtype.ext h0), LinearMap.mem_ker.mp v.2⟩
  · rintro X C π γ c hconst ⟨x, hx⟩ huniv
    have hx_mem : x ∈ Set.range γ := by rw [huniv]; trivial
    obtain ⟨z, rfl⟩ := hx_mem
    exact hx (hconst z)
