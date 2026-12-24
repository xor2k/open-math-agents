import OMAStatements.S_mo_372284
import Mathlib

open OMA.S_mo_372284

theorem OMA.solution : type_of% @OMA.S_mo_372284.main := by
  intro F G V _ _ _ _ ρ K D v hv hfix hline hcomm
  have hD : Fixed ρ K (D v) := by
    intro k hk
    rw [← hcomm, hfix k hk]
  obtain ⟨c, hc⟩ := hline _ hD
  have eigen : ∀ x ∈ cyclic ρ v, D x = c • x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      rw [hcomm, hc, map_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul a x _ hx => rw [map_smul, hx, smul_comm]
  have self_mem (x : V) : x ∈ cyclic ρ x := by
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  have scale (x : V) (a : F) : cyclic ρ (a • x) ≤ cyclic ρ x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change ρ g (a • x) ∈ cyclic ρ x
    rw [map_smul]
    exact (cyclic ρ x).smul_mem a (Submodule.subset_span ⟨g, rfl⟩)
  refine ⟨c, eigen, ?_, ?_⟩
  · intro w hw hfw
    obtain ⟨a, ha⟩ := hline w hfw
    have ha0 : a ≠ 0 := by
      intro h
      exact hw (by rw [ha, h, zero_smul])
    have heq : cyclic ρ w = cyclic ρ v := by
      rw [ha]
      refine le_antisymm (scale v a) ?_
      simpa only [inv_smul_smul₀ ha0] using scale (a • v) a⁻¹
    refine ⟨heq, fun b => ?_⟩
    rw [eigen w (heq ▸ self_mem w)]
    exact ⟨fun h => smul_left_injective F hw h.symm, fun h => by rw [h]⟩
  · intro hs
    apply hs
    · intro g x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        exact Submodule.subset_span ⟨g * k, by simp⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
    · intro h
      have hm := self_mem v
      rw [h] at hm
      exact hv (by simpa using hm)
