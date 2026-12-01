import OMAStatements.S_mo_467445

open OMA.S_mo_467445

theorem OMA.solution : type_of% @OMA.S_mo_467445.main := by
  intro X Γ
  refine ⟨?_, ?_, ?_⟩
  · -- Meeting the singleton points is the basis condition described by Gro-Tsen.
    constructor
    · intro h A hA hne
      obtain ⟨x, hx⟩ := h A hA hne
      exact ⟨x, hx.1, hx.2⟩
    · intro h A hA hne
      obtain ⟨x, hx, hsingleton⟩ := h A hA hne
      exact ⟨x, hx, hsingleton⟩
  · intro D hD x hx
    obtain ⟨y, hy⟩ := hD {x} hx ⟨x, Set.mem_singleton x⟩
    have hyx : y = x := Set.mem_singleton_iff.mp hy.1
    exact hyx ▸ hy.2
  · intro Δ hCylinder hSection hUniform A hA hne
    obtain ⟨a, ha⟩ := hne
    obtain ⟨S, hS, hSub, hUnique⟩ := hUniform _ (hCylinder A hA)
    obtain ⟨b, hb, hOnly⟩ := hUnique a ⟨a, ha⟩
    have hSingleton : (fun y : X => (a, y)) ⁻¹' S = {b} := by
      apply Set.ext
      intro y
      rw [Set.mem_singleton_iff]
      change (a, y) ∈ S ↔ y = b
      exact ⟨hOnly y, fun h => h.symm ▸ hb⟩
    have hbΓ : ({b} : Set X) ∈ Γ := hSingleton ▸ hSection S hS a
    exact ⟨b, hSub hb, hbΓ⟩
