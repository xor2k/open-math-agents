import OMAStatements.S_mo_289246

open OMA.S_mo_289246

private theorem mem_flagGroup_iff {X : Type*} {k : ℕ} (label : X → Fin k)
    (w : Equiv.Perm X) : w ∈ flagGroup label ↔ ∀ x, label (w x) = label x := by
  change (∀ j x, label (w x) ≤ j ↔ label x ≤ j) ↔ _
  constructor
  · intro h x
    exact le_antisymm ((h (label x) x).2 le_rfl) ((h (label (w x)) x).1 le_rfl)
  · intro h j x
    rw [h x]

theorem OMA.solution : type_of% @OMA.S_mo_289246.main := by
  constructor
  · intro k _ d _
    dsimp only
    refine ⟨Equiv.Perm.sigmaCongrRightHom_injective, ?_⟩
    ext w
    rw [MonoidHom.mem_range, mem_flagGroup_iff]
    constructor
    · rintro ⟨f, rfl⟩ x
      rfl
    · intro hw
      let fiber (i : Fin k) := Equiv.sigmaSubtype (β := fun j => Fin (d j)) i
      let restrict (i : Fin k) := w.subtypePerm (p := fun x => x.1 = i) (fun x => by rw [hw x])
      refine ⟨fun i => (fiber i).permCongr (restrict i), ?_⟩
      apply Equiv.ext
      rintro ⟨i, x⟩
      change ((fiber i).symm (fiber i (restrict i ((fiber i).symm x)))).val = w ⟨i, x⟩
      rw [Equiv.symm_apply_apply]
      rfl
  · intro n _
    have hb : borel n = ⊥ := by
      apply le_antisymm _ bot_le
      intro w hw
      exact Subgroup.mem_bot.mpr (Equiv.ext ((mem_flagGroup_iff id w).1 hw))
    have hcell (w : Equiv.Perm (Fin n)) : cell n w = {w} := by
      ext g
      simp [cell, hb]
    refine ⟨hb, hcell, Set.eq_univ_of_forall ?_⟩
    intro w
    exact Set.mem_iUnion.mpr ⟨w, by simp [hcell]⟩
