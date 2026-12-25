import OMAStatements.S_mo_280418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280418.main := by
  intro G Γ ι _ _ _ N _ hN ρ hcompat
  dsimp only
  let L : Subgroup (∀ i : ι, Γ ⧸ N i) :=
    { carrier := {x | ∀ i j (h : i ≤ j),
        QuotientGroup.map (N j) (N i) (MonoidHom.id Γ) (fun y hy ↦ hN i j h hy) (x j) = x i}
      one_mem' := fun _ _ _ ↦ map_one _
      mul_mem' := fun ha hb i j h ↦ by simp only [Pi.mul_apply, map_mul, ha i j h, hb i j h]
      inv_mem' := fun ha i j h ↦ by simp only [Pi.inv_apply, map_inv, ha i j h] }
  let ρlim : G →* L :=
    { toFun := fun g ↦ ⟨fun i ↦ ρ i g, fun i j h ↦ hcompat i j h g⟩
      map_one' := by apply Subtype.ext; funext i; exact map_one _
      map_mul' := fun g₁ g₂ ↦ by apply Subtype.ext; funext i; exact map_mul _ _ _ }
  refine ⟨ρlim, fun _ _ ↦ rfl, fun g ↦ ?_, fun hsurj i q ↦ ?_⟩
  · constructor
    · intro h i
      exact congrFun (congrArg Subtype.val h) i
    · intro h
      apply Subtype.ext; funext i; exact h i
  · obtain ⟨g, hg⟩ := hsurj i q
    exact ⟨ρlim g, ⟨g, rfl⟩, hg⟩
