import OMAStatements.S_mo_432845

open CategoryTheory CategoryTheory.Limits OMA.S_mo_432845

universe u

/-- A family of maps of sets covers exactly when their images jointly exhaust the target. -/
private def jointlySurjective : VTopology (Type u) where
  covers U := {𝒰 | ∀ y : U, ∃ (i : 𝒰.I) (x : 𝒰.obj i), 𝒰.hom i x = y}
  iso_mem f hf := by
    let _ : IsIso f := hf
    intro y
    obtain ⟨x, hx⟩ := surjective_of_epi f y
    exact ⟨PUnit.unit, x, hx⟩
  pullback_mem 𝒰 h𝒰 g := by
    refine ⟨fun i => pullback (𝒰.hom i) g, fun i => pullback.fst (𝒰.hom i) g,
      fun i => pullback.snd (𝒰.hom i) g, fun i => IsPullback.of_hasPullback (𝒰.hom i) g, ?_⟩
    intro y
    obtain ⟨i, x, hx⟩ := h𝒰 (g y)
    obtain ⟨z, _, hz⟩ :=
      Types.exists_of_isPullback (IsPullback.of_hasPullback (𝒰.hom i) g) x y hx
    exact ⟨i, z, hz⟩
  comp_mem 𝒰 h𝒰 𝒱 h𝒱 := by
    intro y
    obtain ⟨i, x, hx⟩ := h𝒰 y
    obtain ⟨j, z, hz⟩ := h𝒱 i x
    exact ⟨⟨i, j⟩, z, (congrArg (fun w => 𝒰.hom i w) hz).trans hx⟩

/-- The two singleton inclusions cover a two-point set, but a surjection cannot factor
through either inclusion. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432845.main) := by
  intro h
  let X := ULift Bool
  let 𝒰 : Fam X := ⟨X, fun _ => PUnit, fun i => TypeCat.ofHom (fun _ => i)⟩
  have h𝒰 : 𝒰 ∈ jointlySurjective.covers X := fun y => ⟨y, PUnit.unit, rfl⟩
  obtain ⟨𝒱, h𝒱, href⟩ := (h (Type _) jointlySurjective).1 X 𝒰 h𝒰
  obtain ⟨𝒲, h𝒲, rfl⟩ := h𝒱
  obtain ⟨i, f, hf⟩ := href PUnit.unit
  have hsurj : Function.Surjective (Sigma.desc 𝒲.hom) := by
    intro y
    obtain ⟨j, z, hz⟩ := h𝒲 y
    exact ⟨Sigma.ι 𝒲.obj j z, (types_congr_hom (Sigma.ι_desc 𝒲.hom j) z).trans hz⟩
  have hconstant (y : X) : i = y := by
    obtain ⟨z, hz⟩ := hsurj y
    exact (types_congr_hom hf z).trans hz
  have heq : (ULift.up false : X) = ULift.up true :=
    (hconstant (ULift.up false)).symm.trans (hconstant (ULift.up true))
  exact Bool.noConfusion (congrArg ULift.down heq)
