import OMAStatements.S_mo_320543

open CategoryTheory Limits Algebra.TensorProduct OMA.S_mo_320543

universe u

private theorem zeroAlgebraConnected : IsConnectedRing (PUnit.{u + 1}) := by
  intro B C _ _ hprod
  obtain ⟨e⟩ := hprod
  have : Subsingleton (B × C) := e.surjective.subsingleton
  exact Or.inl ⟨fun x y =>
    congrArg Prod.fst (Subsingleton.elim (x, (0 : C)) (y, 0))⟩

private theorem zeroAlgebraBasic : IsBasicModule (ModuleCat.of PUnit.{u + 1} PUnit.{u + 1}) := by
  let S : Fin 0 → ModuleCat.{u} PUnit.{u + 1} := Fin.elim0
  refine ⟨0, S, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ⟨?_⟩⟩
  have : Subsingleton (↑(∐ S)) := Module.subsingleton PUnit.{u + 1} _
  exact (ModuleCat.isZero_of_subsingleton _).iso (ModuleCat.isZero_of_subsingleton _)

private theorem zeroAlgebraBimoduleIsZero (k : Type u) [Field k]
    (W : ModuleCat.{u} (TensorProduct k PUnit.{u + 1} (MulOpposite PUnit.{u + 1}))) :
    IsZero W := by
  let T := TensorProduct k PUnit.{u + 1} (MulOpposite PUnit.{u + 1})
  let f : PUnit.{u + 1} →+* T := includeLeftRingHom
  have : Subsingleton T := subsingleton_of_zero_eq_one (by
    simpa only [map_zero, map_one] using congrArg f (Subsingleton.elim (0 : PUnit.{u + 1}) 1))
  have : Subsingleton W := Module.subsingleton T W
  exact ModuleCat.isZero_of_subsingleton W

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320543.main) := by
  intro h
  obtain ⟨W, hW, _⟩ := h (ULift ℚ) PUnit zeroAlgebraConnected zeroAlgebraBasic
  exact hW.1 (zeroAlgebraBimoduleIsZero _ W)
