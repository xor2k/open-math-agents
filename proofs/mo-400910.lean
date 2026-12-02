import OMAStatements.S_mo_400910

open CategoryTheory Opposite Simplicial

private abbrev integers : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private abbrev constantIntegers : SimplicialObject (ModuleCat.{0} ℤ) :=
  (Functor.const SimplexCategoryᵒᵖ).obj integers

-- Evaluation in degree zero determines maps out of a constant simplicial object.
private theorem constantIntegers_projective : Projective constantIntegers := by
  exact (constantPresheafAdj (ModuleCat.{0} ℤ) SimplexCategory.isTerminalZero).map_projective
    integers (by infer_instance)

-- In degree zero the two endpoint identities use the same homotopy map and identity faces.
private theorem constantIntegers_endpoints {f g : constantIntegers ⟶ constantIntegers}
    (H : SimplicialObject.Homotopy f g) : f.app (op ⦋0⦌) = g.app (op ⦋0⦌) := by
  have h₀ := H.h_zero_comp_δ_zero 0
  have h₁ := H.h_last_comp_δ_last 0
  have hi : Fin.last 0 = (0 : Fin 1) := by decide
  rw [hi] at h₁
  simp only [SimplicialObject.δ, Functor.const_obj_map] at h₀ h₁
  exact h₁.symm.trans h₀

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400910.main) := by
  intro h
  have hnull := ((h (ModuleCat.{0} ℤ) constantIntegers).mp constantIntegers_projective).2
  have hne : 𝟙 integers ≠ 0 := by
    intro he
    exact one_ne_zero (congrArg (fun f : integers ⟶ integers => f (1 : ℤ)) he)
  apply hne
  unfold OMA.S_mo_400910.IsNullHomotopic at hnull
  rcases hnull with hH | hH
  · obtain ⟨H⟩ := hH
    exact constantIntegers_endpoints H
  · obtain ⟨H⟩ := hH
    exact (constantIntegers_endpoints H).symm
