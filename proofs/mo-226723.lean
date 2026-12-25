import OMAStatements.S_mo_226723
import Mathlib

open Polynomial in
theorem OMA_Helpers.ne (F : Type) [Field F] :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) F).charpoly ≠
      (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) F).charpoly := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  simp [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two] at h1

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_226723.main := by
  intro F _
  have d1 : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    simp [Matrix.det_fin_two]
  have d2 : (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    simp [Matrix.det_fin_two]
  refine ⟨?_, ⟨_, _, d1, d2, OMA_Helpers.ne F⟩, ?_, ?_⟩
  · intro m n _ _ _ _ A B D
    exact Matrix.charpoly_fromBlocks_zero₂₁ A B D
  · rintro ⟨g, hg⟩
    apply OMA_Helpers.ne F
    rw [hg _ (by rw [d1]; exact isUnit_one), hg _ (by rw [d2]; exact isUnit_one), d1, d2]
  · intro s t h
    have key : ∀ u : Multiset Fˣ,
        (u.map fun a : Fˣ => X - C (a : F)).prod.roots = u.map (fun a : Fˣ => (a : F)) := by
      intro u
      have := Polynomial.roots_multiset_prod_X_sub_C (u.map (fun a : Fˣ => (a : F)))
      rwa [Multiset.map_map] at this
    have h2 := congrArg Polynomial.roots h
    rw [key, key] at h2
    exact Multiset.map_injective Units.val_injective h2
