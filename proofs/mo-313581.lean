import OMAStatements.S_mo_313581

open CategoryTheory Opposite TopCat
open scoped nonZeroDivisors

open OMA.S_mo_313581 in
theorem OMA.solution : type_of% @OMA.S_mo_313581.main := by
  constructor
  · intro x a ha
    have hS : S x ≤ ℤ⁰ := by
      by_cases hx : x = 0 <;> simp [S, hx]
    have hinj := IsLocalization.injective (Localization (S x)) hS
    have hzero : a = 0 := hinj (by simpa only [map_zero] using ha)
    subst a
    exact ⟨Set.univ, isClopen_univ, Set.mem_univ _, fun _ _ => map_zero _⟩
  · rintro ⟨F, r, e, he⟩
    have hunit (x : ℝ) : IsUnit (algebraMap ℤ (Localization (S x)) 2) ↔ x = 0 := by
      rw [IsLocalization.algebraMap_isUnit_iff (S x)]
      by_cases hx : x = 0
      · exact ⟨fun _ => hx, fun _ => ⟨2, by simp [S, hx], dvd_rfl⟩⟩
      · norm_num [S, hx]
    let X : AlgebraicGeometry.RingedSpace :=
      { carrier := TopCat.of ℝ, presheaf := F.presheaf, IsSheaf := F.2 }
    let U := X.basicOpen (U := ⊤) (r 2)
    have hU : (U : Set ℝ) = {0} := by
      ext x
      change x ∈ X.basicOpen (U := ⊤) (r 2) ↔ x = 0
      rw [X.mem_top_basicOpen]
      change IsUnit (F.presheaf.Γgerm x (r 2)) ↔ x = 0
      rw [← MulEquiv.isUnit_map (e x), he x 2, hunit x]
    exact not_isOpen_singleton (0 : ℝ) (hU ▸ U.isOpen)
