import OMAStatements.S_mo_466573

namespace OMA

open S_mo_466573

end OMA

open OMA

open S_mo_466573

theorem OMA.solution : type_of% @OMA.S_mo_466573.main := by
  intro N M _ _ _ _ _ _ _ _ φ ω hω
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    exact hω.1.1 (φ x) (map_nonneg φ hx)
  · simp [hω.1.2]
  · intro ι _ _ _ x a hx_sa hx_mono hx_lub
    have hφ_mono : Monotone φ := fun u v huv => by
      have h1 : 0 ≤ v - u := sub_nonneg.mpr huv
      have h2 : 0 ≤ φ (v - u) := map_nonneg φ h1
      rw [map_sub, sub_nonneg] at h2
      exact h2
    have hφ_symm_mono : Monotone φ.symm := fun u v huv => by
      have h1 : 0 ≤ v - u := sub_nonneg.mpr huv
      have h2 : 0 ≤ φ.symm (v - u) := map_nonneg φ.symm h1
      rw [map_sub, sub_nonneg] at h2
      exact h2
    have hy_sa : ∀ i, IsSelfAdjoint (φ (x i)) := fun i => (hx_sa i).map φ
    have hy_mono : Monotone (fun i => φ (x i)) := fun i j hij => hφ_mono (hx_mono hij)
    have hy_lub : IsLUB (Set.range fun i => φ (x i)) (φ a) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hφ_mono (hx_lub.1 ⟨i, rfl⟩)
      · intro b hb
        have h_ub : φ.symm b ∈ upperBounds (Set.range x) := by
          rintro _ ⟨i, rfl⟩
          simpa using hφ_symm_mono (hb ⟨i, rfl⟩)
        simpa using hφ_mono (hx_lub.2 h_ub)
    exact hω.2 ι (fun i => φ (x i)) (φ a) hy_sa hy_mono hy_lub
