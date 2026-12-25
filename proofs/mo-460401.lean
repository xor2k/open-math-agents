import OMAStatements.S_mo_460401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460401.main := by
  refine ⟨fun i j hj ↦ ⟨by omega, fun h0 ↦ by omega, fun hi ↦ by omega⟩, ?_⟩
  intro K G _ _ χ m W _ _ hnt
  dsimp only
  let invSub : Submodule K (∀ j : Fin (m + 1), W j) :=
    { carrier := {v | ∀ (g : G) (j : Fin (m + 1)), (((χ g) ^ (-(j.val : ℤ)) : Kˣ) : K) • v j = v j}
      add_mem' := fun hx hy g j ↦ by simp only [Pi.add_apply, smul_add, hx g j, hy g j]
      zero_mem' := fun g j ↦ by simp
      smul_mem' := fun r _ hx g j ↦ by simp only [Pi.smul_apply, smul_comm _ r, hx g j] }
  have hvan : ∀ (v : ∀ j : Fin (m + 1), W j), v ∈ invSub → ∀ j : Fin (m + 1), j ≠ 0 → v j = 0 := by
    intro v hv j hj
    have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    obtain ⟨g, hg⟩ := hnt j hjv
    have hfix := hv g j
    have hsub : ((((χ g) ^ (-(j.val : ℤ)) : Kˣ) : K) - 1) • v j = 0 := by
      rw [sub_smul, one_smul, hfix, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg)
  let e : invSub ≃ₗ[K] W 0 :=
    { toFun := fun v ↦ v.1 0
      invFun := fun w ↦ ⟨fun j ↦ if hj : j = 0 then hj ▸ w else 0, fun g j ↦ by
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hj]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext; ext j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hj, hvan v hv j hj]
      right_inv := fun w ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨e⟩
