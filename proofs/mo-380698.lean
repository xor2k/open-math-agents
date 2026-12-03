import OMAStatements.S_mo_380698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun ⟨_, _⟩ => rfl, fun ⟨a, b⟩ => ?_, ⟨?_⟩⟩
  · simp [Prod.swap, eq_comm]
  · exact
      { toFun := fun x => ⟨(x, x), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_, _⟩, h⟩ => by
          dsimp at h
          subst h
          rfl
        continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
