import OMAStatements.S_mo_477361

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_477361.main := by
  intro C _ F a X β hβ
  refine ⟨fun y => β a (𝟙 a, y), ?_, ?_⟩
  · intro h v x
    simpa only [Category.comp_id] using hβ h a v (𝟙 a) x
  · intro u hu
    funext y
    simpa only [F.map_id, types_id_apply] using hu a (𝟙 a) y
