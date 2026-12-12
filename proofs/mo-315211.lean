import OMAStatements.S_mo_315211

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_315211.main := by
  intro C inst a c X β h
  refine ⟨fun k => β a (𝟙 a, k), ?_, ?_⟩
  · intro b f g
    simpa only [Category.id_comp] using (h a b (𝟙 a) f g).symm
  · intro u hu
    funext k
    simpa only [Category.id_comp] using hu a (𝟙 a) k
