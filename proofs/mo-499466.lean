import OMAStatements.S_mo_499466

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_499466 WalkingReflexivePair

theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  refine ⟨rfl, rfl, ?_⟩
  intro G
  constructor
  · rintro ⟨F, rfl⟩ v
    let D := opOp WalkingReflexivePair ⋙ F
    exact ⟨types_congr_hom (map_reflexion_comp_map_left D) v,
      types_congr_hom (map_reflexion_comp_map_right D) v⟩
  · intro h
    let s := TypeCat.ofHom G.source
    let t := TypeCat.ofHom G.target
    let l := TypeCat.ofHom G.loop
    have hs : l ≫ s = 𝟙 G.vertices := by
      apply ConcreteCategory.hom_ext
      intro v
      exact (h v).1
    have ht : l ≫ t = 𝟙 G.vertices := by
      apply ConcreteCategory.hom_ext
      intro v
      exact (h v).2
    exact ⟨unopUnop WalkingReflexivePair ⋙ reflexivePair s t l hs ht, rfl⟩
