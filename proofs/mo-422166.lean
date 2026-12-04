import OMAStatements.S_mo_422166
open OMA.S_mo_422166
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_422166.main := by
  constructor
  · intro C instC D instD obj map hinj hid hcomp
    refine ⟨{ toCategoryStruct := instD, id_comp := ?_, comp_id := ?_, assoc := ?_ }⟩
    · intro X Y f
      apply hinj X Y
      rw [hcomp, hid, Category.id_comp]
    · intro X Y f
      apply hinj X Y
      rw [hcomp, hid, Category.comp_id]
    · intro W X Y Z f g h
      apply hinj W Z
      simp only [hcomp, Category.assoc]
  · intro C instC monC D instD monD F faithful data
    apply Nonempty.intro
    first
    | exact Monoidal.induced F data
    | exact Monoidal.induced data
    | exact Monoidal.inducedCategory F data
    | exact Monoidal.inducedCategory data
    | exact?
