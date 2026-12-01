import OMAStatements.S_mo_409077

open OMA.S_mo_409077

theorem OMA.solution : type_of% @OMA.S_mo_409077.main := by
  constructor
  · refine ⟨fun _ _ => True, fun _ _ => False, ?_⟩
    intro inclusion
    exact inclusion PUnit.unit PUnit.unit True.intro
  · intro X Y r
    have copyInclusion (x : X) (pair : Y × Y) :
        copyAfter r x pair → afterCopy r x pair := by
      rintro ⟨hy, diagonal⟩
      exact ⟨hy, diagonal ▸ hy⟩
    refine ⟨copyInclusion, ?_, ?_⟩
    · constructor
      · intro discardEquality x
        exact (congrFun (congrFun discardEquality x) PUnit.unit).mpr True.intro
      · intro total
        funext x discardTarget
        exact propext ⟨fun _ => True.intro, fun _ => total x⟩
    · constructor
      · intro copyEquality x y z hy hz
        have related : afterCopy r x (y, z) := ⟨hy, hz⟩
        rw [← copyEquality] at related
        exact related.2
      · intro singleValued
        funext x pair
        apply propext
        exact ⟨copyInclusion x pair, fun h => ⟨h.1, singleValued x pair.1 pair.2 h.1 h.2⟩⟩
