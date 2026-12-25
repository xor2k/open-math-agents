import OMAStatements.S_mo_65709

theorem OMA.solution : type_of% @OMA.S_mo_65709.main := by
  intro g s K2 e chi hg
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hnoether
    linarith
  · intro harak hK2
    have hpos : 0 < 2 * g - 2 := by omega
    have hbound : 4 * (2 * g - 2) + 1 ≤ (2 * g - 2) * (s - 2) := by linarith
    have hlt : 4 * (2 * g - 2) < (2 * g - 2) * (s - 2) := by linarith
    have hmul : (2 * g - 2) * 4 < (2 * g - 2) * (s - 2) := by linarith
    have hs : 4 < s - 2 := by nlinarith
    omega
  · intro hg2 hs3 harak
    subst hg2 hs3
    have hK2 : K2 ≤ -6 := by linarith
    refine ⟨hK2, ?_⟩
    intro hslope
    constructor <;> linarith
