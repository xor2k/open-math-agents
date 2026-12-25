import OMAStatements.S_mo_200286
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200286.main := by
  intro G F _ _ x P
  constructor
  · rintro ⟨f, hinj, -, hf⟩
    ext g
    rw [MulAction.mem_stabilizer_iff]
    have h1 : f ((1 : G) : G ⧸ P) = x := by rw [hf, one_smul]
    constructor
    · intro hg
      have h2 : ((1 : G) : G ⧸ P) = (g : G ⧸ P) := QuotientGroup.eq.mpr (by simpa using hg)
      rw [← hf g, ← h2, h1]
    · intro hg
      have h2 : ((1 : G) : G ⧸ P) = (g : G ⧸ P) := hinj (by rw [h1, hf, hg])
      simpa using QuotientGroup.eq.mp h2
  · rintro rfl
    refine ⟨MulAction.ofQuotientStabilizer G x, MulAction.injective_ofQuotientStabilizer G x, ?_, fun g => rfl⟩
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      induction q using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(g : G ⧸ MulAction.stabilizer G x), rfl⟩
