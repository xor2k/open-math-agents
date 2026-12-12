import OMAStatements.S_mo_212081

namespace OMA.Helper

open TrivSqZeroExt

def addHom (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    OMA.S_mo_212081.fiberProd R M →+* TrivSqZeroExt R M where
  toFun p := inl (fst p.1.1) + inr (snd p.1.1 + snd p.1.2)
  map_one' := by
    ext <;> simp
  map_mul' p q := by
    have hp : fst p.1.1 = fst p.1.2 := p.2
    have hq : fst q.1.1 = fst q.1.2 := q.2
    ext <;> simp [hp, hq, smul_add] <;> abel
  map_zero' := by
    ext <;> simp
  map_add' p q := by
    ext <;> simp <;> abel

def negHom (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    TrivSqZeroExt R M →+* TrivSqZeroExt R M where
  toFun x := inl (fst x) + inr (-snd x)
  map_one' := by
    ext <;> simp
  map_mul' x y := by
    ext <;> simp [smul_neg] <;> abel
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp <;> abel

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_212081.main := by
  intro R M _ _ _ _ _
  refine ⟨OMA.Helper.addHom R M, OMA.Helper.negHom R M, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    simp [OMA.Helper.addHom]
  · intro x
    simp [OMA.Helper.negHom]
  · intro x
    ext <;> simp [OMA.Helper.addHom]
  · intro x h
    ext <;> simp [OMA.Helper.addHom, OMA.Helper.negHom]
  · intro x y h
    ext <;> simp [OMA.Helper.addHom, h, add_comm]
