import OMAStatements.S_mo_479589
import Mathlib.Algebra.Group.Basic

theorem OMA.solution : type_of% @OMA.S_mo_479589.main := by
  constructor
  · intro G X _ _
    constructor
    · intro hinj g x hx
      have h : (g, x) = (1, x) := hinj (by
        change (g • x, x) = ((1 : G) • x, x)
        rw [hx, one_smul])
      exact congrArg Prod.fst h
    · rintro h ⟨g, x⟩ ⟨k, y⟩ heq
      change (g • x, x) = (k • y, y) at heq
      obtain ⟨hs, rfl⟩ := Prod.mk.inj heq
      have hg := h (k⁻¹ * g) x (by rw [mul_smul, hs, inv_smul_smul])
      exact Prod.ext (inv_mul_eq_one.mp hg).symm rfl
  · intro G _
    constructor
    · intro hinj
      constructor
      intro g k
      have h : (g, PUnit.unit) = (k, PUnit.unit) := hinj rfl
      exact congrArg Prod.fst h
    · intro h a b _
      exact Prod.ext (h.elim _ _) (Subsingleton.elim _ _)
