import OMAStatements.S_mo_470464

open OMA.S_mo_470464

theorem OMA.solution : type_of% @OMA.S_mo_470464.main := by
  let B := Multiplicative (ZMod 2)
  let C := Multiplicative (ZMod 3)
  let x : B := Multiplicative.ofAdd (1 : ZMod 2)
  have hx : x ≠ 1 := by
    change (1 : ZMod 2) ≠ 0
    decide
  let φ (b : B) : C :=
    if b = 1 then Multiplicative.ofAdd (2 : ZMod 3) else Multiplicative.ofAdd (1 : ZMod 3)
  let f (b : B) := φ (x * b)
  let g (b : B) := φ x * φ b
  refine ⟨PUnit, B, C, inferInstance, inferInstance, inferInstance, f, g, fun _ => 1, ?_, ?_⟩
  · exact Relation.EqvGen.rel _ _ ⟨x, φ, fun _ => rfl, fun _ => rfl⟩
  · have square_eq_one : ∀ c : C, c * c = 1 ↔ c = 1 := by
      change ∀ c : ZMod 3, c + c = 0 ↔ c = 0
      decide
    have invariant {p q : PUnit → C} (hpq : cohomEqv p q) :
        p 1 = 1 ↔ q 1 = 1 := by
      induction hpq with
      | rel p q hpq =>
          obtain ⟨y, ψ, hp, hq⟩ := hpq
          have hy : y = 1 := Subsingleton.elim _ _
          subst y
          rw [hp, hq, one_mul]
          exact (square_eq_one _).symm
      | refl p => exact Iff.rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hf : f 1 ≠ 1 := by
      change φ (x * 1) ≠ 1
      simp only [mul_one, φ, hx, if_false]
      decide
    have hg : g 1 = 1 := by
      change φ x * φ 1 = 1
      simp only [φ, hx, if_false, if_true]
      decide
    exact fun h => hf ((invariant h).mpr hg)
