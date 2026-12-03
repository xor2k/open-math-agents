import OMAStatements.S_mo_253244

/-!
# The center detects nontrivial semidirect products of abelian groups
-/

open SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ ρ z
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have h1 := congr_arg SemidirectProduct.left (h ⟨a, 1⟩)
        simpa using h1
      · refine ⟨?_, ?_⟩
        · have h1 := congr_arg SemidirectProduct.left (h ⟨1, b⟩)
          simpa using h1
        · have h2 := congr_arg SemidirectProduct.right (h ⟨1, b⟩)
          simpa using h2
    · rintro ⟨ha, hb⟩ ⟨a, b⟩
      ext
      · simp [(hb b).1, ha a]
      · simp [(hb b).2]
  · intro A B _ _ ρ
    constructor
    · rintro ⟨e⟩ b a
      have hcomm : (⟨a, 1⟩ : A ⋊[ρ] B) * ⟨1, b⟩ = ⟨1, b⟩ * ⟨a, 1⟩ := by
        apply e.injective
        rw [map_mul, map_mul, mul_comm]
      have hleft := congr_arg SemidirectProduct.left hcomm
      simpa using hleft.symm
    · intro h
      refine ⟨{
        toFun := fun x => (x.left, x.right)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun x y => by
          ext <;> simp [h]
      }⟩
