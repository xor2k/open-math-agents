import OMAStatements.S_mo_266521

open OMA.S_mo_266521

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G hG
  constructor
  · intro a
    constructor
    · constructor
      · intro x y h
        change a * x = a * y at h
        simpa [← mul_assoc] using congrArg (fun z : G => a⁻¹ * z) h
      · intro y
        exact ⟨a⁻¹ * y, by simp [← mul_assoc]⟩
    · constructor
      · intro x y h
        change x * a = y * a at h
        simpa [mul_assoc] using congrArg (fun z : G => z * a⁻¹) h
      · intro y
        exact ⟨y * a⁻¹, by simp [mul_assoc]⟩
  · let inversion : Equiv.Perm G :=
      { toFun := fun x => x⁻¹
        invFun := fun x => x⁻¹
        left_inv := fun x => inv_inv x
        right_inv := fun x => inv_inv x }
    refine ⟨inversion, inversion, inversion, ?_⟩
    intro a b
    change (a * b)⁻¹ = b⁻¹ * a⁻¹
    first | exact mul_inv_rev a b | group
