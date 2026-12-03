import OMAStatements.S_mo_385743

open OMA.S_mo_385743

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  let f : DihedralGroup 0 → DihedralGroup 0
    | .r z => .r (m * z)
    | .sr z => .sr (m * z)
  let φ : DihedralGroup 0 →* DihedralGroup 0 :=
    { toFun := f
      map_one' := by
        change DihedralGroup.r (m * 0) = DihedralGroup.r 0
        rw [mul_zero]
      map_mul' := by
        intro a b
        cases a <;> cases b <;>
          simp [f, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
            DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, mul_add, mul_sub] }
  refine ⟨φ, ?_, fun _ => rfl, fun _ => rfl⟩
  intro a b hab
  change f a = f b at hab
  cases a <;> cases b <;> simp [f, hm] at hab ⊢ <;> exact hab
