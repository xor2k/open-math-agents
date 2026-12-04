import OMAStatements.S_mo_280878

open OMA.S_mo_280878

theorem OMA.solution : type_of% @OMA.S_mo_280878.main := by
  intro G _ _ i hi h hh
  have hih : i h = h⁻¹ := by
    simpa using (congrArg (fun x : G => x⁻¹) hh).symm
  let j : G ≃* G := i.trans (MulAut.conj h⁻¹)
  have hj (g : G) : j g = h⁻¹ * i g * h := by
    simp [j, MulAut.conj_apply]
  refine ⟨j, hj, ?_⟩
  intro g
  simp only [hj, map_mul, map_inv, hi, hih, inv_inv]
  group
