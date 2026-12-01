import OMAStatements.S_mo_313306

open OMA.S_mo_313306

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let f := LinearMap.fst ℚ ℚ ℚ
  let g := LinearMap.snd ℚ ℚ ℚ
  let d : Plane →ₗ[ℚ] Plane := (f + g).prod (f + (2 : ℚ) • g)
  have hrange : LinearMap.range d = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨a, b⟩
    refine ⟨(2 * a - b, b - a), ?_⟩
    ext <;> simp [d, f, g, smul_eq_mul] <;> ring
  have haxis : 0 < Module.finrank ℚ axis := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨(1, 0), rfl⟩, ?_⟩
    intro h
    exact one_ne_zero (congrArg (fun v : axis => v.val.1) h)
  have hquot : Module.finrank ℚ (Plane ⧸ LinearMap.range d) = 0 := by
    let : Subsingleton (Plane ⧸ LinearMap.range d) :=
      Submodule.Quotient.subsingleton_iff.mpr hrange
    exact Module.finrank_zero_of_subsingleton
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [d, f, g]
  · norm_num [d, f, g]
  · norm_num [d, f, g]
  · norm_num [d, f, g]
  · have hintersection : LinearMap.range d ⊓ axis = axis := by rw [hrange, top_inf_eq]
    calc
      0 < Module.finrank ℚ axis := haxis
      _ = Module.finrank ℚ (LinearMap.range d ⊓ axis : Submodule ℚ Plane) :=
        congrArg (fun S : Submodule ℚ Plane => Module.finrank ℚ S) hintersection.symm
  · simpa only [hquot] using haxis
