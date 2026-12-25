import OMAStatements.S_mo_50289

open OMA.S_mo_50289

theorem OMA.solution : type_of% @OMA.S_mo_50289.main := by
  constructor
  · intro k _ T T2 base hmap_scale hmap_add pairEq
      h_scale_one h_scale_zero h_scale_mul
      h_add_zero_r h_add_zero_l h_add_comm h_add_assoc
      h_smul_add h_add_smul
    let acg : AddCommGroup T :=
      { add := fun s t => hmap_add (pairEq.symm (s, t))
        zero := base
        neg := fun t => hmap_scale (-1) t
        add_assoc := h_add_assoc
        zero_add := h_add_zero_l
        add_zero := h_add_zero_r
        add_comm := h_add_comm
        neg_add_cancel := fun t => by
          calc hmap_add (pairEq.symm (hmap_scale (-1) t, t))
              = hmap_add (pairEq.symm (hmap_scale (-1) t, hmap_scale 1 t)) := by
                rw [h_scale_one]
            _ = hmap_scale (-1 + 1) t := (h_add_smul (-1) 1 t).symm
            _ = hmap_scale 0 t := by norm_num
            _ = base := h_scale_zero t
        nsmul := @nsmulRec T ⟨base⟩ ⟨fun s t => hmap_add (pairEq.symm (s, t))⟩
        zsmul := @zsmulRec T ⟨base⟩ ⟨fun s t => hmap_add (pairEq.symm (s, t))⟩
          ⟨fun t => hmap_scale (-1) t⟩
          (@nsmulRec T ⟨base⟩ ⟨fun s t => hmap_add (pairEq.symm (s, t))⟩) }
    let mod : Module k T :=
      { smul := hmap_scale
        one_smul := h_scale_one
        mul_smul := h_scale_mul
        smul_zero := fun c => by
          change hmap_scale c base = base
          rw [← h_scale_zero base, ← h_scale_mul, mul_zero, h_scale_zero]
        smul_add := h_smul_add
        add_smul := h_add_smul
        zero_smul := h_scale_zero }
    exact ⟨acg, mod, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro OL EndR Endk _ _ _ red hred α₁ α₂ hcomp
    ext x
    exact hred (congrArg (fun f => f x) hcomp)
