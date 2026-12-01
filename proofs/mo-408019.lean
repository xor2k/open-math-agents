import OMAStatements.S_mo_408019

private theorem factor_set_eq_iff {G : Type} [Group G] (a b c r s q : G) :
    a * (r * b * r⁻¹) * (r * s * q⁻¹) = c ↔ (a * r) * (b * s) = c * q := by
  have h : a * (r * b * r⁻¹) * (r * s * q⁻¹) = ((a * r) * (b * s)) * q⁻¹ := by
    group
  rw [h, mul_inv_eq_iff_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_408019.main := by
  classical
  intro W H X Y _ _ _ _ α β f b hcomm
  constructor
  · rintro ⟨lift, hliftα, hliftβ⟩
    have hα (w : W) : lift (α w) = f w := DFunLike.congr_fun hliftα w
    have hβ (h : H) : β (lift h) = b h := DFunLike.congr_fun hliftβ h
    refine ⟨fun h => ⟨lift h, hβ h⟩, ?_, ?_⟩
    · intro w hw
      rw [← hα w, hw, map_one]
    · intro t htβ htα
      let d (h : H) : β.ker := ⟨lift h * (t h)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hβ, htβ, mul_inv_cancel]⟩
      have hd (h : H) : (d h : X) * t h = lift h := inv_mul_cancel_right _ _
      refine ⟨d, ?_, ?_⟩
      · intro w
        apply Subtype.ext
        change lift (α w) * (t (α w))⁻¹ = 1
        rw [hα, htα, mul_inv_cancel]
      · intro u v
        apply (factor_set_eq_iff _ _ _ _ _ _).mpr
        simpa only [hd] using (map_mul lift u v).symm
  · rintro ⟨himage, hker, hcorrect⟩
    have hfiber {u v : W} (h : α u = α v) : f u = f v := by
      have hk : α (u * v⁻¹) = 1 := by
        rw [map_mul, map_inv, h, mul_inv_cancel]
      exact mul_inv_eq_one.mp (by simpa only [map_mul, map_inv] using hker _ hk)
    let t (h : H) : X :=
      if hw : ∃ w, α w = h then f (Classical.choose hw) else Classical.choose (himage h)
    have htβ (h : H) : β (t h) = b h := by
      dsimp only [t]
      split
      · rename_i hw
        have h := DFunLike.congr_fun hcomm (Classical.choose hw)
        simpa only [MonoidHom.comp_apply, Classical.choose_spec hw] using h
      · exact Classical.choose_spec (himage h)
    have htα (w : W) : t (α w) = f w := by
      have hw : ∃ v, α v = α w := ⟨w, rfl⟩
      dsimp only [t]
      rw [dif_pos hw]
      exact hfiber (Classical.choose_spec hw)
    obtain ⟨d, hdα, hd_mul⟩ := hcorrect t htβ htα
    let lift : H →* X := MonoidHom.mk' (fun h => (d h : X) * t h) fun u v =>
      (factor_set_eq_iff _ _ _ _ _ _).mp (hd_mul u v) |>.symm
    refine ⟨lift, ?_, ?_⟩
    · apply MonoidHom.ext
      intro w
      change (d (α w) : X) * t (α w) = f w
      simp only [hdα, Subgroup.coe_one, one_mul, htα]
    · apply MonoidHom.ext
      intro h
      change β ((d h : X) * t h) = b h
      rw [map_mul, MonoidHom.mem_ker.mp (d h).property, htβ, one_mul]
