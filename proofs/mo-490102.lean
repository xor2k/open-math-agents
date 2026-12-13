import OMAStatements.S_mo_490102

theorem OMA.solution : type_of% @OMA.S_mo_490102.main := by
  intro r B _ θ R _ hker
  let F := FreeGroup (Fin r)
  let S : Set (F × F) :=
    Set.range (fun i : Fin r => (FreeGroup.of i, FreeGroup.of i)) ∪
      (fun w : F => ((1 : F), w)) '' R
  let H := Subgroup.closure S
  change OMA.S_mo_490102.fiberProd θ = H
  have hrel {w : F} (hw : w ∈ R) : (1, w) ∈ H :=
    Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩)
  apply le_antisymm
  · let d : F →* F × F :=
      { toFun := fun x => (x, x)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hd_top : (⊤ : Subgroup F) ≤ H.comap d := by
      rw [← FreeGroup.closure_range_of (Fin r), Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      change (FreeGroup.of i, FreeGroup.of i) ∈ H
      exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
    have hd (x : F) : (x, x) ∈ H := hd_top (Subgroup.mem_top x)
    let K := H.comap (MonoidHom.inr F F)
    let hnormal : K.Normal :=
      { conj_mem := by
          intro w hw g
          change (1, w) ∈ H at hw
          change (1, g * w * g⁻¹) ∈ H
          have hm := H.mul_mem (H.mul_mem (hd g) hw) (H.inv_mem (hd g))
          change (g * 1 * g⁻¹, g * w * g⁻¹) ∈ H at hm
          have hg : g * 1 * g⁻¹ = 1 :=
            (congrArg (fun x : F => x * g⁻¹) (mul_one g)).trans (mul_inv_cancel g)
          rwa [hg] at hm }
    have hK : θ.ker ≤ K := by
      rw [hker]
      exact @Subgroup.normalClosure_le_normal _ _ _ _ hnormal (fun w hw => hrel hw)
    rintro ⟨u, v⟩ huv
    change θ u = θ v at huv
    have hw : u⁻¹ * v ∈ θ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, huv, inv_mul_cancel]
    have hv : (1, u⁻¹ * v) ∈ H := hK hw
    have hm := H.mul_mem (hd u) hv
    change (u * 1, u * (u⁻¹ * v)) ∈ H at hm
    simpa using hm
  · change Subgroup.closure S ≤ _
    rw [Subgroup.closure_le]
    intro p hp
    change p ∈ Set.range (fun i : Fin r => (FreeGroup.of i, FreeGroup.of i)) ∪
      (fun w : F => ((1 : F), w)) '' R at hp
    rcases hp with ⟨i, rfl⟩ | ⟨w, hw, rfl⟩
    · rfl
    · have hkw : w ∈ θ.ker := by
        rw [hker]
        exact Subgroup.subset_normalClosure hw
      change θ 1 = θ w
      rw [map_one, MonoidHom.mem_ker.mp hkw]
