import OMAStatements.S_arxiv_2501_06045

open TensorProduct Coalgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  dsimp only
  let e : H →ₗ[k] k := counit
  let u : k →ₗ[k] C := (LinearMap.id : k →ₗ[k] k).smulRight (π 1)
  have hu (t : k) : u t = t • π 1 := rfl
  have counitOnRight (x : H) : e.lTensor H (comul x) = x ⊗ₜ[k] (1 : k) :=
    lTensor_counit_comul x
  have counitOnLeft (x : H) : e.rTensor H (comul x) = (1 : k) ⊗ₜ[k] x :=
    rTensor_counit_comul x
  have left :
      (∀ x ∈ A, π.toLinearMap.rTensor H (comul x) = π 1 ⊗ₜ[k] x) ↔
        ∀ x ∈ A, π x = e x • π 1 := by
    constructor
    · intro h x hx
      have he : π x ⊗ₜ[k] (1 : k) = π 1 ⊗ₜ[k] e x := by
        calc
          _ = π.toLinearMap.rTensor k (e.lTensor H (comul x)) := by
            rw [counitOnRight, LinearMap.rTensor_tmul]
            rfl
          _ = e.lTensor C (π.toLinearMap.rTensor H (comul x)) := by
            change ((π.toLinearMap.rTensor k).comp (e.lTensor H)) (comul x) =
              ((e.lTensor C).comp (π.toLinearMap.rTensor H)) (comul x)
            rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
          _ = _ := by rw [h x hx, LinearMap.lTensor_tmul]
      simpa using congrArg (TensorProduct.rid k C) he
    · intro h x hx
      have agree : π.toLinearMap.comp A.subtype = (u.comp e).comp A.subtype :=
        LinearMap.ext fun a => h a a.property
      obtain ⟨z, hz⟩ := hA x hx
      calc
        π.toLinearMap.rTensor H (comul x) = (π.toLinearMap.comp A.subtype).rTensor H z := by
          rw [LinearMap.rTensor_comp_apply, hz]
        _ = u.rTensor H (e.rTensor H (comul x)) := by
          rw [agree, LinearMap.rTensor_comp_apply, hz, LinearMap.rTensor_comp_apply]
        _ = _ := by rw [counitOnLeft, LinearMap.rTensor_tmul, hu, one_smul]
  have right :
      (∀ x ∈ B, π.toLinearMap.lTensor H (comul x) = x ⊗ₜ[k] π 1) ↔
        ∀ x ∈ B, π x = e x • π 1 := by
    constructor
    · intro h x hx
      have he : (1 : k) ⊗ₜ[k] π x = e x ⊗ₜ[k] π 1 := by
        calc
          _ = π.toLinearMap.lTensor k (e.rTensor H (comul x)) := by
            rw [counitOnLeft, LinearMap.lTensor_tmul]
            rfl
          _ = e.rTensor C (π.toLinearMap.lTensor H (comul x)) := by
            change ((π.toLinearMap.lTensor k).comp (e.rTensor H)) (comul x) =
              ((e.rTensor C).comp (π.toLinearMap.lTensor H)) (comul x)
            rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
          _ = _ := by rw [h x hx, LinearMap.rTensor_tmul]
      simpa using congrArg (TensorProduct.lid k C) he
    · intro h x hx
      have agree : π.toLinearMap.comp B.subtype = (u.comp e).comp B.subtype :=
        LinearMap.ext fun b => h b b.property
      obtain ⟨z, hz⟩ := hB x hx
      calc
        π.toLinearMap.lTensor H (comul x) = (π.toLinearMap.comp B.subtype).lTensor H z := by
          rw [LinearMap.lTensor_comp_apply, hz]
        _ = u.lTensor H (e.lTensor H (comul x)) := by
          rw [agree, LinearMap.lTensor_comp_apply, hz, LinearMap.lTensor_comp_apply]
        _ = _ := by rw [counitOnRight, LinearMap.lTensor_tmul, hu, one_smul]
  have augmentation (S : Submodule k H) (h1 : (1 : H) ∈ S) :
      (∀ x ∈ S, π x = e x • π 1) ↔ S ⊓ LinearMap.ker e ≤ LinearMap.ker π.toLinearMap := by
    constructor
    · intro h x hx
      have hx0 := LinearMap.mem_ker.mp hx.2
      exact LinearMap.mem_ker.mpr (by
        change π x = 0
        simpa only [hx0, zero_smul] using h x hx.1)
    · intro h x hx
      have hy : x - e x • (1 : H) ∈ S ⊓ LinearMap.ker e :=
        ⟨S.sub_mem hx (S.smul_mem _ h1), LinearMap.mem_ker.mpr (by
          have he1 : e 1 = 1 := Bialgebra.counit_one
          rw [map_sub, map_smul, he1, smul_eq_mul, mul_one, sub_self])⟩
      have hz := LinearMap.mem_ker.mp (h hy)
      change π.toLinearMap x = e x • π.toLinearMap 1
      exact sub_eq_zero.mp (by simpa only [map_sub, map_smul] using hz)
  exact ⟨left, right, fun h => left.trans (augmentation A h),
    fun h => right.trans (augmentation B h)⟩
