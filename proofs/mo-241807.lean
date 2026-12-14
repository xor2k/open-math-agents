import OMAStatements.S_mo_241807

open OMA.S_mo_241807 exteriorPower
open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241807.main) := by
  intro h
  obtain ⟨μ, hμ⟩ := h 1
  have hd : Module.finrank ℂ (DetLine (Fin 1)) = 1 := by
    simp [DetLine, exteriorPower.finrank_eq]
  obtain ⟨u, _, hu⟩ := finrank_eq_one_iff'.mp hd
  have fixed (z : DetLine (Fin 2 × Fin 1)) : detSwap 1 z = z := by
    obtain ⟨t, rfl⟩ := μ.surjective z
    induction t using TensorProduct.induction_on with
    | zero => rw [LinearEquiv.map_zero, LinearMap.map_zero]
    | add a b ha hb => rw [LinearEquiv.map_add, LinearMap.map_add, ha, hb]
    | tmul x y =>
      rw [hμ]
      obtain ⟨a, rfl⟩ := hu x
      obtain ⟨b, rfl⟩ := hu y
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_comm a b]
  let V := (Fin 2 × Fin 1) → ℂ
  let v : Fin 2 → V := fun i p => if p.1 = i then 1 else 0
  let f : V →ₗ[ℂ] V := LinearMap.funLeft ℂ ℂ (swapComponents 1)
  have hf : f ∘ v = v ∘ Equiv.swap 0 1 := by
    funext i p
    change (if Equiv.swap (0 : Fin 2) 1 p.1 = i then (1 : ℂ) else 0) = _
    simp [v, Equiv.swap_apply_def]
    <;> grind
  have hw := fixed (ιMulti ℂ 2 v)
  change exteriorPower.map 2 f (ιMulti ℂ 2 v) = ιMulti ℂ 2 v at hw
  rw [map_apply_ιMulti, hf, AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1)] at hw
  let g : Fin 2 → Module.Dual ℂ V := fun i => LinearMap.proj (i, 0)
  have he := congrArg (alternatingMapToDual ℂ V 2 g) hw
  simp [alternatingMapToDual_apply_ιMulti, Matrix.det_fin_two, g, v] at he
  change (0 : ℂ) * 0 - 1 * 1 = 1 * 1 - 0 * 0 at he
  norm_num at he
