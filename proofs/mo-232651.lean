import OMAStatements.S_mo_232651

open OMA.S_mo_232651

namespace OMA.P_mo_232651

private def source : Two PUnit ℚ where
  d := 0
  b := 0
  r := 0
  alt _ := by simp
  jac _ _ _ := by simp
  rep _ _ _ := by simp
  der _ _ := by simp

private def targetAction : ℚ →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.id.smulRight ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ))

private theorem targetAction_apply (x : ℚ) (u : ℚ × ℚ) :
    targetAction x u = (x * u.2, 0) := by
  simp [targetAction, LinearMap.smul_apply, Prod.smul_mk, smul_eq_mul]

private def target : Two ℚ (ℚ × ℚ) where
  d := LinearMap.inl ℚ ℚ ℚ
  b := 0
  r := targetAction
  alt _ := by simp
  jac _ _ _ := by simp
  rep _ _ _ := by simp [targetAction_apply]
  der _ _ := by simp [targetAction_apply]

private def inclusion : Strict source target where
  f := 0
  g := LinearMap.inr ℚ ℚ ℚ
  chain _ := by simp [source, target]
  br _ _ := by simp [target]
  act _ _ := by simp [source, target]

private theorem inclusion_qi : QI source.d target.d inclusion.f inclusion.g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _ _
    exact Subsingleton.elim x 0
  · intro z hz
    have hz0 : z = 0 := congrArg Prod.fst hz
    exact ⟨0, map_zero _, (map_zero _).trans hz0.symm⟩
  · rintro u ⟨z, hz⟩
    have hu : (0 : ℚ) = u := congrArg Prod.snd hz
    exact ⟨0, (map_zero _).trans hu⟩
  · intro v
    exact ⟨v.2, v.1, by simp [inclusion, target, Prod.mk_add_mk]⟩

end OMA.P_mo_232651

open OMA.P_mo_232651

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232651.main) := by
  intro h
  have htw := h PUnit ℚ ℚ (ℚ × ℚ) source target inclusion 1 inclusion_qi
  -- Twisting by (0, 1) cancels the target differential in degree zero.
  have hcycle : tw target (inclusion.g 1) 1 = 0 := by
    simp [tw, target, inclusion, targetAction_apply]
  obtain ⟨x, _, hx⟩ := htw.2.1 1 hcycle
  simp [inclusion] at hx
