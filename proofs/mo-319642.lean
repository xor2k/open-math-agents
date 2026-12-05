import OMAStatements.S_mo_319642

theorem OMA.solution : type_of% @OMA.S_mo_319642.main := by
  classical
  intro V _ _ A
  dsimp only
  constructor
  · apply Set.ext
    intro z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.Bijective, not_and_or]
  have hSpectrum :
      {z : ℂ | ¬ Function.Surjective (A - z • (LinearMap.id : V →ₗ[ℂ] V))} =
      {z : ℂ | ¬ Function.Injective
        (A.dualMap - z • (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V))} := by
    apply Set.ext
    intro z
    let B : V →ₗ[ℂ] V := A - z • LinearMap.id
    let D : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V := A.dualMap - z • LinearMap.id
    change ¬ Function.Surjective B ↔ ¬ Function.Injective D
    have hdual : B.dualMap = D := by
      apply LinearMap.ext
      intro ω
      apply LinearMap.ext
      intro v
      simp [B, D, smul_eq_mul]
    rw [← hdual, LinearMap.dualMap_injective_iff]
  refine ⟨hSpectrum, ?_⟩
  rw [hSpectrum]
  apply Set.ext
  intro z
  let D : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V := A.dualMap - z • LinearMap.id
  change ¬ Function.Injective D ↔ ∃ ω : Module.Dual ℂ V, ω ≠ 0 ∧ ∀ v, ω (A v) = z * ω v
  rw [injective_iff_map_eq_zero D]
  simp only [not_forall, exists_prop]
  apply exists_congr
  intro ω
  rw [and_comm]
  apply and_congr_right
  intro _
  rw [LinearMap.ext_iff]
  simp [D, smul_eq_mul, sub_eq_zero]
