import OMAStatements.S_mo_379972

open OMA.S_mo_379972

theorem OMA.solution : type_of% @OMA.S_mo_379972.main := by
  intro k V G _ _ _ _ _ m M
  let U : Subgroup G := M.chi.ker
  let actionMap : G → Module.End k V := fun g =>
    { toFun := fun v => g • v
      map_add' := M.smul_add g
      map_smul' := M.smul_smul_k g }
  have hstep : ∀ u ∈ U, ∀ i v, v ∈ M.W (i + 1) → actionMap u v - v ∈ M.W i := by
    intro u hu i v hv
    have hchi : M.chi u = 1 := hu
    have h := M.tate_gr u i v hv
    simp only [hchi, one_zpow, Units.val_one, one_smul] at h
    exact h
  have hstep_sub : ∀ u ∈ U, ∀ i v, v ∈ M.W i → (actionMap u - (1 : Module.End k V)) v ∈ M.W (i - 1) := by
    intro u hu i v hv
    cases i with
    | zero =>
      rw [M.base] at hv
      have : v = 0 := hv
      subst this
      simp [M.base]
    | succ j =>
      simpa [LinearMap.sub_apply, Module.End.one_apply] using hstep u hu j v hv
  have hpow : ∀ u ∈ U, ∀ r i v, v ∈ M.W i →
      ((actionMap u - (1 : Module.End k V)) ^ r) v ∈ M.W (i - r) := by
    intro u hu r
    induction r with
    | zero =>
      intro i v hv
      simpa using hv
    | succ r ih =>
      intro i v hv
      have h1 : ((actionMap u - (1 : Module.End k V)) ^ r) v ∈ M.W (i - r) := ih i v hv
      have h2 := hstep_sub u hu (i - r) _ h1
      have hsub : i - r - 1 = i - (r + 1) := by omega
      rw [hsub] at h2
      simpa [pow_succ', Module.End.mul_apply] using h2
  refine ⟨inferInstance, hstep, hpow, ?_, ?_, ?_⟩
  · intro u hu
    ext v
    have hv : v ∈ M.W (m + 1) := by rw [M.top]; trivial
    have h := hpow u hu (m + 1) (m + 1) v hv
    simp only [Nat.sub_self, M.base, Submodule.mem_bot] at h
    simpa using h
  · intro u₁ hu₁ u₂ hu₂ i v hv
    have h2 : (actionMap u₂ - (1 : Module.End k V)) v ∈ M.W (i - 1) := hstep_sub u₂ hu₂ i v hv
    have h1 : (actionMap u₁ - (1 : Module.End k V)) ((actionMap u₂ - (1 : Module.End k V)) v) ∈ M.W (i - 1 - 1) :=
      hstep_sub u₁ hu₁ (i - 1) _ h2
    have hsub : i - 1 - 1 = i - 2 := by omega
    rw [hsub] at h1
    simpa [actionMap, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub] using h1
  · refine ⟨QuotientGroup.kerLift M.chi, ?_, ?_⟩
    · exact QuotientGroup.kerLift_injective M.chi
    · intro g
      exact QuotientGroup.kerLift_mk M.chi g
