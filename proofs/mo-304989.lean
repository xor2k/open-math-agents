import OMAStatements.S_mo_304989

open OMA.S_mo_304989

theorem OMA.solution : type_of% @OMA.S_mo_304989.main := by
  intro k A M _ _ _ _ _ _ ρ
  let τ : Module.End k M →ₗ[k] Module.Dual k A :=
    { toFun := fun t =>
        (LinearMap.trace k M).comp ((LinearMap.mulRight k t).comp ρ.toLinearMap)
      map_add' := by
        intro t u
        ext a
        simp [mul_add]
      map_smul' := by
        intro c t
        ext a
        simp }
  have trace_pair (t : Module.End k M) (a : A) :
      τ t a = LinearMap.trace k M (ρ a * t) := rfl
  refine ⟨τ, trace_pair, ?_, fun a => by rw [trace_pair, mul_one]⟩
  have map_left (b : A) (t : Module.End k M) :
      (τ t).comp (LinearMap.mulRight k b) = τ (ρ b * t) := by
    ext a
    change τ t (a * b) = τ (ρ b * t) a
    simp only [trace_pair, map_mul, mul_assoc]
  have map_right (b : A) (t : Module.End k M) :
      (τ t).comp (LinearMap.mulLeft k b) = τ (t * ρ b) := by
    ext a
    change τ t (b * a) = τ (t * ρ b) a
    rw [trace_pair, trace_pair, map_mul ρ b a, ← mul_assoc (ρ a) t (ρ b)]
    exact (LinearMap.trace_mul_cycle k (ρ a) t (ρ b)).symm
  intro n f x
  simp only [dDual, dEnd, delta, LinearMap.compMultilinearMap_apply,
    map_add, map_sum, map_smul, map_left, map_right]
