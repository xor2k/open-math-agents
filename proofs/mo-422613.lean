import OMAStatements.S_mo_422613

open OMA.S_mo_422613 (Crossed)

theorem OMA.solution : type_of% @OMA.S_mo_422613.main := by
  classical
  intro D L _ _ _ j ρ _ hρ U V T W Z _ _ _ _ _ _ _ _ _ _
    up down incl inclT ambientDown hincl hinclT hchain hcompat hfinite x hx a _ hmem
  choose v hv using hmem
  have hvker (b : Crossed D) : v b ∈ LinearMap.ker down := by
    apply LinearMap.mem_ker.mpr
    apply hinclT
    rw [map_zero, ← hcompat, hv, ambientDown.map_smul, hx, smul_zero]
  let lift : Crossed D →ₗ[D] LinearMap.ker down :=
    { toFun := fun b => ⟨v b, hvker b⟩
      map_add' := fun b c => by
        apply Subtype.ext
        change v (b + c) = v b + v c
        apply hincl
        rw [map_add, hv, hv, hv, add_mul, map_add, add_smul]
      map_smul' := fun s b => by
        apply Subtype.ext
        change v (s • b) = s • v b
        apply hincl
        rw [incl.map_smulₛₗ, hv, hv, smul_mul_assoc, hρ, mul_smul] }
  let boundaries := LinearMap.range (up.codRestrict (LinearMap.ker down)
    (fun y => LinearMap.congr_fun hchain y))
  let _ : Module.Finite D (LinearMap.ker down ⧸ boundaries) := hfinite
  let f := boundaries.mkQ.comp lift
  have hnoninj : ¬ Function.Injective f := by
    intro hf
    let _ : Module.Finite D (Crossed D) := FiniteDimensional.of_injective f hf
    let _ : Finite (Multiplicative ℤ) :=
      Module.Finite.finite_basis (SkewMonoidAlgebra.basisSingleOne (k := D))
    exact not_finite (Multiplicative ℤ)
  have hker : LinearMap.ker f ≠ ⊥ := fun h => hnoninj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨b, hb, hbne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hbq : Submodule.Quotient.mk (lift b) = 0 := LinearMap.mem_ker.mp hb
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero boundaries).mp hbq)
  refine ⟨b, hbne, y, (hv b).symm.trans ?_⟩
  exact congrArg (fun z : LinearMap.ker down => incl z.val) hy.symm
