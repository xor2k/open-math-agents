import OMAStatements.S_mo_439215

open OMA.S_mo_439215

theorem OMA.solution : type_of% @OMA.S_mo_439215.main := by
  classical
  intro V _ _ R s hfinite hspan hR _ _ G _ _
  let H : Subgroup (V ≃ₗ[ℝ] V) :=
    { carrier := {g | Set.MapsTo g R R ∧ Set.MapsTo g.symm R R}
      one_mem' := by
        exact ⟨fun x hx => hx, fun x hx => hx⟩
      mul_mem' := by
        intro a b ha hb
        exact ⟨fun x hx => ha.1 (hb.1 hx), fun x hx => hb.2 (ha.2 hx)⟩
      inv_mem' := by
        intro a ha
        exact ⟨ha.2, ha.1⟩ }
  have hH : Subgroup.closure (Set.range s) ≤ H := by
    rw [Subgroup.closure_le]
    rintro g ⟨a, rfl⟩
    change Set.MapsTo (s a) R R ∧ Set.MapsTo (s a).symm R R
    constructor
    · intro v hv
      rw [← hR a]
      exact ⟨v, hv, rfl⟩
    · intro v hv
      have hv' : v ∈ (s a : V → V) '' R := by rwa [hR a]
      obtain ⟨w, hw, hEq⟩ := hv'
      rw [← hEq, LinearEquiv.symm_apply_apply]
      exact hw
  let restrict : Subgroup.closure (Set.range s) → (R → R) :=
    fun g a => ⟨g.val a, (hH g.property).1 a.property⟩
  have hrestrict : Function.Injective restrict := by
    intro x y he
    have hle : Submodule.span ℝ R ≤ LinearMap.ker
        (x.val.toLinearMap - y.val.toLinearMap) := by
      apply Submodule.span_le.mpr
      intro v hv
      have hh := congrArg Subtype.val (congrFun he ⟨v, hv⟩)
      change x.val v = y.val v at hh
      simp [LinearMap.mem_ker, LinearMap.sub_apply, hh]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    have hh := hle (show v ∈ Submodule.span ℝ R by rw [hspan]; trivial)
    simpa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hh
  let := hfinite.fintype
  let : Finite (Subgroup.closure (Set.range s)) := Finite.of_injective restrict hrestrict
  rintro ⟨f, hf⟩
  let : Finite G := Finite.of_surjective f hf
  first | exact not_finite G | exact (not_finite G) inferInstance
