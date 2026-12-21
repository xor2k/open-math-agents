import OMAStatements.S_mo_359235

open OMA.S_mo_359235 Topology

theorem OMA.solution : type_of% @OMA.S_mo_359235.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    by_contra! h
    exact p.property (Prod.ext h.1 h.2 : p.val = 0)
  · rintro ⟨x,y⟩ hx
    change x ≠ 0 at hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold chartX
      fun_prop (disch := exact hx)
    · simp [undoX, chartX, hx]
    · intro a ha
      simp [chartX, Complex.real_smul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha)]
    · intro hy
      change y ≠ 0 at hy
      constructor
      · simp [chartX, switchChart, hx]
      · unfold switchChart chartX
        fun_prop (disch := exact div_ne_zero hy hx)
  · rintro ⟨x,y⟩ hy
    change y ≠ 0 at hy
    exact ⟨differentiableAt_snd.prodMk (differentiableAt_fst.mul differentiableAt_snd),
      by simp [chartX, undoX, hy]⟩
  · let e : Punctured ≃ₜ Sphere3 × ℝ := (homeomorphUnitSphereProd Plane).trans
      ((Homeomorph.refl Sphere3).prodCongr Real.expOrderIso.symm.toHomeomorph)
    let f : ℝ → AddCircle (1 : ℝ) := fun x => x
    have hf : IsOpenQuotientMap f := QuotientAddGroup.isOpenQuotientMap_mk
    refine ⟨Prod.map id f ∘ e, (IsOpenQuotientMap.id.prodMap hf).comp e.isOpenQuotientMap, ?_⟩
    intro p q
    obtain ⟨⟨u,x⟩, rfl⟩ := e.symm.surjective p
    obtain ⟨⟨v,y⟩, rfl⟩ := e.symm.surjective q
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, Prod.map_apply, id_eq,
      Prod.mk.injEq]
    have he (w : Sphere3) (z : ℝ) : (e.symm (w,z)).val = Real.exp z • w.val := rfl
    have h (n : ℤ) : Real.exp (n : ℝ) • (e.symm (v,y)).val =
        (e.symm (v,(n : ℝ) + y)).val := by
      rw [he, he, Real.exp_add, smul_smul]
    simp only [h, Subtype.val_inj, e.symm.injective.eq_iff, Prod.mk.injEq]
    rw [exists_and_left]
    apply and_congr_right
    intro _
    change (x : AddCircle (1 : ℝ)) = y ↔ _
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one]
    exact exists_congr fun n => by constructor <;> intro hn <;> linarith
  · let e : (ℤ →+ ℚ) ≃ₗ[ℚ] ℚ :=
      { (zmultiplesHom ℚ).symm with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_self]
    omega
