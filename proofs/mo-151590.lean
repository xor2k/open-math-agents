import OMAStatements.S_mo_151590

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151590.main) := by
  intro h
  let A : CommRingCat := CommRingCat.of (ULift ℤ)
  let B : CommRingCat := CommRingCat.of (ULift (ℤ × ℤ))
  let φ : A ⟶ B := CommRingCat.ofHom
    { toFun := fun x ↦ ⟨(x.down, x.down)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let R : CosimplicialObject CommRingCat := (Functor.const SimplexCategory).obj A
  let S : CosimplicialObject CommRingCat := (Functor.const SimplexCategory).obj B
  let f : R ⟶ S := (Functor.const SimplexCategory).map φ
  have hcocart : OMA.S_mo_151590.IsCocartesian f := fun _ _ _ ↦ IsPushout.of_id_snd
  have hcov : OMA.S_mo_151590.CoversInDegreeZero (⊤ : GrothendieckTopology Scheme)
      (OMA.S_mo_151590.specMap f) := trivial
  have hhyp := h (⊤ : GrothendieckTopology Scheme) f hcocart hcov
  let T : Scheme := Scheme.Spec.obj (Opposite.op A)
  have hpb := hhyp.2 0 T
  dsimp only at hpb
  rw [Types.isPullback_iff] at hpb
  let p₁ : B ⟶ A := CommRingCat.ofHom
    { toFun := fun x ↦ ⟨x.down.1⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let p₂ : B ⟶ A := CommRingCat.ofHom
    { toFun := fun x ↦ ⟨x.down.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let y₁ : T ⟶ Scheme.Spec.obj (Opposite.op B) := Scheme.Spec.map p₁.op
  let y₂ : T ⟶ Scheme.Spec.obj (Opposite.op B) := Scheme.Spec.map p₂.op
  have hy₁₂ : y₁ ≠ y₂ := by
    intro heq
    have h2 : p₁ = p₂ := Quiver.Hom.op_inj (Spec.fullyFaithful.map_injective heq)
    have h3 : p₁ ⟨(0, 1)⟩ = p₂ ⟨(0, 1)⟩ := congrFun (congrArg (·.hom) h2) ⟨(0, 1)⟩
    dsimp [p₁, p₂] at h3
    cases h3
  let H := coyoneda.obj (Opposite.op T)
  let YT : SSet := (S.op ⋙ Scheme.Spec) ⋙ H
  let XT : SSet := (R.op ⋙ Scheme.Spec) ⋙ H
  have hXT_sub : ∀ (k : SimplexCategory), Subsingleton (XT.obj (Opposite.op k)) := by
    intro k
    constructor
    intro a b
    have ha : ∃ g : A ⟶ A, Scheme.Spec.map g.op = a :=
      ⟨(Spec.fullyFaithful.preimage a).unop, by simp⟩
    have hb : ∃ g : A ⟶ A, Scheme.Spec.map g.op = b :=
      ⟨(Spec.fullyFaithful.preimage b).unop, by simp⟩
    rcases ha with ⟨ga, rfl⟩
    rcases hb with ⟨gb, rfl⟩
    congr 1
    apply congrArg Quiver.Hom.op
    ext x
    let ι : ℤ →+* ULift ℤ :=
      { toFun := ULift.up
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have heq : ga.hom.comp ι = gb.hom.comp ι := RingHom.ext_int _ _
    exact congrArg ULift.down (congrFun (congrArg DFunLike.coe heq) x.down)
  let u : (SSet.truncation 0).obj (SSet.stdSimplex.obj (SimplexCategory.mk 1)) ⟶
      (SSet.truncation 0).obj YT :=
    { app := fun k ↦ TypeCat.ofHom fun
          (α : (SSet.stdSimplex.obj (SimplexCategory.mk 1)).obj (Opposite.op k.unop.obj)) ↦
        if (SSet.stdSimplex.objEquiv α).toOrderHom 0 = 0 then y₁ else y₂
      naturality := by
        intro k₁ k₂ β
        ext α
        have hk₁ : k₁.unop.1.len = 0 := Nat.le_zero.mp k₁.unop.2
        have hβ : β.unop.1.toOrderHom 0 = 0 := by
          apply Fin.ext
          have := (β.unop.1.toOrderHom 0).isLt
          change (β.unop.1.toOrderHom 0).1 = 0
          omega
        have hcomp : (SSet.stdSimplex.objEquiv
              (((SSet.truncation 0).obj (SSet.stdSimplex.obj (SimplexCategory.mk 1))).map β α)).toOrderHom 0 =
            (SSet.stdSimplex.objEquiv α).toOrderHom 0 := by
          change (SSet.stdSimplex.objEquiv α).toOrderHom (β.unop.1.toOrderHom 0) = _
          rw [hβ]
        have hmap : YT.map β.unop.1.op = 𝟙 _ := by
          ext g
          simp [YT, H, S]
        change (if (SSet.stdSimplex.objEquiv
              (((SSet.truncation 0).obj (SSet.stdSimplex.obj (SimplexCategory.mk 1))).map β α)).toOrderHom 0 = 0
            then y₁ else y₂) =
          (YT.map β.unop.1.op) (if (SSet.stdSimplex.objEquiv α).toOrderHom 0 = 0 then y₁ else y₂)
        rw [hcomp, hmap]
        rfl }
  let x₂ : ((SSet.cosk 0).obj YT).obj (Opposite.op (SimplexCategory.mk 1)) :=
    SSet.yonedaEquiv (((SSet.coskAdj 0).homEquiv _ _) u)
  let x₃ : XT.obj (Opposite.op (SimplexCategory.mk 1)) := 𝟙 T
  have hcompat :
      (((SSet.cosk 0).map (Functor.whiskerRight (OMA.S_mo_151590.specMap f) H)).app
        (Opposite.op (SimplexCategory.mk 1))) x₂ =
      (((SSet.coskAdj 0).unit.app XT).app (Opposite.op (SimplexCategory.mk 1))) x₃ := by
    have : Subsingleton
        ((SSet.truncation 0).obj (SSet.stdSimplex.obj (SimplexCategory.mk 1)) ⟶
          (SSet.truncation 0).obj XT) := ⟨by
      intro a b
      ext k α
      exact (hXT_sub k.unop.1).elim _ _⟩
    have : Subsingleton (((SSet.cosk 0).obj XT).obj (Opposite.op (SimplexCategory.mk 1))) :=
      (SSet.yonedaEquiv.symm.trans ((SSet.coskAdj 0).homEquiv _ _).symm).subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨x₁, hx₁, _⟩ := hpb.2.2 x₂ x₃ hcompat
  let f₁ : SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ YT := SSet.yonedaEquiv.symm x₁
  have hf₁_eq : (SSet.truncation 0).map f₁ = u := by
    have h1 : SSet.yonedaEquiv (f₁ ≫ (SSet.coskAdj 0).unit.app YT) =
        SSet.yonedaEquiv (((SSet.coskAdj 0).homEquiv _ _) u) := by
      rw [SSet.yonedaEquiv_comp]
      change (((SSet.coskAdj 0).unit.app YT).app (Opposite.op (SimplexCategory.mk 1)))
          (SSet.yonedaEquiv f₁) = x₂
      rw [Equiv.apply_symm_apply]
      exact hx₁
    have h2 : f₁ ≫ (SSet.coskAdj 0).unit.app YT = ((SSet.coskAdj 0).homEquiv _ _) u :=
      SSet.yonedaEquiv.injective h1
    have hnat := (SSet.coskAdj 0).unit.naturality f₁
    dsimp at hnat
    rw [hnat, ← (SSet.coskAdj 0).homEquiv_unit] at h2
    exact ((SSet.coskAdj 0).homEquiv _ _).injective h2
  let k₀ : (SimplexCategory.Truncated 0)ᵒᵖ := Opposite.op ⟨SimplexCategory.mk 0, le_rfl⟩
  have hev : ∀ (α : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1),
      x₁ = if α.toOrderHom 0 = 0 then y₁ else y₂ := by
    intro α
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hf₁_eq k₀)
      (SSet.stdSimplex.objEquiv.symm α)
    have hmap : YT.map α.op = 𝟙 _ := by
      ext g
      simp [YT, H, S]
    have h2 : ((SSet.truncation 0).map f₁).app k₀ (SSet.stdSimplex.objEquiv.symm α) = x₁ := by
      change YT.map α.op x₁ = x₁
      rw [hmap]
      rfl
    have h1' : ((SSet.truncation 0).map f₁).app k₀ (SSet.stdSimplex.objEquiv.symm α) =
        if (SSet.stdSimplex.objEquiv _).toOrderHom 0 = 0 then y₁ else y₂ := h1
    rw [Equiv.apply_symm_apply] at h1'
    exact h2.symm.trans h1'
  have hev0 := hev (SimplexCategory.δ (0 : Fin 2))
  have hev1 := hev (SimplexCategory.δ (1 : Fin 2))
  have h0 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 ≠ 0 := by decide
  have h1 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 := by decide
  rw [if_neg h0] at hev0
  rw [if_pos h1] at hev1
  exact hy₁₂ (hev1.symm.trans hev0)
