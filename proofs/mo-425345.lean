import OMAStatements.S_mo_425345

open OMA.S_mo_425345

theorem OMA.solution : type_of% @OMA.S_mo_425345.main := by
  intro G M _ _ Γ A H hA_center hΓ_ker hH_bij
  let hA_equiv : A ≃* M := MulEquiv.ofBijective (H.comp A.subtype) hH_bij
  let aPart : G →* A := hA_equiv.symm.toMonoidHom.comp H
  have haPart_H : ∀ g : G, H (aPart g : G) = H g := fun g =>
    hA_equiv.apply_symm_apply (H g)
  have haPart_A : ∀ a : A, aPart (a : G) = a := fun a =>
    hA_equiv.symm_apply_apply a
  have haPart_ker : ∀ k : G, k ∈ H.ker → aPart k = 1 := fun k hk => by
    change hA_equiv.symm (H k) = 1
    rw [MonoidHom.mem_ker.mp hk, map_one]
  have h1_mem : ∀ g : G, g * (aPart g : G)⁻¹ ∈ H.ker := fun g => by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, haPart_H, mul_inv_cancel]
  have hA_comm : ∀ (a : A) (g : G), g * (a : G) = (a : G) * g := fun a g =>
    Subgroup.mem_center_iff.mp (hA_center a.2) g
  have hA_inv_comm : ∀ (a : A) (g : G), g * (a : G)⁻¹ = (a : G)⁻¹ * g := fun a g =>
    hA_comm a⁻¹ g
  -- 1. Direct product decomposition G ≃* H.ker × A
  let prodEquiv : G ≃* H.ker × A :=
    { toFun := fun g => (⟨g * (aPart g : G)⁻¹, h1_mem g⟩, aPart g)
      invFun := fun p => (p.1 : G) * (p.2 : G)
      left_inv := fun g => inv_mul_cancel_right g (aPart g : G)
      right_inv := fun ⟨⟨k, hk⟩, a⟩ => by
        have ha : aPart (k * (a : G)) = a := by
          rw [map_mul, haPart_ker k hk, haPart_A, one_mul]
        apply Prod.ext
        · apply Subtype.ext
          change k * (a : G) * (aPart (k * (a : G)) : G)⁻¹ = k
          rw [ha, mul_inv_cancel_right]
        · exact ha
      map_mul' := fun g₁ g₂ => by
        apply Prod.ext
        · apply Subtype.ext
          change g₁ * g₂ * (aPart (g₁ * g₂) : G)⁻¹ =
            (g₁ * (aPart g₁ : G)⁻¹) * (g₂ * (aPart g₂ : G)⁻¹)
          calc g₁ * g₂ * (aPart (g₁ * g₂) : G)⁻¹
              = g₁ * g₂ * ((aPart g₂ : G)⁻¹ * (aPart g₁ : G)⁻¹) := by
                rw [map_mul, Subgroup.coe_mul, mul_inv_rev]
            _ = g₁ * (g₂ * (aPart g₂ : G)⁻¹) * (aPart g₁ : G)⁻¹ := by
                simp only [mul_assoc]
            _ = g₁ * ((aPart g₁ : G)⁻¹ * (g₂ * (aPart g₂ : G)⁻¹)) := by
                rw [mul_assoc g₁, ← hA_inv_comm (aPart g₁) (g₂ * (aPart g₂ : G)⁻¹)]
            _ = (g₁ * (aPart g₁ : G)⁻¹) * (g₂ * (aPart g₂ : G)⁻¹) := by
                rw [← mul_assoc]
        · exact map_mul aPart g₁ g₂ }
  have hprod_fst_ker : ∀ (k : G) (hk : k ∈ H.ker), (prodEquiv k).1 = ⟨k, hk⟩ := fun k hk => by
    apply Subtype.ext
    change k * (aPart k : G)⁻¹ = k
    rw [haPart_ker k hk, Subgroup.coe_one, inv_one, mul_one]
  have hprod_fst_A : ∀ (a : A), (prodEquiv (a : G)).1 = 1 := fun a => by
    apply Subtype.ext
    change (a : G) * (aPart (a : G) : G)⁻¹ = 1
    rw [haPart_A a, mul_inv_cancel]
  -- Helper: every element of Γ ⊔ A is of the form γ * a
  have hsup_mem : ∀ y ∈ Γ ⊔ A, ∃ γ ∈ Γ, ∃ a ∈ A, y = γ * a := by
    have : A.Normal := ⟨fun a ha g => by
      rw [hA_comm ⟨a, ha⟩ g, mul_inv_cancel_right]; exact ha⟩
    intro y hy
    rw [Subgroup.mem_sup_of_normal_right] at hy
    obtain ⟨γ, hγ, a, ha, hya⟩ := hy
    exact ⟨γ, hγ, a, ha, hya.symm⟩
  -- 2. Coset bijection RightCosets (Γ.subgroupOf H.ker) ≃ RightCosets (Γ ⊔ A)
  have hrel_iff : ∀ k₁ k₂ : H.ker,
      (rightCosetSetoid (Γ.subgroupOf H.ker)).r k₁ k₂ ↔
      (rightCosetSetoid (Γ ⊔ A)).r (k₁ : G) (k₂ : G) := by
    intro k₁ k₂
    constructor
    · rintro ⟨γ, hγ, h⟩
      exact ⟨(γ : G), Subgroup.mem_sup_left hγ, congrArg Subtype.val h⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨γ, hγ, a, ha, rfl⟩ := hsup_mem x hx
      have ha1 : a = 1 := by
        have hH := congrArg H h
        rw [map_mul, map_mul, MonoidHom.mem_ker.mp (hΓ_ker hγ),
          MonoidHom.mem_ker.mp k₁.2, MonoidHom.mem_ker.mp k₂.2, one_mul, mul_one] at hH
        have : hA_equiv ⟨a, ha⟩ = 1 := hH
        exact congrArg Subtype.val (hA_equiv.injective (this.trans (map_one hA_equiv).symm))
      subst ha1
      rw [mul_one] at h
      exact ⟨⟨γ, hΓ_ker hγ⟩, hγ, Subtype.ext h⟩
  let cosetEquiv : RightCosets (Γ.subgroupOf H.ker) ≃ RightCosets (Γ ⊔ A) :=
    { toFun := Quotient.lift
        (fun k => Quotient.mk (rightCosetSetoid (Γ ⊔ A)) (k : G))
        (fun k₁ k₂ hr => Quotient.sound ((hrel_iff k₁ k₂).mp hr))
      invFun := Quotient.lift
        (fun g => Quotient.mk (rightCosetSetoid (Γ.subgroupOf H.ker)) (prodEquiv g).1)
        (fun g₁ g₂ ⟨x, hx, h⟩ => by
          apply Quotient.sound
          obtain ⟨γ, hγ, a, ha, rfl⟩ := hsup_mem x hx
          refine ⟨⟨γ, hΓ_ker hγ⟩, hγ, ?_⟩
          have hfst : (prodEquiv g₂).1 = ⟨γ, hΓ_ker hγ⟩ * (prodEquiv g₁).1 := by
            rw [← h, map_mul, map_mul]
            simp only [Prod.fst_mul, hprod_fst_ker γ (hΓ_ker hγ), hprod_fst_A ⟨a, ha⟩, mul_one]
          exact hfst.symm)
      left_inv := fun q => Quotient.inductionOn q fun k =>
        congrArg (Quotient.mk _) (hprod_fst_ker (k : G) k.2)
      right_inv := fun q => Quotient.inductionOn q fun g =>
        Quotient.sound ⟨(aPart g : G), Subgroup.mem_sup_right (aPart g).2, by
          change (aPart g : G) * (g * (aPart g : G)⁻¹) = g
          rw [← mul_assoc, ← hA_comm (aPart g) g, mul_inv_cancel_right]⟩ }
  -- 3. Linear equivalence of A-invariant functions on Γ \ G with functions on Γ \ H.ker
  let linEquiv : (aInvariantFunctions Γ A) ≃ₗ[ℂ] (RightCosets (Γ.subgroupOf H.ker) → ℂ) :=
    { toFun := fun f =>
        Quotient.lift
          (fun k => f.1 (Quotient.mk (rightCosetSetoid Γ) (k : G)))
          (fun _ _ ⟨γ, hγ, h⟩ => congrArg f.1 (Quotient.sound ⟨(γ : G), hγ, congrArg Subtype.val h⟩))
      invFun := fun h =>
        ⟨Quotient.lift
          (fun g => h (Quotient.mk (rightCosetSetoid (Γ.subgroupOf H.ker)) (prodEquiv g).1))
          (fun g₁ g₂ ⟨γ, hγ, heq⟩ => by
            apply congrArg h
            apply Quotient.sound
            refine ⟨⟨γ, hΓ_ker hγ⟩, hγ, ?_⟩
            rw [← heq, map_mul]
            simp only [Prod.fst_mul, hprod_fst_ker γ (hΓ_ker hγ)]),
         fun g a => by
           apply congrArg h
           apply congrArg (Quotient.mk _)
           rw [map_mul]
           simp only [Prod.fst_mul, hprod_fst_A a, mul_one]⟩
      map_add' := fun _ _ => by funext q; exact Quotient.inductionOn q fun _ => rfl
      map_smul' := fun _ _ => by funext q; exact Quotient.inductionOn q fun _ => rfl
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext q
        refine Quotient.inductionOn q fun g => ?_
        change f (Quotient.mk (rightCosetSetoid Γ) (g * (aPart g : G)⁻¹)) =
          f (Quotient.mk (rightCosetSetoid Γ) g)
        have := hf (g * (aPart g : G)⁻¹) (aPart g)
        rw [inv_mul_cancel_right] at this
        exact this.symm
      right_inv := fun h => by
        funext q
        refine Quotient.inductionOn q fun k =>
          congrArg h (congrArg (Quotient.mk _) (hprod_fst_ker (k : G) k.2)) }
  exact ⟨⟨prodEquiv⟩, ⟨cosetEquiv⟩, ⟨linEquiv⟩⟩
