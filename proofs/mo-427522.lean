import OMAStatements.S_mo_427522

/-!
Inversion on conjugacy classes realizes the complex conjugation case of Benjamin Steinberg's
Galois symmetry on MathOverflow 427522. The semidirect product of order 21 supplies a
counterexample to the converse of the centralizer criterion.
-/

open CategoryTheory OMA.S_mo_427522 Representation

namespace OMA.Mo427522

section Inversion

variable {G : Type} [Group G]

private theorem isConj_inv {g h : G} (hgh : IsConj g h) : IsConj g⁻¹ h⁻¹ := by
  obtain ⟨x, rfl⟩ := isConj_iff.mp hgh
  exact isConj_iff.mpr ⟨x, conj_inv.symm⟩

private def invertClasses : Equiv.Perm (ConjClasses G) :=
  Function.Involutive.toPerm
    (Quotient.map' Inv.inv fun _ _ h => isConj_inv h)
    (ConjClasses.forall_isConj.mpr fun g => congrArg ConjClasses.mk (inv_inv g))

private theorem invertClasses_mk (g : G) :
    invertClasses (ConjClasses.mk g) = ConjClasses.mk g⁻¹ := rfl

private theorem simple_dual (V : FDRep ℂ G) [Simple V] :
    Simple (FDRep.of (dual V.ρ)) := by
  let F : FDRep ℂ G ⥤ ModuleCat ℂ :=
    Action.forget (FGModuleCat ℂ) G ⋙ forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)
  have dual_id_nonzero : 𝟙 (FDRep.of (dual V.ρ)) ≠ 0 := by
    intro hz
    apply id_nonzero V
    apply ConcreteCategory.hom_ext
    intro v
    change v = 0
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro φ
    have hφ := ConcreteCategory.congr_hom hz φ
    change φ = 0 at hφ
    simp [hφ]
  constructor
  intro Y f _
  constructor
  · intro _ hf
    exact dual_id_nonzero (by simpa [hf] using (asIso f).inv_hom_id.symm)
  · intro hf
    -- Transposing an equivariant pairing Y × V → ℂ gives an equivariant map V → Y*.
    let pairing : Y →ₗ[ℂ] Module.Dual ℂ V := f.hom.hom.hom
    let transpose : V ⟶ FDRep.of (dual Y.ρ) :=
      ⟨ConcreteCategory.ofHom pairing.flip, fun g => by
        ext v y
        change pairing y (V.ρ g v) = pairing (Y.ρ g⁻¹ y) v
        have hc := ConcreteCategory.congr_hom (f.comm g⁻¹) y
        change pairing (Y.ρ g⁻¹ y) = dual V.ρ g⁻¹ (pairing y) at hc
        rw [dual_apply, inv_inv] at hc
        exact (LinearMap.congr_fun hc v).symm⟩
    have ht : transpose ≠ 0 := by
      intro ht
      apply hf
      apply ConcreteCategory.hom_ext
      intro y
      apply LinearMap.ext
      intro v
      have hh := ConcreteCategory.congr_hom ht v
      change pairing.flip v = 0 at hh
      exact LinearMap.congr_fun hh y
    have : Mono transpose := mono_of_nonzero_from_simple ht
    have : Mono (F.map transpose) := by dsimp [F]; infer_instance
    have hinj : Function.Injective pairing.flip :=
      (ModuleCat.mono_iff_injective (F.map transpose)).mp inferInstance
    have : Epi (F.map f) :=
      (ModuleCat.epi_iff_surjective _).mpr (LinearMap.flip_injective_iff₂.mp hinj)
    have : Epi f := Functor.epi_of_epi_map F this
    exact isIso_of_mono_of_epi f

private def invertCharacter (χ : IrrChar G) : IrrChar G :=
  ⟨fun g => (χ : G → ℂ) g⁻¹, by
    obtain ⟨V, hV, hχ⟩ := χ.property
    rw [← hχ]
    exact ⟨FDRep.of (dual V.ρ), simple_dual V, funext (FDRep.char_dual V)⟩⟩

private theorem inversion_symmetry : IsTableSymmetry G invertClasses := by
  refine ⟨Function.Involutive.toPerm invertCharacter (fun χ => ?_), ?_⟩
  · apply Subtype.ext
    funext g
    exact congrArg (χ : G → ℂ) (inv_inv g)
  · intro χ g h hgh
    rw [invertClasses_mk] at hgh
    obtain ⟨x, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hgh)
    obtain ⟨V, _, hV⟩ := χ.property
    change (χ : G → ℂ) (x * g⁻¹ * x⁻¹)⁻¹ = (χ : G → ℂ) g
    rw [← hV, conj_inv, inv_inv, FDRep.char_conj]

private theorem inversion_centralizers (g h : G)
    (hgh : invertClasses (ConjClasses.mk g) = ConjClasses.mk h) :
    Nonempty (Subgroup.centralizer {g} ≃* Subgroup.centralizer {h}) := by
  rw [invertClasses_mk] at hgh
  obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hgh)
  let e : MulAut G := MulAut.conj x
  have he : e g⁻¹ = h := hx
  have heq : (Subgroup.centralizer {g}).map e.toMonoidHom = Subgroup.centralizer {h} := by
    ext z
    rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
      Subgroup.mem_centralizer_singleton_iff, ← he]
    change Commute (e.symm z) g ↔ Commute z (e g⁻¹)
    rw [← Commute.inv_right_iff (a := e.symm z) (b := g)]
    constructor
    · intro hz
      simpa only [e.apply_symm_apply] using hz.map e
    · intro hz
      simpa only [e.symm_apply_apply] using hz.map e.symm
  exact ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr heq)⟩

end Inversion

private def unitTwo : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

private theorem unitTwo_pow_add : ∀ i j : ZMod 3,
    unitTwo ^ (i + j).val = unitTwo ^ i.val * unitTwo ^ j.val := by decide

private def doublingAction : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) where
  toFun j := (AddAut.mulLeft (unitTwo ^ j.toAdd.val)).toMultiplicative
  map_one' := by
    ext x
    change ((unitTwo ^ (0 : ZMod 3).val : (ZMod 7)ˣ) : ZMod 7) * x.toAdd = x.toAdd
    simp
  map_mul' i j := by
    ext x
    change ((unitTwo ^ (i.toAdd + j.toAdd).val : (ZMod 7)ˣ) : ZMod 7) * x.toAdd =
      (unitTwo ^ i.toAdd.val : (ZMod 7)ˣ) * ((unitTwo ^ j.toAdd.val : (ZMod 7)ˣ) * x.toAdd)
    rw [unitTwo_pow_add, Units.val_mul, mul_assoc]

private abbrev FrobeniusGroup :=
  Multiplicative (ZMod 7) ⋊[doublingAction] Multiplicative (ZMod 3)

private instance : Finite FrobeniusGroup :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

private theorem left_mul (x y : FrobeniusGroup) :
    (x * y).left.toAdd = x.left.toAdd + (2 : ZMod 7) ^ x.right.toAdd.val * y.left.toAdd := by
  change _ + ((unitTwo ^ x.right.toAdd.val : (ZMod 7)ˣ) : ZMod 7) * _ = _
  rw [Units.val_pow_eq_pow_val]
  rfl

private theorem inversion_not_induced (α : MulAut FrobeniusGroup)
    (hα : ∀ g, invertClasses (ConjClasses.mk g) = ConjClasses.mk (α g)) : False := by
  let a : FrobeniusGroup := ⟨Multiplicative.ofAdd 1, 1⟩
  let b : FrobeniusGroup := ⟨1, Multiplicative.ofAdd 1⟩
  -- The projection to the cyclic factor is constant on conjugacy classes.
  have projection (g : FrobeniusGroup) : (α g).right = g⁻¹.right := by
    have hc : IsConj g⁻¹ (α g) := ConjClasses.mk_eq_mk_iff_isConj.mp (hα g)
    exact (isConj_iff_eq.mp (SemidirectProduct.rightHom.map_isConj hc)).symm
  have ha : (α a).right = 1 := by simpa [a] using projection a
  have hb : (α b).right = Multiplicative.ofAdd (2 : ZMod 3) := projection b
  have ha_ne : (α a).left.toAdd ≠ 0 := by
    intro hz
    have h : α a = 1 := SemidirectProduct.ext hz ha
    have ha1 : a ≠ 1 := by
      dsimp only [a]
      decide
    exact ha1 (α.injective (h.trans (map_one α).symm))
  have hrel : b * a = (a * a) * b := by
    dsimp only [a, b]
    decide
  -- Since α(b) projects to 2, the relation forces four times the first coordinate
  -- of α(a) to equal twice that coordinate.
  have h := congrArg (fun x : FrobeniusGroup => x.left.toAdd) (congrArg α hrel)
  simp only [map_mul, left_mul, SemidirectProduct.mul_right, ha, hb, mul_one] at h
  change (α b).left.toAdd + 4 * (α a).left.toAdd =
    (α a).left.toAdd + 1 * (α a).left.toAdd + 1 * (α b).left.toAdd at h
  have hz : (2 : ZMod 7) * (α a).left.toAdd = 0 := by linear_combination h
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ha_ne ((mul_eq_zero.mp hz).resolve_left unitTwo.ne_zero)

end OMA.Mo427522

open OMA.Mo427522

theorem OMA.solution : type_of% @OMA.S_mo_427522.main := by
  intro h
  obtain ⟨α, hα⟩ := h FrobeniusGroup invertClasses inversion_symmetry inversion_centralizers
  exact inversion_not_induced α hα
