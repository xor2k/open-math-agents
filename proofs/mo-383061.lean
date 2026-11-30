import OMAStatements.S_mo_383061
import Mathlib

namespace OMA.H383

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

instance alg : Algebra (ZMod 4) (ZMod 2) := ZMod.algebra' (ZMod 2) 2 ⟨2, rfl⟩

abbrev R4 := ZMod 4

noncomputable abbrev AA : ModuleCat.{0} R4 := ModuleCat.of R4 (ZMod 2)

noncomputable instance mon : MonObj AA :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R4 (ZMod 2))

def pl : ZMod 2 →ₗ[R4] R4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_add' := by decide
  map_smul' := by decide

lemma tm_zero (z : R4) (y : ZMod 2) (h : 2 * z = 0) : (z ⊗ₜ[R4] y : TensorProduct R4 R4 (ZMod 2)) = 0 := by
  have hc : ∀ z : R4, 2 * z = 0 → ∀ y : ZMod 2, z • y = 0 := by decide
  rw [show z = z • (1 : R4) by simp, TensorProduct.smul_tmul, hc z h y, TensorProduct.tmul_zero]

lemma counit_zero (e : AA ⟶ 𝟙_ (ModuleCat.{0} R4)) : (e ▷ AA) = 0 := by
  ext : 1
  apply TensorProduct.ext'
  intro x y
  have h2 : (2 : R4) * e.hom x = 0 := by
    rw [← smul_eq_mul, ← map_smul]
    have : (2 : R4) • x = 0 := by
      revert x; decide
    rw [this, map_zero]
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply]
  have := tm_zero (e.hom x) y h2
  erw [this]
  simp

lemma no_comon (d : ComonObj AA) : False := by
  have h := d.counit_comul
  rw [counit_zero, Limits.comp_zero] at h
  have h2 := congrArg (fun f => (f ≫ (λ_ AA).hom).hom (1 : ZMod 2)) h
  simp at h2

lemma comm : (β_ AA AA).hom ≫ MonObj.mul = (MonObj.mul : AA ⊗ AA ⟶ AA) := by
  ext : 1
  apply TensorProduct.ext'
  intro x y
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
  show y * x = x * y
  exact mul_comm y x

noncomputable def pp : AA ⟶ 𝟙_ (ModuleCat.{0} R4) := ModuleCat.ofHom pl

lemma iso : IsIso (MonoidalClosed.curry (MonObj.mul ≫ pp)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have key : ∀ (y : AA) (x : ZMod 2),
      (((ConcreteCategory.hom (MonoidalClosed.curry (MonObj.mul ≫ pp))) y).hom x : R4) = pl (x * y) :=
    fun y x => rfl
  constructor
  · intro y1 y2 h
    have h1 := congrArg (fun f : AA ⟶ 𝟙_ (ModuleCat.{0} R4) => (f.hom (1 : ZMod 2) : R4)) h
    simp only [key] at h1
    have hd : ∀ y1 y2 : ZMod 2, pl (1 * y1) = pl (1 * y2) → y1 = y2 := by decide
    exact hd _ _ h1
  · intro g
    have h2 : (2 : R4) * g.hom (1 : ZMod 2) = 0 := by
      rw [← smul_eq_mul, ← map_smul]
      have : (2 : R4) • (1 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    have hz : ∀ z : R4, 2 * z = 0 → z = 0 ∨ z = 2 := by decide
    have hg0 : (g.hom (0 : ZMod 2) : R4) = 0 := map_zero _
    rcases hz _ h2 with h | h
    · refine ⟨0, ?_⟩
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      rw [key]
      fin_cases x
      · exact hg0.symm
      · exact h.symm
    · refine ⟨1, ?_⟩
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      rw [key]
      fin_cases x
      · exact hg0.symm
      · exact h.symm

end OMA.H383

theorem OMA.solution : type_of% @OMA.S_mo_383061.main := by
  intro h
  obtain ⟨d, -⟩ := h (ModuleCat.{0} OMA.H383.R4) OMA.H383.AA OMA.H383.mon OMA.H383.pp
    OMA.H383.comm OMA.H383.iso
  exact OMA.H383.no_comon d
