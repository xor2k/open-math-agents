import OMAStatements.S_mo_234519
import Mathlib

namespace OMA.Sol234519

def gP : Equiv.Perm (Fin 6) := ⟨![5, 4, 3, 2, 1, 0], ![5, 4, 3, 2, 1, 0], by decide, by decide⟩
def gQ : Equiv.Perm (Fin 6) := ⟨![3, 5, 1, 0, 2, 4], ![3, 2, 4, 0, 5, 1], by decide, by decide⟩

noncomputable def Φ : Equiv.Perm (Fin 6) →* Module.End ℚ (Fin 6 → ℚ) where
  toFun g := LinearMap.funLeft ℚ ℚ (⇑g⁻¹)
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp [LinearMap.funLeft, mul_inv_rev]

lemma Φ_inv (g : Equiv.Perm (Fin 6)) (v : Fin 6 → ℚ) (i : Fin 6) : (Φ g⁻¹) v i = v (g i) := by
  simp [Φ, LinearMap.funLeft]
  rfl

def v0 : Fin 6 → ℚ := ![-10, -6, -2, 10, 6, 2]

theorem main_aux : ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (f : FreeGroup Bool →* G), Function.Surjective f ∧
    ¬ ∃ h : MonoidAlgebra ℚ G,
      (MonoidAlgebra.single (f (FreeGroup.of true)) 5 +
        MonoidAlgebra.single (f (FreeGroup.of false)) 6 +
        MonoidAlgebra.single 1 7) * h = 1 := by
  let lf : FreeGroup Bool →* Equiv.Perm (Fin 6) :=
    FreeGroup.lift (fun b : Bool => if b then gP⁻¹ else gQ⁻¹)
  refine ⟨lf.range, inferInstance, inferInstance, lf.rangeRestrict,
    lf.rangeRestrict_surjective, ?_⟩
  rintro ⟨h, hh⟩
  let ψ : lf.range →* Module.End ℚ (Fin 6 → ℚ) := Φ.comp lf.range.subtype
  let Ψ := MonoidAlgebra.lift ℚ (Module.End ℚ (Fin 6 → ℚ)) lf.range ψ
  have hΨ : ∀ (g : lf.range) (r : ℚ), Ψ (MonoidAlgebra.single g r) = r • ψ g :=
    fun g r => MonoidAlgebra.lift_single _ _ _
  have h1 := congrArg Ψ hh
  rw [map_mul, map_one] at h1
  have hs : (Ψ (MonoidAlgebra.single (lf.rangeRestrict (FreeGroup.of true)) (5 : ℚ) +
        MonoidAlgebra.single (lf.rangeRestrict (FreeGroup.of false)) (6 : ℚ) +
        MonoidAlgebra.single (1 : lf.range) (7 : ℚ))) v0 = 0 := by
    simp only [map_add, hΨ, LinearMap.add_apply, LinearMap.smul_apply]
    have e1 : ψ (lf.rangeRestrict (FreeGroup.of true)) = Φ gP⁻¹ := by simp [ψ, lf]
    have e2 : ψ (lf.rangeRestrict (FreeGroup.of false)) = Φ gQ⁻¹ := by simp [ψ, lf]
    rw [e1, e2, map_one]
    funext i
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Φ_inv, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    fin_cases i <;> simp [v0, gP, gQ] <;> norm_num
  have hsurj : Function.Surjective (Ψ (MonoidAlgebra.single (lf.rangeRestrict (FreeGroup.of true)) (5 : ℚ) +
        MonoidAlgebra.single (lf.rangeRestrict (FreeGroup.of false)) (6 : ℚ) +
        MonoidAlgebra.single (1 : lf.range) (7 : ℚ))) := by
    intro w
    refine ⟨Ψ h w, ?_⟩
    have := congrArg (fun T => T w) h1
    simpa using this
  have hinj := LinearMap.injective_iff_surjective.mpr hsurj
  have h0 : v0 = 0 := hinj (by rw [hs, map_zero])
  have := congrFun h0 0
  simp [v0] at this

end OMA.Sol234519

theorem OMA.solution : type_of% @OMA.S_mo_234519.main := OMA.Sol234519.main_aux
