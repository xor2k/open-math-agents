import OMAStatements.S_mo_296183
import Mathlib

open AlgebraicGeometry CategoryTheory

namespace OMA_Helpers

universe u

theorem hsum {R : Type u} [CommRing R] {b : ℕ} (w : Fin b → R) :
    w = ∑ i, w i • (Pi.single i 1 : Fin b → R) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem alg {R : Type u} [CommRing R] [IsNoetherianRing R] (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.IsReflexive R M] :
    ∃ (n m : ℕ) (A : Matrix (Fin m) (Fin n) R),
      Nonempty (M ≃ₗ[R] LinearMap.ker (Matrix.toLin' A)) := by
  obtain ⟨b, π, hπ⟩ := Module.Finite.exists_fin' R (Module.Dual R M)
  obtain ⟨a, f, hf⟩ := Module.Finite.exists_fin' R (LinearMap.ker π)
  let ψ : (Fin a → R) →ₗ[R] (Fin b → R) := (LinearMap.ker π).subtype ∘ₗ f
  have hψ : LinearMap.range ψ = LinearMap.ker π := by
    simp only [ψ, LinearMap.range_comp, LinearMap.range_eq_top.mpr hf, Submodule.map_top,
      Submodule.range_subtype]
  let A : Matrix (Fin a) (Fin b) R := fun k i => ψ (Pi.single k 1) i
  let Φ : M →ₗ[R] (Fin b → R) :=
    { toFun := fun m i => π (Pi.single i 1) m
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro r x; ext i; simp }
  have key : ∀ (w : Fin b → R) (m : M), π w m = w ⬝ᵥ Φ m := by
    intro w m
    conv_lhs => rw [hsum w]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    apply (Module.bijective_dual_eval R M).1
    rw [map_zero]
    ext g
    obtain ⟨w, rfl⟩ := hπ g
    simp [key, hm]
  have hrange : LinearMap.range Φ = LinearMap.ker (Matrix.toLin' A) := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      rw [LinearMap.mem_ker]
      ext k
      have h1 : ψ (Pi.single k 1) ∈ LinearMap.ker π := hψ ▸ LinearMap.mem_range_self _ _
      rw [LinearMap.mem_ker] at h1
      have := key (ψ (Pi.single k 1)) m
      rw [h1] at this
      simp only [Matrix.toLin'_apply, Matrix.mulVec, Pi.zero_apply]
      exact this.symm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      let ℓ : (Fin b → R) →ₗ[R] R :=
        { toFun := fun w => w ⬝ᵥ v
          map_add' := fun x y => add_dotProduct x y v
          map_smul' := fun r x => by simp [smul_dotProduct] }
      have hℓ : LinearMap.ker π ≤ LinearMap.ker ℓ := by
        rw [← hψ]
        rintro _ ⟨u, rfl⟩
        rw [LinearMap.mem_ker]
        conv_lhs => rw [hsum u]
        simp only [map_sum, map_smul]
        apply Finset.sum_eq_zero
        intro k _
        have := congrFun hv k
        simp only [Matrix.toLin'_apply, Matrix.mulVec, Pi.zero_apply] at this
        have h3 : ℓ (ψ (Pi.single k 1)) = 0 := this
        rw [h3, smul_zero]
      let g : Module.Dual R (Module.Dual R M) :=
        (LinearMap.ker π).liftQ ℓ hℓ ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
      obtain ⟨m, hm⟩ := (Module.bijective_dual_eval R M).2 g
      refine ⟨m, ?_⟩
      ext i
      have h2 : g (π (Pi.single i 1)) = ℓ (Pi.single i 1) := by
        simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe]
        have : (π.quotKerEquivOfSurjective hπ).symm (π (Pi.single i 1)) =
            Submodule.Quotient.mk (Pi.single i 1) := by
          rw [LinearEquiv.symm_apply_eq]; rfl
        rw [this, Submodule.liftQ_apply]
      rw [← hm] at h2
      simpa [Φ, ℓ] using h2
  exact ⟨b, a, A, ⟨(LinearEquiv.ofInjective Φ hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_296183.main := by
  intro k _ R _ j _ F _ _ _
  obtain ⟨n, m, A, ⟨e⟩⟩ :=
    OMA_Helpers.alg (R := R) (OMA.S_mo_296183.affineSections (F.restrict j))
  refine ⟨n, m, A, ⟨?_⟩⟩
  have : (F.restrict j).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor j F
  exact (asIso (F.restrict j).fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso e.toModuleIso
