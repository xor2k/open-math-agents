import OMAStatements.S_mo_354488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354488.main := by
  intro K _ _ V U W _ _ _ _ _ _ _ _ D E pull push a b t s attached hV hW hD hpp hpp' hE hD' hab hta hsb hmod
  let φ : W →ₗ[K] V ⧸ D := D.mkQ ∘ₗ LinearMap.fst K V U ∘ₗ pull
  have hφ : ∀ w, φ w = D.mkQ (pull w).1 := fun w => rfl
  have hker : E = LinearMap.ker φ := by
    ext w
    rw [LinearMap.mem_ker, hφ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨hE w, fun h => ?_⟩
    have h2 := hD' (pull w) h
    rw [hpp] at h2
    have := E.smul_mem (1/2 : K) h2
    rwa [smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero), one_smul] at this
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨v, rfl⟩ := D.mkQ_surjective x
    refine ⟨(1/2 : K) • push (v, 0), ?_⟩
    rw [hφ, map_smul, hpp', smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero), one_smul]
  let i : (W ⧸ E) ≃ₗ[K] (V ⧸ D) :=
    (Submodule.quotEquivOfEq E (LinearMap.ker φ) hker).trans (φ.quotKerEquivOfSurjective hsurj)
  have hi : ∀ w, i (E.mkQ w) = D.mkQ (pull w).1 := fun w => rfl
  have hieq : ∀ g x, i (s g x) = t g (i x) := by
    intro g x
    obtain ⟨w, rfl⟩ := E.mkQ_surjective x
    rw [hsb, hi, hi, hab, hta]
  have hq : Module.finrank K (V ⧸ D) = 2 := by
    have := Submodule.finrank_quotient_add_finrank D
    omega
  have hEr : Module.finrank K E = 20 := by
    have := Submodule.finrank_quotient_add_finrank E
    rw [i.finrank_eq] at this
    omega
  refine ⟨hEr, hq, ⟨i, hi, hieq⟩, ?_⟩
  obtain ⟨N, f, ρ, hN, hf, ha, e, he⟩ := hmod hEr
  refine ⟨N, f, ρ, hN, hf, ha, e.trans i, fun g x => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [he, hieq]
