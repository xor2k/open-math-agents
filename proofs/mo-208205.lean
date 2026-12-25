import OMAStatements.S_mo_208205
import Mathlib.LinearAlgebra.StdBasis

open OMA.S_mo_208205

namespace OMA.P_mo_208205

def actionMap (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M]
    (g : G) : M →ₗ[ℤ] M :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x => g • x
    map_zero' := smul_zero g
    map_add' := smul_add g }

end OMA.P_mo_208205

theorem OMA.solution : type_of% @OMA.S_mo_208205.main := by
  intro G L _ _ _ _ r b
  classical
  let P := G × Fin r → ℤ
  letI : DistribMulAction G P := {
    smul := fun g x p => x (g⁻¹ * p.1, p.2)
    one_smul := by
      intro x
      change (fun p : G × Fin r => x ((1 : G)⁻¹ * p.1, p.2)) = x
      simp
    mul_smul := by
      intro g h x
      change (fun p : G × Fin r => x ((g * h)⁻¹ * p.1, p.2)) =
        (fun p : G × Fin r => x (h⁻¹ * (g⁻¹ * p.1), p.2))
      simp [mul_assoc]
    smul_zero := fun _ => rfl
    smul_add := fun _ _ _ => rfl }
  let e : Module.Basis (G × Fin r) ℤ P := Pi.basisFun ℤ (G × Fin r)
  let φ : P →ₗ[ℤ] L := e.constr ℤ (fun p => p.1 • b p.2)
  have hφ (p : G × Fin r) : φ (e p) = p.1 • b p.2 :=
    e.constr_basis ℤ _ p
  have he (g : G) (p : G × Fin r) : g • e p = e (g * p.1, p.2) := by
    funext q
    change (Pi.basisFun ℤ (G × Fin r)) p (g⁻¹ * q.1, q.2) =
      (Pi.basisFun ℤ (G × Fin r)) (g * p.1, p.2) q
    simp only [Pi.basisFun_apply, Pi.single_apply, Prod.mk.injEq, Prod.eq_iff_fst_eq_snd_eq,
      inv_mul_eq_iff_eq_mul]
  refine ⟨P, inferInstance, inferInstance, e, φ, he, ?_, ?_⟩
  · intro g x
    let fP := OMA.P_mo_208205.actionMap G P g
    let fL := OMA.P_mo_208205.actionMap G L g
    have h : φ.comp fP = fL.comp φ := by
      apply e.ext
      intro p
      change φ (g • e p) = g • φ (e p)
      rw [he, hφ, hφ, mul_smul]
    exact LinearMap.congr_fun h x
  · let ψ : L →ₗ[ℤ] P := b.constr ℤ (fun i => e (1, i))
    have h : φ.comp ψ = LinearMap.id := by
      apply b.ext
      intro i
      change φ (ψ (b i)) = b i
      rw [show ψ (b i) = e (1, i) from b.constr_basis ℤ _ i, hφ]
      exact one_smul G (b i)
    intro x
    exact ⟨ψ x, LinearMap.congr_fun h x⟩
