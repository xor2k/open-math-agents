import OMAStatements.S_mo_372201
import Mathlib

open OMA.S_mo_372201

theorem OMA.solution : type_of% @OMA.S_mo_372201.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Conjugation action on Hom(Gamma, G) and conjugacy-class invariance
    intro Γ G _ _ g1 g2 ρ γ
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp [conjHom]
    · ext x; simp [conjHom, mul_assoc]
    · rw [isConj_iff]; exact ⟨g1, rfl⟩
  · -- (2) Trace character invariance under GL_n(C) conjugation
    intro Γ _ n g ρ γ
    have hval : ((conjHom g ρ γ : Matrix (Fin n) (Fin n) ℂ)) =
        (g : Matrix (Fin n) (Fin n) ℂ) * (ρ γ : Matrix (Fin n) (Fin n) ℂ) *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := rfl
    rw [hval, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (g : Matrix (Fin n) (Fin n) ℂ) = 1 from by rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
      Matrix.one_mul]
  · -- (3) Equivariant bijection Hom(Multiplicative Z, G) ~= G
    intro G _
    let e : (Multiplicative ℤ →* G) ≃ G := {
      toFun := fun ρ => ρ (Multiplicative.ofAdd 1)
      invFun := fun a => {
        toFun := fun k => a ^ (Multiplicative.toAdd k)
        map_one' := by simp
        map_mul' := fun x y => by simp [zpow_add]
      }
      left_inv := fun ρ => by
        apply MonoidHom.ext
        intro k
        change (ρ (Multiplicative.ofAdd 1)) ^ (Multiplicative.toAdd k) = ρ k
        rw [← map_zpow]
        congr 1
        simp [← ofAdd_zsmul]
      right_inv := fun a => by
        change a ^ (1 : ℤ) = a; exact zpow_one a
    }
    exact ⟨e, fun _ => rfl, fun g ρ => rfl⟩
  · -- (4) Flat boundary polygon relations: a*b=1 <-> b=a^-1 and cyclic invariance
    intro G _ a b L1 L2
    refine ⟨⟨fun h => eq_inv_of_mul_eq_one_right h, fun h => by rw [h, mul_inv_cancel]⟩,
      ⟨fun h => ?_, fun h => ?_⟩⟩
    · have := congr_arg (fun x : G => L1.prod⁻¹ * x * L1.prod) h
      simpa [mul_assoc] using this
    · have := congr_arg (fun x : G => L2.prod⁻¹ * x * L2.prod) h
      simpa [mul_assoc] using this
