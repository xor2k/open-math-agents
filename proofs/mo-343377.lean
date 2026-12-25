import OMAStatements.S_mo_343377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343377.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ Γ K₁ K₂ g hconj
    dsimp only
    let r₁ : Setoid G :=
      ⟨fun x y ↦ ∃ γ ∈ Γ, ∃ k ∈ K₁, y = γ * x * k,
       ⟨fun x ↦ ⟨1, Γ.one_mem, 1, K₁.one_mem, by simp⟩,
        fun ⟨γ, hγ, k, hk, hxy⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K₁.inv_mem hk, by rw [hxy]; group⟩,
        fun ⟨γ₁, hγ₁, k₁, hk₁, hxy⟩ ⟨γ₂, hγ₂, k₂, hk₂, hyz⟩ ↦
          ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, k₁ * k₂, K₁.mul_mem hk₁ hk₂, by rw [hyz, hxy]; group⟩⟩⟩
    let r₂ : Setoid G :=
      ⟨fun x y ↦ ∃ γ ∈ Γ, ∃ k ∈ K₂, y = γ * x * k,
       ⟨fun x ↦ ⟨1, Γ.one_mem, 1, K₂.one_mem, by simp⟩,
        fun ⟨γ, hγ, k, hk, hxy⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K₂.inv_mem hk, by rw [hxy]; group⟩,
        fun ⟨γ₁, hγ₁, k₁, hk₁, hxy⟩ ⟨γ₂, hγ₂, k₂, hk₂, hyz⟩ ↦
          ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, k₁ * k₂, K₂.mul_mem hk₁ hk₂, by rw [hyz, hxy]; group⟩⟩⟩
    let e : Quotient r₁ ≃ Quotient r₂ :=
      { toFun := Quotient.lift (fun x ↦ Quotient.mk r₂ (x * g)) (fun x y ⟨γ, hγ, k, hk, hxy⟩ ↦
          Quotient.sound ⟨γ, hγ, g⁻¹ * k * g, (hconj (g⁻¹ * k * g)).mpr (by
            have : g * (g⁻¹ * k * g) * g⁻¹ = k := by group
            rwa [this]), by rw [hxy]; group⟩)
        invFun := Quotient.lift (fun x ↦ Quotient.mk r₁ (x * g⁻¹)) (fun x y ⟨γ, hγ, k, hk, hxy⟩ ↦
          Quotient.sound ⟨γ, hγ, g * k * g⁻¹, (hconj k).mp hk, by rw [hxy]; group⟩)
        left_inv := Quotient.ind fun x ↦ by simp
        right_inv := Quotient.ind fun x ↦ by simp }
    exact ⟨e⟩
  · intro n Q hQ
    have hsq : Q.det ^ 2 = 1 := by
      calc Q.det ^ 2 = Q.transpose.det * Q.det := by rw [sq, Matrix.det_transpose]
        _ = (Q.transpose * Q).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hQ, Matrix.det_one]
    exact sq_eq_one_iff.mp hsq
  · intro a b c d z _
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
