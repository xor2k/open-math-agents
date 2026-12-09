import OMAStatements.S_mo_238715
import Mathlib

open OMA.S_mo_238715

namespace OMA_Helpers

variable {A : Subgroup ℂˣ} {V : Type} [AddCommGroup V] [Module ℂ V]

lemma scalar_mul (a b : A) : scalar (V := V) (a * b) = scalar a * scalar b := by
  apply Units.ext
  simp [scalar]

lemma scalar_one : scalar (V := V) (1 : A) = 1 := by
  apply Units.ext
  simp [scalar]

lemma scalar_comm (a : A) (u : (Module.End ℂ V)ˣ) : u * scalar a = scalar a * u := by
  apply Units.ext
  simp only [Units.val_mul, scalar, Units.coe_map]
  exact (Algebra.commutes _ _).symm

lemma scalar_apply (a : A) (w : V) : (scalar (V := V) a).val w = (a.val : ℂ) • w := by
  simp [scalar]

lemma scalar_eq (a : A) : (scalar (V := V) a).val = (a.val : ℂ) • (1 : Module.End ℂ V) := by
  apply LinearMap.ext
  intro w
  simp [scalar]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_238715.main := by
  intro G _ _ A _ _ α hα V _ _ _ _ χ
  have : Fact (IsCocycle α) := ⟨hα⟩
  have hleft : ∀ g, α 1 g = α 1 1 := by
    intro g
    have h := hα 1 1 g
    simp only [one_mul] at h
    exact (mul_right_cancel h).symm
  have hright : ∀ g, α g 1 = α 1 1 := by
    intro g
    have h := hα g 1 1
    simp only [mul_one] at h
    exact mul_right_cancel h
  have hmul : ∀ x y : Extension α, x * y =
      ⟨x.coefficient * y.coefficient * α x.base y.base, x.base * y.base⟩ := fun x y => rfl
  have hdec : ∀ (a : A) g, (⟨a, g⟩ : Extension α) = central α a * representative α g := by
    intro a g
    rw [hmul]
    simp only [central, representative]
    rw [hleft g, one_mul]
    congr 1
    simp
  have hcentral : ∀ (a : A) (x : Extension α), central α a * x = x * central α a := by
    rintro a ⟨b, h⟩
    rw [hmul, hmul]
    simp only [central]
    rw [hleft h, hright h]
    refine congrArg₂ (Extension.mk (α := α)) ?_ (by simp)
    ac_rfl
  constructor
  · rintro ⟨ρ, hρ, hirr, htr⟩
    have hρ1 : ρ 1 = scalar (α 1 1) := by
      have h := hρ 1 1
      simp only [one_mul] at h
      exact mul_right_cancel (h.trans (by rfl))
    let R : Extension α →* (Module.End ℂ V)ˣ :=
      { toFun := fun x => scalar x.coefficient * ρ x.base
        map_one' := by
          show scalar (α 1 1)⁻¹ * ρ 1 = 1
          rw [hρ1, ← scalar_mul, inv_mul_cancel, scalar_one]
        map_mul' := by
          intro x y
          show scalar (x.coefficient * y.coefficient * α x.base y.base) * ρ (x.base * y.base) =
            (scalar x.coefficient * ρ x.base) * (scalar y.coefficient * ρ y.base)
          have e : (scalar x.coefficient * ρ x.base) * (scalar y.coefficient * ρ y.base) =
              scalar x.coefficient * scalar y.coefficient * (ρ x.base * ρ y.base) := by
            calc _ = scalar x.coefficient * ((ρ x.base * scalar y.coefficient) * ρ y.base) := by
                  simp only [mul_assoc]
              _ = scalar x.coefficient * ((scalar y.coefficient * ρ x.base) * ρ y.base) := by
                  rw [scalar_comm]
              _ = _ := by simp only [mul_assoc]
          rw [e, hρ, scalar_mul, scalar_mul]
          simp only [mul_assoc] }
    have hR : ∀ x, R x = scalar x.coefficient * ρ x.base := fun x => rfl
    have hRrep : ∀ g, R (representative α g) = ρ g := by
      intro g
      rw [hR]
      show scalar (1 : A) * ρ g = ρ g
      rw [scalar_one, one_mul]
    refine ⟨R, ?_, ?_, ?_⟩
    · intro W hW
      apply hirr W
      intro g v hv
      have := hW (representative α g) v hv
      rwa [hRrep] at this
    · intro a
      have hc : R (central α a) = scalar a := by
        rw [hR]
        show scalar (a * (α 1 1)⁻¹) * ρ 1 = _
        rw [hρ1, ← scalar_mul, inv_mul_cancel_right]
      rw [hc, map_one, scalar_eq, map_smul, Units.val_one, smul_eq_mul]
    · intro g
      rw [hRrep]
      exact htr g
  · rintro ⟨R, hirr, hc, htr⟩
    have hd : (Module.finrank ℂ V : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Module.finrank_pos (R := ℂ) (M := V)).ne'
    have hscal : ∀ a : A, R (central α a) = scalar a := by
      intro a
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (R (central α a)).val
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have hinv : ∀ x w, w ∈ Module.End.eigenspace (R (central α a)).val μ →
          (R x).val w ∈ Module.End.eigenspace (R (central α a)).val μ := by
        intro x w hw
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        have hcm : R (central α a) * R x = R x * R (central α a) := by
          rw [← map_mul, ← map_mul, hcentral]
        have := congrArg (fun u : (Module.End ℂ V)ˣ => u.val w) hcm
        simp only [Units.val_mul, Module.End.mul_apply] at this
        rw [this, hw, map_smul]
      have hW := hirr _ hinv
      have hne : Module.End.eigenspace (R (central α a)).val μ ≠ ⊥ := by
        intro h
        have hv' : v ∈ Module.End.eigenspace (R (central α a)).val μ :=
          Module.End.mem_eigenspace_iff.2 hv.apply_eq_smul
        rw [h] at hv'
        exact hv.2 (by simpa using hv')
      have htop := hW.resolve_left hne
      have hf : (R (central α a)).val = μ • (1 : Module.End ℂ V) := by
        apply LinearMap.ext
        intro w
        have : w ∈ Module.End.eigenspace (R (central α a)).val μ := by rw [htop]; trivial
        rw [Module.End.mem_eigenspace_iff] at this
        simp [this]
      have h2 := hc a
      rw [hf, map_one, Units.val_one, map_smul, LinearMap.trace_one, smul_eq_mul] at h2
      have hμa : μ = a.val := mul_right_cancel₀ hd h2
      apply Units.ext
      rw [hf, hμa, scalar_eq]
    refine ⟨fun g => R (representative α g), ?_, ?_, ?_⟩
    · intro g h
      rw [← map_mul]
      have : representative α g * representative α h = central α (α g h) * representative α (g * h) := by
        rw [hmul]
        simp only [representative, one_mul]
        exact hdec _ _
      rw [this, map_mul, hscal]
    · intro W hW
      apply hirr W
      rintro ⟨a, g⟩ v hv
      rw [hdec, map_mul, hscal, Units.val_mul, Module.End.mul_apply, scalar_apply]
      exact W.smul_mem _ (hW g v hv)
    · intro g
      exact htr g
