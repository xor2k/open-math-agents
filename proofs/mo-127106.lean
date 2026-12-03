import OMAStatements.S_mo_127106
import Mathlib

open OMA.S_mo_127106

private def phi : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd 1 else 1)

private lemma phi_c : phi c = 1 := by
  dsimp [c, phi, x, y]
  simp [map_mul, map_inv]

private lemma not_isConj_of_phi_ne {a : FreeGroup (Fin 2)} (ha : phi a ≠ 1) : ¬ IsConj c a := by
  rintro ⟨g, hg⟩
  have h1 : phi g * phi c = phi a * phi g := by
    simpa [map_mul] using congrArg phi hg.eq
  have h2 : 1 * phi g = phi a * phi g := by simpa [phi_c] using h1
  exact ha (mul_right_cancel h2).symm

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- c ∈ Subgroup.normalClosure {w}
    have hw : w ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) :=
      Subgroup.subset_normalClosure (Set.mem_singleton w)
    have h1 : y * w⁻¹ * y⁻¹ ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) := by
      apply Subgroup.normalClosure_normal.conj_mem
      exact inv_mem hw
    have h2 : w * (y * w⁻¹ * y⁻¹) ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) :=
      mul_mem hw h1
    have hc : w * (y * w⁻¹ * y⁻¹) = c := by
      dsimp [w, c]
      have hcomm : y ^ 2013 * y * (y ^ 2013)⁻¹ = y := by
        rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
      calc (x * y ^ 2013) * (y * (x * y ^ 2013)⁻¹ * y⁻¹)
          = x * y ^ 2013 * (y * ((y ^ 2013)⁻¹ * x⁻¹) * y⁻¹) := by rw [mul_inv_rev]
        _ = x * (y ^ 2013 * y * (y ^ 2013)⁻¹) * x⁻¹ * y⁻¹ := by group
        _ = x * y * x⁻¹ * y⁻¹ := by rw [hcomm]
    rwa [hc] at h2
  · -- c ≠ 1
    let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift (fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2)
    intro hc
    have hfc : f c = 1 := by rw [hc, map_one]
    have hne : f c ≠ 1 := by
      dsimp [c, f, x, y]
      decide
    exact hne hfc
  · -- ¬ IsConj c w
    apply not_isConj_of_phi_ne
    dsimp [w, phi, x, y]
    simp [map_mul, map_pow]
  · -- ¬ IsConj c w⁻¹
    apply not_isConj_of_phi_ne
    dsimp [w, phi, x, y]
    simp [map_inv, map_mul, map_pow]
