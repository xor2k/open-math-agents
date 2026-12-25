import OMAStatements.S_mo_254019
import Mathlib

open OMA.S_mo_254019

theorem OMA.solution : type_of% @OMA.S_mo_254019.main := by
  let phi_xy : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  let phi_xyz : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  change (phi_xy * phi_xy = 1 ∧ phi_xy.det = -1 ∧ phi_xy ≠ 1) ∧
    (phi_xyz ^ 3 = 1 ∧ phi_xyz.det = 1 ∧ phi_xyz ≠ 1 ∧ phi_xyz ^ 2 ≠ 1) ∧
    (∀ P : Matrix (Fin 3) (Fin 3) ℤ, IsUnit P.det → P * phi_xy ≠ phi_xyz * P) ∧
    (phi_xy.mulVec ![0, 0, 1] = ![0, 0, 1] ∧ phi_xyz.mulVec ![1, 1, 1] = ![1, 1, 1]) ∧
    (∀ v : Fin 3 → ℤ, (phi_xy.mulVec v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ↔ v 1 = 0 ∧ v 2 = 0) ∧
    (∀ v : Fin 3 → ℤ, (phi_xyz.mulVec v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ↔ v 1 = 0 ∧ v 2 = 0) ∧
    (∀ w : ℤ × ℤ × ℤ, (∃ v : Fin 3 → ℤ, (phi_xy.mulVec v 0, v 1, v 2) = w) ↔ w.1 = w.2.1) ∧
    (∀ w : ℤ × ℤ × ℤ, (∃ v : Fin 3 → ℤ, (phi_xyz.mulVec v 0, v 1, v 2) = w) ↔ w.1 = w.2.2) ∧
    (∀ u v : Fin 3 → ℤ, phi_xy.mulVec u ⬝ᵥ (-phi_xy).mulVec v = -(u ⬝ᵥ v) ∧
      phi_xyz.mulVec u ⬝ᵥ phi_xyz.mulVec v = u ⬝ᵥ v) ∧
    ((1 - 1 + 2 - 0 + 0 : ℤ) + (1 - 2 + 1 - 0 + 0) - (1 - 3 + 3 - 1 + 0) =
      (1 - 1 + 0 - 1 + 1) + (1 - 0 + 2 - 0 + 1) - 2)
  have hxy_det : phi_xy.det = -1 := by rw [Matrix.det_fin_three]; simp [phi_xy]
  have hxyz_det : phi_xyz.det = 1 := by rw [Matrix.det_fin_three]; simp [phi_xyz]
  have hxy0 : ∀ v : Fin 3 → ℤ, phi_xy.mulVec v 0 = v 1 := fun v => by
    simp [phi_xy, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hxyz0 : ∀ v : Fin 3 → ℤ, phi_xyz.mulVec v 0 = v 2 := fun v => by
    simp [phi_xyz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · -- (1a) phi_xy involution, det = -1, != 1
    refine ⟨?_, hxy_det, fun h => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [phi_xy])
    · have h00 := congr_fun (congr_fun h 0) 0; simp [phi_xy] at h00
  · -- (1b) phi_xyz order 3, det = 1
    have hxyz2 : phi_xyz * phi_xyz = (![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] : Matrix (Fin 3) (Fin 3) ℤ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [phi_xyz])
    have hsq : phi_xyz ^ 2 = phi_xyz * phi_xyz := by
      rw [pow_succ, pow_one]
    have hxyz3 : phi_xyz ^ 3 = phi_xyz ^ 2 * phi_xyz := pow_succ phi_xyz 2
    refine ⟨?_, hxyz_det, fun h => ?_, fun h => ?_⟩
    · rw [hxyz3, hsq]
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hxyz2, phi_xyz])
    · have h00 := congr_fun (congr_fun h 0) 0; simp [phi_xyz] at h00
    · have h00 := congr_fun (congr_fun ((hsq.trans hxyz2).symm.trans h) 0) 0; simp at h00
  · -- (2a) non-conjugacy in GL(3, Z) via determinant
    intro P hP hconj
    have hdet := congr_arg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, hxy_det, hxyz_det] at hdet
    have h2 : P.det = 0 := by linarith
    rw [h2] at hP
    exact not_isUnit_zero hP
  · -- (2b) fixed vectors
    constructor <;> (ext i; fin_cases i <;> simp [phi_xy, phi_xyz, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · -- (3a) kernel of k_{phi_xy}
    intro v; rw [hxy0 v]; tauto
  · -- (3b) kernel of k_{phi_xyz}
    intro v; rw [hxyz0 v]; tauto
  · -- (3c) image of k_{phi_xy}
    intro ⟨a, b, c⟩
    constructor
    · rintro ⟨v, hv⟩
      simp only [Prod.mk.injEq, hxy0 v] at hv
      linarith
    · intro hab
      dsimp only at hab
      refine ⟨![0, b, c], ?_⟩
      simp [hxy0, hab]
  · -- (3d) image of k_{phi_xyz}
    intro ⟨a, b, c⟩
    constructor
    · rintro ⟨v, hv⟩
      simp only [Prod.mk.injEq, hxyz0 v] at hv
      linarith
    · intro hac
      dsimp only at hac
      refine ⟨![0, b, c], ?_⟩
      simp [hxyz0, hac]
  · -- (4) H_1-H_2 pairing invariance under cofactor action
    intro u v
    have hneg : (-phi_xy).mulVec v = -(phi_xy.mulVec v) := funext fun i => by
      simp [Matrix.mulVec, dotProduct]
    rw [hneg]
    constructor
    · simp [phi_xy, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · simp [phi_xyz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
