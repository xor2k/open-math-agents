import OMAStatements.S_mo_328436
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA.S_mo_328436.Proof

private theorem genus_diff {M : Type*} [AddCommGroup M] (I : IntersectionLattice M)
    (K P Q : M) :
    twoPaMinusTwo I K P - twoPaMinusTwo I K Q = I.dot (P - Q) (P + Q + K) := by
  simp only [twoPaMinusTwo, map_add, map_sub, LinearMap.sub_apply, I.symm Q P]
  ring

private theorem genus_add {M : Type*} [AddCommGroup M] (I : IntersectionLattice M)
    (K B D : M) :
    twoPaMinusTwo I K (B + D) - twoPaMinusTwo I K B =
      twoPaMinusTwo I K D + 2 * I.dot B D := by
  simp only [twoPaMinusTwo, map_add, LinearMap.add_apply, I.symm D B]
  ring

private theorem double_diff {M : Type*} [AddCommGroup M] (I : IntersectionLattice M)
    (K L H A B : M) (hL : L = (2 : ℤ) • H) (hAB : L = A + (2 : ℤ) • B) :
    4 * (twoPaMinusTwo I K H - twoPaMinusTwo I K B) =
      I.dot A (L + (2 : ℤ) • B + (2 : ℤ) • K) := by
  have hA : A = (2 : ℤ) • (H - B) := by
    calc
      A = L - (2 : ℤ) • B := eq_sub_of_add_eq hAB.symm
      _ = (2 : ℤ) • (H - B) := by rw [hL, smul_sub]
  rw [genus_diff, hL, hA, ← smul_add, ← smul_add]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem hodge_pos {M : Type*} [AddCommGroup M] (I : IntersectionLattice M)
    (H B D : M) (hHI : HasHodgeIndex I H) (hH : H = B + D)
    (hHB : 0 < I.dot H B) (hHD : 0 < I.dot H D) (hBD : 0 ≤ I.dot B D) :
    1 ≤ I.dot B D := by
  by_contra hlt
  have hBD0 : I.dot B D = 0 := by omega
  let b := I.dot H B
  let d := I.dot H D
  have hBB : I.dot B B = b := by
    dsimp only [b]
    rw [hH, map_add, LinearMap.add_apply, I.symm D B, hBD0, add_zero]
  have hDD : I.dot D D = d := by
    dsimp only [d]
    rw [hH, map_add, LinearMap.add_apply, hBD0, zero_add]
  let x := d • B - b • D
  have hHx : I.dot H x = 0 := by
    simp only [x, map_sub, map_smul, smul_eq_mul]
    change d * b - b * d = 0
    ring
  have hxx_eq : I.dot x x = d * d * b + b * b * d := by
    simp only [x, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, I.symm D B, hBD0, hBB, hDD]
    ring
  have hxx_pos : 0 < I.dot x x := by
    rw [hxx_eq]
    exact add_pos (Int.mul_pos (Int.mul_pos hHD hHD) hHB)
      (Int.mul_pos (Int.mul_pos hHB hHB) hHD)
  exact (not_lt_of_ge (hHI.2 x hHx)) hxx_pos

private theorem cubic_example :
    ∃ (H C C' : Fin 7 → ℤ),
      cubicSurfaceLattice.dot H H = 3 ∧
      C + C' = (2 : ℤ) • H ∧
      cubicSurfaceLattice.dot C H = 2 ∧
      cubicSurfaceLattice.dot C' H = 4 ∧
      twoPaMinusTwo cubicSurfaceLattice (-H) C = -4 ∧
      twoPaMinusTwo cubicSurfaceLattice (-H) C' = -2 := by
  refine ⟨fun i => if i = 0 then 3 else 1,
    fun i => if i = 1 ∨ i = 2 then -1 else 0,
    fun i => if i = 0 then 6 else if i = 1 ∨ i = 2 then 3 else 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · funext i
    fin_cases i <;> decide
  · decide
  · decide
  · decide
  · decide

end OMA.S_mo_328436.Proof

open OMA.S_mo_328436 OMA.S_mo_328436.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_328436.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, cubic_example⟩⟩
  · intro M _ I K L H A B D
    dsimp only
    refine ⟨?_, ?_, double_diff I (K + L) L H A B, ?_⟩
    · simp only [twoPaMinusTwo, map_add]
      ring
    · intro hL
      subst L
      simp only [twoPaMinusTwo, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · rintro rfl
      exact genus_add I (K + L) B D
  · intro M _ I K H B D hHI hH hHB hHD hBD
    have h1 := hodge_pos I H B D hHI hH hHB hHD hBD
    have hdiff : twoPaMinusTwo I K H - twoPaMinusTwo I K B =
        twoPaMinusTwo I K D + 2 * I.dot B D := by
      rw [hH]
      exact genus_add I K B D
    refine ⟨h1, ?_, ?_⟩
    · omega
    · rintro (h0 | h2) hD <;> omega
  · intro M _ I K L H A B hL hAB hAL hAB' hAK
    have h := double_diff I K L H A B hL hAB
    simp only [map_add, map_smul, smul_eq_mul] at h
    omega
  · refine ⟨⟨by decide, ?_⟩, rfl, by decide, rfl, rfl⟩
    intro x hx
    change 2 * x = 0 at hx
    have hx0 : x = 0 := by omega
    subst x
    decide
  · intro M _ I H C C' d e hd hCC'
    dsimp only
    constructor
    · rw [← LinearMap.add_apply, ← map_add, hCC', map_smul,
        LinearMap.smul_apply, smul_eq_mul, hd, mul_comm]
    · rw [genus_diff, hCC', ← add_smul, map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply]
      ring
