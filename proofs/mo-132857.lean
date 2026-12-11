import OMAStatements.S_mo_132857
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Rev

namespace OMA.S_mo_132857.Solution

private theorem rev_cast {d : ℕ} (r : Fin (d + 1)) :
    (r.rev : ℤ) = (d : ℤ) - (r : ℤ) := by
  have h : (r.rev : ℕ) + (r : ℕ) = d := by
    simp only [Fin.val_rev]
    omega
  omega

private theorem diag_coeff (d : ℕ) (i j : Fin (d + 1)) :
    (diagCorr d).coeff i j = if j = i.rev then 1 else 0 := by
  have h : (i : ℕ) + (j : ℕ) = d ↔ j = i.rev := by
    constructor
    · intro hij
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    · rintro rfl
      simp only [Fin.val_rev]
      omega
  simp only [diagCorr, h]

private theorem comp_assoc {d₁ d₂ d₃ d₄ : ℕ} {s₁ s₂ s₃ : ℤ}
    (γ : Corr d₃ d₄ s₃) (β : Corr d₂ d₃ s₂) (α : Corr d₁ d₂ s₁)
    (i : Fin (d₁ + 1)) (m : Fin (d₄ + 1)) :
    (corrComp (corrComp γ β) α).coeff i m =
      (corrComp γ (corrComp β α)).coeff i m := by
  simp only [corrComp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem diag_comp_left {d₁ d₂ : ℕ} {s : ℤ}
    (α : Corr d₁ d₂ s) (i : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) :
    (corrComp (diagCorr d₂) α).coeff i l = α.coeff i l := by
  simp only [corrComp, diag_coeff, Fin.rev_rev]
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem diag_comp_right {d₁ d₂ : ℕ} {s : ℤ}
    (α : Corr d₁ d₂ s) (i : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) :
    (corrComp α (diagCorr d₁)).coeff i l = α.coeff i l := by
  simp only [corrComp, diag_coeff]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem proj_comp_ne (d : ℕ) (r s : Fin (d + 1)) (hrs : r ≠ s) :
    (corrComp (projCorr d r) (projCorr d s)).coeff = (zeroCorr d d 0).coeff := by
  funext i l
  change ∑ j : Fin (d + 1), (projCorr d s).coeff i j *
    (projCorr d r).coeff j.rev l = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = s.rev
  · simp [projCorr, hj, Ne.symm hrs]
  · simp [projCorr, hj]

private theorem sum_proj (d : ℕ) (i j : Fin (d + 1)) :
    ∑ r : Fin (d + 1), (projCorr d r).coeff i j = (diagCorr d).coeff i j := by
  rw [diag_coeff, Finset.sum_eq_single i]
  · simp [projCorr]
  · intro r _ hr
    simp [projCorr, Ne.symm hr]
  · simp

private def toPoint (d : ℕ) (r : Fin (d + 1)) :
    Corr d 0 (-((d : ℤ) - (r : ℤ)) - 0) where
  coeff i _ := if i = r then 1 else 0
  support i j hij := by
    have hj : (j : ℤ) = 0 := by omega
    have hi : i ≠ r := by
      intro h
      rw [h] at hij
      omega
    simp [hi]

private def fromPoint (d : ℕ) (r : Fin (d + 1)) :
    Corr 0 d (0 - -((d : ℤ) - (r : ℤ))) where
  coeff _ j := if j = r.rev then 1 else 0
  support i j hij := by
    have hi : (i : ℤ) = 0 := by omega
    have hj : j ≠ r.rev := by
      intro h
      rw [h, rev_cast] at hij
      omega
    simp [hj]

private def summandIsoPoint (d : ℕ) (r : Fin (d + 1)) :
    MotiveIso (summandMotive d r) (pointMotive (-((d : ℤ) - (r : ℤ)))) where
  hom := {
    cor := toPoint d r
    comp_left := by
      funext i l
      exact diag_comp_left _ i l
    comp_right := by
      funext i l
      change Fin (d + 1) at i
      change Fin 1 at l
      change ∑ j : Fin (d + 1), (projCorr d r).coeff i j *
        (toPoint d r).coeff j.rev l = (toPoint d r).coeff i l
      rw [Finset.sum_eq_single r.rev]
      · simp [projCorr, toPoint]
      · intro j _ hj
        simp [projCorr, hj]
      · simp
  }
  inv := {
    cor := fromPoint d r
    comp_left := by
      funext i l
      change Fin 1 at i
      change Fin (d + 1) at l
      change ∑ j : Fin (d + 1), (fromPoint d r).coeff i j *
        (projCorr d r).coeff j.rev l = (fromPoint d r).coeff i l
      rw [Finset.sum_eq_single r.rev]
      · simp [projCorr, fromPoint]
      · intro j _ hj
        simp [fromPoint, hj]
      · simp
    comp_right := by
      funext i l
      exact diag_comp_right _ i l
  }
  hom_inv := by
    funext i l
    change Fin 1 at i
    change Fin 1 at l
    change ∑ j : Fin (d + 1), (fromPoint d r).coeff i j *
      (toPoint d r).coeff j.rev l = (diagCorr 0).coeff i l
    rw [Finset.sum_eq_single r.rev, diag_coeff]
    · have h : l = i.rev := Subsingleton.elim _ _
      simp [fromPoint, toPoint, h]
    · intro j _ hj
      simp [fromPoint, hj]
    · simp
  inv_hom := by
    funext i l
    change Fin (d + 1) at i
    change Fin (d + 1) at l
    change ∑ j : Fin 1, (toPoint d r).coeff i j *
      (fromPoint d r).coeff j.rev l = (projCorr d r).coeff i l
    rw [Fin.sum_univ_one]
    by_cases hi : i = r <;> by_cases hl : l = r.rev <;>
      simp [toPoint, fromPoint, projCorr, hi, hl]

end OMA.S_mo_132857.Solution

open OMA.S_mo_132857 OMA.S_mo_132857.Solution in
theorem OMA.solution : type_of% @OMA.S_mo_132857.main := by
  refine ⟨?_, ?_, proj_comp_ne, sum_proj, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ γ β α i m
    exact comp_assoc γ β α i m
  · intro _ _ _ α i l
    exact ⟨diag_comp_left α i l, diag_comp_right α i l⟩
  · decide
  · intro d r
    exact ⟨summandIsoPoint d r⟩
  · intro K_var K_mot _ _ cl hiso hdecomp htwist_zero htwist_add χ L P₁ hP₁ hχP₁
    have hclass (d : ℕ) (r : Fin (d + 1)) :
        cl (summandMotive d r) = cl (pointMotive (-(r.rev : ℤ))) := by
      rw [rev_cast]
      exact hiso ⟨summandIsoPoint d r⟩
    have hP : cl (projSpaceMotive 1) = 1 + cl (pointMotive (-1)) := by
      rw [hdecomp 1, Fin.sum_univ_two, hclass, hclass]
      change cl (pointMotive (-1)) + cl (pointMotive 0) = _
      rw [htwist_zero, add_comm]
    have hL : χ L = cl (pointMotive (-1)) := by
      rw [hP₁, map_add, map_one, hP] at hχP₁
      exact add_left_cancel hχP₁
    have hpow (d : ℕ) : χ (L ^ d) = cl (pointMotive (-(d : ℤ))) := by
      induction d with
      | zero => simpa using htwist_zero.symm
      | succ d ih =>
        rw [pow_succ, map_mul, ih, hL, ← htwist_add]
        have h : -(d : ℤ) + -1 = -((d + 1 : ℕ) : ℤ) := by omega
        rw [h]
    refine ⟨hL, ?_, ?_⟩
    · intro d
      refine ⟨hpow d, ?_⟩
      rw [hdecomp d]
      refine (Fintype.sum_equiv Fin.revPerm _ _ fun r => ?_)
      change cl (summandMotive d r) = (χ L) ^ (r.rev : ℕ)
      rw [← map_pow, hpow]
      exact hclass d r
    · rw [hL, ← htwist_add]
      exact htwist_zero
