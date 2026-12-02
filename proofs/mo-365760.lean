import OMAStatements.S_mo_365760
import Mathlib

namespace OMA.H365760
open OMA.S_mo_365760 UpperHalfPlane

noncomputable def phi (z : ℍ) : ℝ := ((-(z : ℂ))⁻¹).re

lemma phi_eq (z : ℍ) : phi z = -z.re / (z.re ^ 2 + z.im ^ 2) := by
  simp [phi, Complex.inv_re, Complex.normSq_apply, neg_div]
  ring_nf

lemma A_smul (z : ℍ) : (A • z).re = z.re + 2 := by
  rw [specialLinearGroup_apply]
  simp [A]

def Ai : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two]⟩

def Bi : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; -2, 1], by simp [Matrix.det_fin_two]⟩

lemma A_inv : A⁻¹ = Ai := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma B_inv : B⁻¹ = Bi := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma Ainv_smul (z : ℍ) : (A⁻¹ • z).re = z.re - 2 := by
  rw [A_inv, specialLinearGroup_apply]
  simp [Ai]
  ring

lemma B_smul (z : ℍ) : phi (B • z) = phi z - 2 := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have h2 : 2 * (z : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
  unfold phi
  rw [specialLinearGroup_apply]
  simp [B]
  have : (2 * (z : ℂ) + 1) / z = 2 + (z : ℂ)⁻¹ := by field_simp
  rw [this]; simp [Complex.inv_re]; ring

lemma Binv_smul (z : ℍ) : phi (B⁻¹ • z) = phi z + 2 := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have h2 : -2 * (z : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
  unfold phi
  rw [B_inv, specialLinearGroup_apply]
  simp [Bi]
  have : (-(2 * (z : ℂ)) + 1) / z = -2 + (z : ℂ)⁻¹ := by field_simp
  rw [this]; simp [Complex.inv_re]

lemma disj (z : ℍ) (h1 : 1 ≤ |z.re|) (h2 : 1 ≤ |phi z|) : False := by
  rw [phi_eq, abs_div, abs_neg] at h2
  have hy := z.im_pos
  have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  rw [abs_of_pos hpos, le_div_iff₀ hpos] at h2
  have : |z.re| ≤ z.re ^ 2 := by
    rw [← sq_abs]; nlinarith
  nlinarith

lemma ge1 {x : ℝ} (h : 1 ≤ x) : 1 ≤ |x| := le_trans h (le_abs_self x)
lemma le1 {x : ℝ} (h : x ≤ -1) : 1 ≤ |x| := le_abs.mpr (Or.inr (by linarith))

end OMA.H365760

theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  open OMA.S_mo_365760 OMA.H365760 UpperHalfPlane in
  refine FreeGroup.injective_lift_of_ping_pong ![A, B]
    ![{z : ℍ | 1 ≤ z.re}, {z | phi z ≤ -1}] ![{z : ℍ | z.re ≤ -1}, {z | 1 ≤ phi z}] ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · refine ⟨A • I, ?_⟩
      show 1 ≤ (A • I).re
      rw [A_smul]; simp
    · refine ⟨B • I, ?_⟩
      show phi (B • I) ≤ -1
      rw [B_smul, phi_eq]; simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> rw [Function.onFun, Set.disjoint_left] <;>
      intro z h1 h2 <;> simp at h1 h2
    · exact disj z (ge1 h1) (le1 h2)
    · exact disj z (ge1 h2) (le1 h1)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> rw [Function.onFun, Set.disjoint_left] <;>
      intro z h1 h2 <;> simp at h1 h2
    · exact disj z (le1 h1) (ge1 h2)
    · exact disj z (le1 h2) (ge1 h1)
  · intro i j
    rw [Set.disjoint_left]
    fin_cases i <;> fin_cases j <;> intro z h1 h2 <;> simp at h1 h2
    · linarith
    · exact disj z (ge1 h1) (ge1 h2)
    · exact disj z (le1 h2) (le1 h1)
    · linarith
  · intro i; fin_cases i
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.inv_apply, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hz ⊢
      rw [A_smul]; linarith
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.inv_apply, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hz ⊢
      rw [B_smul]; linarith
  · intro i; fin_cases i
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.inv_apply, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hz ⊢
      rw [Ainv_smul]; linarith
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.inv_apply, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hz ⊢
      rw [Binv_smul]; linarith
