import OMAStatements.S_mo_279391
import Mathlib

open OMA.S_mo_279391 Matrix

namespace Involutions

private lemma classify (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : A.det = 1) (hs : A * A = 1) : A = 1 ∨ A = -1 := by
  have ha : A = A.adjugate := by
    calc
      A = A * (A * A.adjugate) := by rw [mul_adjugate, hd, one_smul, mul_one]
      _ = A.adjugate := by rw [← mul_assoc, hs, one_mul]
  rw [adjugate_fin_two] at ha
  have hb : A 0 1 = 0 := CharZero.eq_neg_self_iff.mp (congrArg (fun M => M 0 1) ha)
  have hc : A 1 0 = 0 := CharZero.eq_neg_self_iff.mp (congrArg (fun M => M 1 0) ha)
  have he : A 1 1 = A 0 0 := congrArg (fun M => M 1 1) ha
  rw [det_fin_two, hb, zero_mul, sub_zero, he, ← sq] at hd
  rcases sq_eq_one_iff.mp hd with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, he, h, one_apply]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, he, h, one_apply]

private lemma rotation (a b : ℝ) (hab : a * b = -1)
    (ha : a * a = 1) (hb : b * b = 1) :
    ∃ x : SO3, x * x = 1 ∧ x.val.val 0 0 = a ∧ x.val.val 2 2 = -1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a,0,0; 0,b,0; 0,0,-1]
  have hs : M * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, mul_apply, Fin.sum_univ_succ, one_apply, ha, hb]
  have ht : star M = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.star_apply]
  have hu : M ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    change star M * M = 1 ∧ M * star M = 1
    rw [ht]
    exact ⟨hs, hs⟩
  have hd : M.det = 1 := by simp [M, det_fin_three, hab]
  exact ⟨⟨⟨M, hu⟩, hd⟩, Subtype.ext (Subtype.ext hs), rfl, rfl⟩

end Involutions

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279391.main) := by
  rintro ⟨e⟩
  have neg (x : SO3) (hs : x * x = 1) (hz : x.val.val 2 2 = -1) :
      (e.symm x).val.val = -1 := by
    have h : e.symm x * e.symm x = 1 := by rw [← map_mul, hs, map_one]
    rcases Involutions.classify (e.symm x).val.val (e.symm x).property
        (congrArg (fun z : SU2 => z.val.val) h) with hi | hi
    · have hx : e.symm x = 1 := Subtype.ext (Subtype.ext hi)
      have hx' : x = 1 := e.symm.injective (hx.trans (map_one e.symm).symm)
      rw [hx'] at hz
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = -1 at hz
      norm_num at hz
    · exact hi
  obtain ⟨x, hx, xa, xz⟩ := Involutions.rotation 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨y, hy, ya, yz⟩ := Involutions.rotation (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  have hxy : x = y := e.symm.injective
    (Subtype.ext (Subtype.ext ((neg x hx xz).trans (neg y hy yz).symm)))
  rw [hxy, ya] at xa
  norm_num at xa
