import OMAStatements.S_mo_352492
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open OMA.S_mo_352492

namespace HilbertProof

lemma separated (x y : O5) (h : |emb1 x - emb1 y| < 1)
    (k : |emb2 x - emb2 y| < 1) : x = y := by
  suffices ∀ z : O5, |emb1 z| < 1 → |emb2 z| < 1 → z = 0 by
    apply sub_eq_zero.mp
    apply this
    · rwa [map_sub]
    · rwa [map_sub]
  rintro ⟨a,b⟩ h₁ h₂
  change |(a : ℝ) + b * ((1 + Real.sqrt 5) / 2)| < 1 at h₁
  change |(a : ℝ) + b * ((1 - Real.sqrt 5) / 2)| < 1 at h₂
  rw [abs_lt] at h₁ h₂
  have hs : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hb : b = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have ht : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg 5)]
    · have ht : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      linarith [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg 5)]
  subst b
  norm_num at h₁
  have ha : a = 0 := by
    have hl : -1 < a := by exact_mod_cast h₁.1
    have hu : a < 1 := by exact_mod_cast h₁.2
    omega
  subst a
  rfl

abbrev G := Matrix.SpecialLinearGroup (Fin 2) O5

def shear (x : O5) : G :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma ne_id {x : O5} (hx : x ≠ 0) : shear x ≠ 1 := by
  intro h
  have e := congrArg (fun A : G => A.val 0 1) h
  apply hx
  simpa [shear, Matrix.one_apply] using e

lemma mapped (f : O5 →+* ℝ) (x : O5) :
    (Matrix.SpecialLinearGroup.map f (shear x)).val - 1 = !![0, f x; 0, 0] := by
  ext i j
  change f ((shear x).val i j) - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = _
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.one_apply]

lemma nil (f : O5 →+* ℝ) :
    ((Matrix.SpecialLinearGroup.map f (shear 1)).val - 1) ^ 2 = 0 := by
  rw [mapped, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end HilbertProof

open HilbertProof

theorem OMA.solution : type_of% @OMA.S_mo_352492.main := by
  refine ⟨?_, ?_, ?_, ⟨shear 1, ne_id one_ne_zero, nil emb1, nil emb2⟩, ?_, ?_, ?_⟩
  · intro A B h
    apply Subtype.ext
    ext i j : 1
    apply separated
    · change |(hilbertModularEmb A).1.val i j - (hilbertModularEmb B).1.val i j| < 1
      simp [h]
    · change |(hilbertModularEmb A).2.val i j - (hilbertModularEmb B).2.val i j| < 1
      simp [h]
  · intro A h k
    apply Subtype.ext
    ext i j : 1
    apply separated
    · change |(hilbertModularEmb A).1.val i j - (hilbertModularEmb 1).1.val i j| < 1
      rw [map_one]
      exact h i j
    · change |(hilbertModularEmb A).2.val i j - (hilbertModularEmb 1).2.val i j| < 1
      rw [map_one]
      exact k i j
  · intro ε he
    let u : O5 := ⟨-1, 1⟩
    have eu : emb1 u = -1 + (1 + Real.sqrt 5) / 2 := by
      change ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * _ = _
      norm_num
    have hp : 0 < emb1 u := by
      rw [eu]
      linarith [(Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)).2 (show (1 : ℝ)^2 < 5 by norm_num)]
    have hl : emb1 u < 1 := by
      rw [eu]
      linarith [(Real.sqrt_lt' (show (0 : ℝ) < 3 by norm_num)).2 (show (5 : ℝ) < 3^2 by norm_num)]
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he hl
    have hx : u ^ n ≠ 0 := by
      intro h
      have e := congrArg emb1 h
      rw [map_pow, map_zero] at e
      exact (pow_pos hp n).ne' e
    refine ⟨shear (u ^ n), ne_id hx, ?_⟩
    intro i j
    change |((Matrix.SpecialLinearGroup.map emb1 (shear (u ^ n))).val - 1) i j| < ε
    rw [mapped, map_pow]
    fin_cases i <;> fin_cases j <;> simp [he, abs_of_pos (pow_pos hp n), hn]
  · unfold prasadEPVol
    have hp := Real.pi_pos
    have hs : 0 < Real.sqrt 5 := by positivity
    field_simp
    <;> ring
  · unfold prasadEPVol
    have hp := Real.pi_pos
    have hs : 0 < Real.sqrt 725 := by positivity
    field_simp
    <;> ring
  · intro D z r hd hz hr
    have hs : 2 ≤ Real.sqrt D := ((Real.lt_sqrt (by norm_num)).2 (by linarith)).le
    unfold prasadEPVol
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    calc
      _ ≤ 1 / 15 * (2 * (3.15 : ℝ) ^ 2) ^ 2 := by
        have := Real.pi_pos
        gcongr
        exact Real.pi_lt_d2.le
      _ < 2 * (8 * 2) * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
