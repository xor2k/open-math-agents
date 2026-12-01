import OMAStatements.S_mo_418855
import Mathlib

open Matrix OMA.S_mo_418855

private lemma map_transvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    SpecialLinearGroup.map (Int.castRingHom ℝ) (SpecialLinearGroup.transvection hij c) =
      SpecialLinearGroup.transvection hij (c : ℝ) := by
  apply Subtype.ext
  simp [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    SpecialLinearGroup.transvection_coe, Matrix.map_add, Matrix.map_one]
  exact Matrix.map_single i j c (Int.castRingHom ℝ)

theorem OMA.solution : type_of% @OMA.S_mo_418855.main := by
  intro n hn
  rintro ⟨B, hpos, hinv⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega
  let D : Tangent n := ⟨single i i 1 - single j j 1, by
    change trace (single i i (1 : ℝ) - single j j 1) = 0
    simp⟩
  let E : Tangent n := ⟨single i j 1, by
    change trace (single i j (1 : ℝ)) = 0
    simp [hij]⟩
  have hE : E ≠ 0 := by
    intro h
    have hval := congrArg (fun X : Tangent n => X.val i j) h
    change single i j (1 : ℝ) i j = (0 : Matrix (Fin n) (Fin n) ℝ) i j at hval
    simp at hval
  have hconj (c : ℤ) :
      isotropy (SpecialLinearGroup.transvection hij c) D = D - (2 * (c : ℝ)) • E := by
    apply Subtype.ext
    unfold isotropy
    dsimp only
    rw [map_transvection, SpecialLinearGroup.transvection_inv]
    change (1 + single i j (c : ℝ)) * (single i i 1 - single j j 1) *
        (1 + single i j (-(c : ℝ))) =
      single i i 1 - single j j 1 - (2 * (c : ℝ)) • single i j 1
    simp [add_mul, mul_add, sub_mul, mul_sub, hij.symm, ← single_neg, two_mul, single_add]
    abel
  have h₁ := hinv (SpecialLinearGroup.transvection hij (1 : ℤ)) D D
  have h₂ := hinv (SpecialLinearGroup.transvection hij (-1 : ℤ)) D D
  simp only [hconj, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul] at h₁ h₂
  norm_num at h₁ h₂
  linarith [hpos E hE]
