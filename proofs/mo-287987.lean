import OMAStatements.S_mo_287987

open OMA.S_mo_287987

namespace Mo287987

private def exampleMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 64; 0, 8]

private def exampleVector : Vec 2 := ![64, -1]

private noncomputable def exampleLaw (i : Fin 2) : RowLaw 2 where
  Outcome := Fin 32
  finite := inferInstance
  row t := ![exampleMatrix i 0, exampleMatrix i 1 + (t.val : ℤ)]
  mass _ := 1 / 32
  nonneg _ := by norm_num
  total := by simp

private lemma exampleDot (i : Fin 2) (t : Fin 32) :
    dot ((exampleLaw i).row t) exampleVector =
      64 * exampleMatrix i 0 - (exampleMatrix i 1 + (t.val : ℤ)) := by
  simp [dot, Fin.sum_univ_two, exampleLaw, exampleVector]
  ring

private lemma exampleAtom (i : Fin 2) (a : ℤ) :
    atom (exampleLaw i) exampleVector a ≤ 1 / 32 := by
  classical
  let s : Finset (Fin 32) := Finset.univ.filter
    (fun t => dot ((exampleLaw i).row t) exampleVector = a)
  change (∑ t ∈ s, (1 / 32 : ℝ)) ≤ 1 / 32
  have hs : s.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    rw [exampleDot i x] at hx'
    rw [exampleDot i y] at hy'
    apply Fin.ext
    omega
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs' : (s.card : ℝ) ≤ 1 := by exact_mod_cast hs
  linarith

private lemma abs_le_of_square_le (x : ℤ) (h : x^2 ≤ 64) : |x| ≤ 8 := by
  by_contra! hx
  have hp := mul_pos (sub_pos.mpr hx) (show 0 < |x| + 8 by omega)
  nlinarith [sq_abs x]

private lemma square_le_of_bounds {x b : ℤ} (h₁ : -b ≤ x) (h₂ : x ≤ b) :
    x^2 ≤ b^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ b + x by omega)]

private lemma exampleEntry (i j : Fin 2) (t : Fin 32) :
    |(((exampleLaw i).row t j : ℤ) : ℝ)| ≤ 128 := by
  have ht : (t.val : ℝ) ≤ 31 := by
    exact_mod_cast (show t.val ≤ 31 by omega)
  have ht₀ : (0 : ℝ) ≤ (t.val : ℝ) := by positivity
  change |(((![exampleMatrix i 0, exampleMatrix i 1 + (t.val : ℤ)] : Vec 2) j : ℤ) : ℝ)| ≤ 128
  fin_cases i <;> fin_cases j <;>
    norm_num [exampleMatrix, abs_le] <;> constructor <;> linarith

private lemma exampleLeft (v : Vec 2) (hv : sqLength v = sqLength exampleVector) :
    (2 * (2 : ℤ)^2)^2 < sqLength (exampleMatrix.vecMul v) := by
  have hv' : (v 0)^2 + (v 1)^2 = 4097 := by
    simpa [sqLength, Fin.sum_univ_two, exampleVector] using hv
  have hres : sqLength (exampleMatrix.vecMul v) =
      (v 0)^2 + (64 * v 0 + 8 * v 1)^2 := by
    simp [sqLength, Matrix.vecMul, dotProduct, Fin.sum_univ_two, exampleMatrix]
    ring
  rw [hres]
  norm_num
  by_contra! h
  have hx : |v 0| ≤ 8 := abs_le_of_square_le _ (by nlinarith [sq_nonneg (64 * v 0 + 8 * v 1)])
  have hz : |64 * v 0 + 8 * v 1| ≤ 8 :=
    abs_le_of_square_le _ (by nlinarith [sq_nonneg (v 0)])
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  have edge (he : (v 0)^2 = 64) : False := by
    have hzsq : (64 * v 0 + 8 * v 1)^2 = 0 := by
      nlinarith [sq_nonneg (64 * v 0 + 8 * v 1)]
    have hz0 : 64 * v 0 + 8 * v 1 = 0 := by
      simpa using hzsq
    have hy : v 1 = -(8 * v 0) := by omega
    rw [hy] at hv'
    nlinarith
  by_cases hmin : v 0 = -8
  · exact edge (by norm_num [hmin])
  by_cases hmax : v 0 = 8
  · exact edge (by norm_num [hmax])
  have hy₁ : -57 ≤ v 1 := by omega
  have hy₂ : v 1 ≤ 57 := by omega
  have hxsq := square_le_of_bounds hx₁ hx₂
  have hysq := square_le_of_bounds hy₁ hy₂
  norm_num at hxsq hysq
  linarith

private lemma restrictRows {n : ℕ} (M : Fin (n+1) → Vec (n+1)) (w : Vec (n+1)) :
    sqLength (applyRows (fun j : Fin n => M j.castSucc) w) ≤ sqLength (applyRows M w) := by
  unfold sqLength
  rw [Fin.sum_univ_castSucc]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma compareShells {n : ℕ} {s : ℝ} {u w : Vec n}
    (hu : shell s u) (hw : shell s w) : 4 * sqLength u ≤ 9 * sqLength w := by
  have hw₀ : 0 ≤ sqLength w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw₁ : (0 : ℝ) ≤ (sqLength w : ℝ) := by exact_mod_cast hw₀
  have h : (4 : ℝ) * (sqLength u : ℝ) ≤ 9 * (sqLength w : ℝ) := by
    linarith [hu.2, hw.1]
  exact_mod_cast h

end Mo287987

open Mo287987

theorem OMA.solution : type_of% @OMA.S_mo_287987.main := by
  constructor
  · refine ⟨2, 1, 4, 7, exampleLaw, exampleMatrix, exampleVector,
      by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, exampleLeft⟩
    · intro i t j
      have hp : (2 : ℝ) ^ (7 : ℝ) = 128 := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      change |(((exampleLaw i).row t j : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (7 : ℝ)
      rw [hp]
      exact exampleEntry i j t
    · intro i
      refine ⟨(0 : Fin 32), ?_, ?_⟩
      · change (0 : ℝ) < 1 / 32
        norm_num
      · funext j
        fin_cases j <;> simp [exampleLaw]
    · norm_num [exampleMatrix, Matrix.det_fin_two]
    · constructor
      · have hp : (2 : ℝ) ^ ((4 : ℝ) + 2) = 64 := by
          rw [show (4 : ℝ) + 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        change shell ((2 : ℝ) ^ ((4 : ℝ) + 2)) exampleVector
        rw [hp]
        norm_num [shell, sqLength, exampleVector, Fin.sum_univ_two]
      · intro i a
        have hp : (2 : ℝ) ^ ((1 : ℝ) + 4) = 32 := by
          rw [show (1 : ℝ) + 4 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        change atom (exampleLaw i) exampleVector a * (2 : ℝ) ^ ((1 : ℝ) + 4) ≤ 1
        rw [hp]
        linarith [exampleAtom i a]
    · norm_num [sqLength, Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleMatrix, exampleVector]
  · intro n A B X
    classical
    let P (rows : Fin n → Vec (n+1)) (u : Vec (n+1)) :=
      poor X A B u ∧ sqLength (applyRows rows u) ≤ (2*((n+1:ℕ):ℤ)^2)^2
    let choose (rows : Fin n → Vec (n+1)) : Vec (n+1) :=
      if h : ∃ u, P rows u then Classical.choose h else 0
    refine ⟨choose, ?_⟩
    intro M w hw hres
    dsimp only
    let rows := fun j : Fin n => M j.castSucc
    have hex : ∃ u, P rows u := ⟨w, hw, (restrictRows M w).trans hres⟩
    have hc : P rows (choose rows) := by
      dsimp only [choose]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    exact ⟨hc.1, hc.2, compareShells hc.1.1 hw.1⟩
