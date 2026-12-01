import OMAStatements.S_arxiv_2608_25330

open Matrix OMA.S_arxiv_2608_25330

private theorem det_unscaled {d : ℕ} (a g : ℝ) (x : Fin d → ℝ) :
    (fromBlocks (of fun (_ _ : Unit) => a)
      (of fun _ j => -a * x j)
      (of fun i _ => -a * x i)
      (of fun i j => a * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j)).det =
      a * (-g) ^ d := by
  let A : Matrix Unit Unit ℝ := of fun _ _ => a
  let B : Matrix Unit (Fin d) ℝ := of fun _ j => -a * x j
  let X : Matrix (Fin d) Unit ℝ := of fun i _ => -x i
  let D : Matrix (Fin d) (Fin d) ℝ := (-g) • 1
  -- The lower triangular shear adds multiples of the first row.
  have hfactor :
      fromBlocks A B (of fun i _ => -a * x i)
        (of fun i j => a * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j) =
      fromBlocks 1 0 X 1 * fromBlocks A B 0 D := by
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    congr 1
    · ext i j
      simp [X, A, Matrix.mul_apply, mul_comm]
    · ext i j
      simp [X, B, D, Matrix.mul_apply, sub_eq_add_neg, mul_assoc]
      ring
  change (fromBlocks A B _ _).det = _
  rw [hfactor, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
  simp only [det_one, one_mul]
  simp only [A, det_unique, of_apply, D, det_smul, det_one, Fintype.card_fin, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25330.main := by
  intro d _ β x₁ x hg
  let g := parabolicHeight x₁ x
  change 0 < g at hg
  change (hessianEntries β g x).det =
    (-1 : ℝ) ^ d * (β - 1) * β ^ (d + 1) * g ^ (((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1)
  have hpower : (g ^ (β - 2)) ^ (d + 1) * g ^ d =
      g ^ (((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1) := by
    rw [← Real.rpow_mul_natCast hg.le, ← Real.rpow_natCast g d, ← Real.rpow_add hg,
      Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  calc
    _ = (-1 : ℝ) ^ d * (β - 1) * β ^ (d + 1) * ((g ^ (β - 2)) ^ (d + 1) * g ^ d) := by
      rw [hessianEntries, det_smul, det_unscaled, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin, Nat.add_comm 1 d, show -g = (-1 : ℝ) * g by ring]
      simp only [mul_pow]
      ring
    _ = _ := by rw [hpower]
