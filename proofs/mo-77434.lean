import OMAStatements.S_mo_77434

open OMA.S_mo_77434

-- adapted from `rot_dist` in proofs/Erdos604.erdos_604.variants.average.R2.H2.lean
private lemma rotation_preserves_squares (x y c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c * x + s * y) ^ 2 + (-s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * h

private lemma crossBlock_preserves_squares (x y z w c s u v : ℝ)
    (hleft : c ^ 2 + s ^ 2 = 1) (hright : u ^ 2 + v ^ 2 = 1) :
    crossBlock x y z w c s u v = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  -- Apply the right rotation to each row, then the left rotation to each column.
  have row (p q : ℝ) : (p * u + q * v) ^ 2 + (-p * v + q * u) ^ 2 = p ^ 2 + q ^ 2 := by
    simpa only [mul_comm u p, mul_comm v q, neg_mul, mul_comm v p, mul_comm u q]
      using rotation_preserves_squares p q u v hright
  unfold crossBlock
  rw [add_assoc (_ + _) _ _, row, row]
  linear_combination rotation_preserves_squares x z c s hleft +
    rotation_preserves_squares y w c s hleft

theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hleft hright h₁ h₂
  dsimp only
  rw [h₁, h₂, crossBlock_preserves_squares x y z w c s u v hleft hright]
  ring
