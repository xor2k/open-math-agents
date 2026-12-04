import OMAStatements.S_arxiv_2004_12605

open OMA.S_arxiv_2004_12605

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12605.main := by
  intro G inst p hp x y
  dsimp only
  intro h
  let z := rightCommutator x y
  change Commute z y at h
  change rightCommutator x (y ^ p) =
      ((List.range p).map fun i => (y ^ i)⁻¹ * z * y ^ i).prod ∧
    ((List.range p).map fun i => (y ^ i)⁻¹ * z * y ^ i).prod = z ^ p
  have hconj (n : ℕ) : (y ^ n)⁻¹ * z * y ^ n = z := by
    rw [mul_assoc, (h.pow_right n).eq, ← mul_assoc, inv_mul_cancel, one_mul]
  have hcomm (n : ℕ) : rightCommutator x (y ^ n) = z ^ n := by
    induction n with
    | zero => simp [rightCommutator]
    | succ n ih =>
      calc
        rightCommutator x (y ^ (n + 1)) =
            rightCommutator x (y ^ n) * ((y ^ n)⁻¹ * z * y ^ n) := by
          rw [pow_succ' y n]
          dsimp [rightCommutator, z]
          group
        _ = z ^ (n + 1) := by rw [ih, hconj, pow_succ]
  have hprod (n : ℕ) :
      ((List.range n).map fun i => (y ^ i)⁻¹ * z * y ^ i).prod = z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [hconj, pow_succ]
  exact ⟨(hcomm p).trans (hprod p).symm, hprod p⟩
