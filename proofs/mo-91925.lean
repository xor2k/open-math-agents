import OMAStatements.S_mo_91925

open OMA.S_mo_91925
open Matrix Kronecker
open scoped BigOperators

lemma OMA.mo91925_trace_last
    {K P I : Type} [Field K] [Fintype P] [Fintype I]
    [DecidableEq P] [DecidableEq I]
    (M : Matrix (P × I) (P × I) K)
    (h : Matrix I I K) (R : Matrix (I × I) (I × I) K) (τ : K)
    (hlocal : ∀ i j, (∑ a, ∑ b, h a b * R (j, b) (i, a)) =
      if i = j then τ else 0) :
    ((M ⊗ₖ h) * last R).trace = τ * M.trace := by
  have hentry (x y : P × I) :
      (∑ a : I, ∑ b : I, (M x y * h a b) * last R (y, b) (x, a)) =
        if y = x then τ * M x x else 0 := by
    by_cases hp : y.1 = x.1
    · calc
        (∑ a : I, ∑ b : I, (M x y * h a b) * last R (y, b) (x, a)) =
            M x y * (∑ a : I, ∑ b : I, h a b * R (y.2, b) (x.2, a)) := by
          simp only [last, if_pos hp, Finset.mul_sum, mul_assoc]
        _ = M x y * (if x.2 = y.2 then τ else 0) :=
          congrArg (fun z => M x y * z) (hlocal x.2 y.2)
        _ = (if y = x then τ * M x x else 0) := by
          by_cases hi : x.2 = y.2
          · have hy : y = x := Prod.ext hp hi.symm
            subst y
            simp [mul_comm]
          · have hy : y ≠ x := fun e => hi (congrArg Prod.snd e.symm)
            simp [hi, hy]
    · have hy : y ≠ x := fun e => hp (congrArg Prod.fst e)
      simp [last, hp, hy]
  calc
    ((M ⊗ₖ h) * last R).trace =
        ∑ x : P × I, ∑ a : I, ∑ y : P × I, ∑ b : I,
          (M x y * h a b) * last R (y, b) (x, a) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Matrix.kronecker_apply]
    _ = ∑ x : P × I, ∑ y : P × I, ∑ a : I, ∑ b : I,
          (M x y * h a b) * last R (y, b) (x, a) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ x : P × I, ∑ y : P × I, if y = x then τ * M x x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact hentry x y
    _ = τ * M.trace := by
      simp only [Fintype.sum_ite_eq', Matrix.trace, Matrix.diag_apply, Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_91925.main := by
  intro K P I fieldK fintP fintI decP decI h R τ hlocal H A B hcomm
  constructor
  · calc
      (H * (A * B)).trace = ((H * A) * B).trace := by rw [mul_assoc]
      _ = ((B * H) * A).trace := Matrix.trace_mul_cycle H A B
      _ = (H * (B * A)).trace := by rw [hcomm, mul_assoc]
  · rw [← mul_assoc, ← Matrix.mul_kronecker_mul H A h (1 : Matrix I I K), mul_one]
    exact OMA.mo91925_trace_last (H * A) h R τ hlocal
