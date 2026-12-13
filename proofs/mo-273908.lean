import OMAStatements.S_mo_273908
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_273908.main := by
  constructor
  · intro E _ _ n p A B hn hp
    have h : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const B).const_add A
    have hg : HasDerivAt (fun t : ℝ => (n : ℝ) + ‖A + t • B‖ ^ 2)
        (2 * inner ℝ A B) 0 := by
      simpa using h.norm_sq.const_add (n : ℝ)
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos : (n : ℝ) + ‖A + (0 : ℝ) • B‖ ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg hn' (sq_nonneg _)).ne'
    have hd := (hg.rpow_const (p := p / 2) (Or.inl hpos)).const_mul (1 / p)
    simp only [zero_smul, add_zero] at hd
    convert hd using 1
    all_goals first | rfl | (field_simp <;> ring)
  · intro E _ _ x w hx
    constructor
    · intro h
      have ht : inner ℝ x (w - inner ℝ w x • x) = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hx, one_pow, mul_one, real_inner_comm w x, sub_self]
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [inner_sub_left, real_inner_smul_left, h _ ht, ht, mul_zero, sub_zero]
    · intro h v hv
      calc
        inner ℝ w v = inner ℝ (inner ℝ w x • x) v := congrArg (fun u => inner ℝ u v) h
        _ = 0 := by rw [real_inner_smul_left, hv, mul_zero]
