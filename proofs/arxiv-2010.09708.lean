import OMAStatements.S_arxiv_2010_09708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n hn q hq A m hm hA
  have h_mul : q ^ m.val * ∑ a ∈ A, q ^ a.val = ∑ a ∈ A, q ^ a.val := by
    rw [Finset.mul_sum]
    have h1 : ∑ a ∈ A, q ^ m.val * q ^ a.val = ∑ a ∈ A, q ^ (a + m).val := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← pow_add, add_comm m.val a.val, ZMod.val_add]
      conv_lhs => rw [← Nat.div_add_mod (a.val + m.val) n, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
    rw [h1]
    refine Finset.sum_bij (fun a _ => a + m) ?_ ?_ ?_ ?_
    · intro a ha
      exact (hA a).mpr ha
    · intro a₁ _ a₂ _ h
      exact add_right_cancel h
    · intro b hb
      refine ⟨b - m, ?_, sub_add_cancel b m⟩
      have := hA (b - m)
      rw [sub_add_cancel] at this
      exact this.mp hb
    · intro a _
      rfl
  have h_ne : q ^ m.val ≠ 1 := by
    apply hq.pow_ne_one_of_pos_of_lt
    · exact (ZMod.val_eq_zero m).not.mpr hm
    · exact ZMod.val_lt m
  have h_sub : (q ^ m.val - 1) * ∑ a ∈ A, q ^ a.val = 0 := by
    rw [sub_mul, one_mul, h_mul, sub_self]
  exact (mul_eq_zero.mp h_sub).resolve_left (sub_ne_zero.mpr h_ne)
