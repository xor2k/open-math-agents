import OMAStatements.S_mo_423858
import Mathlib.Tactic.Ring

open OMA.S_mo_423858

namespace BandProof

private lemma exp_mem (a b : ℝ) :
    (fun k : ℕ => Real.exp (-a * k)) ∈ analyticBand b ↔ b < a := by
  change Summable (fun k : ℕ => |Real.exp (-a * k)| * Real.exp (b * k)) ↔ b < a
  have h (k : ℕ) : -a * k + b * k = (k : ℝ) * (b - a) := by ring
  simp only [abs_of_pos (Real.exp_pos _), ← Real.exp_add, h,
    Real.summable_exp_nat_mul_iff, sub_neg]

end BandProof

theorem OMA.solution : type_of% @OMA.S_mo_423858.main := by
  constructor
  · intro X _ _ _ _ _ E hc hp hu hB
    obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hc hu
    apply hp n
    rw [(E n).eq_top_of_nonempty_interior' hn]
    rfl
  · intro n
    have h : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (add_lt_add_right one_lt_two _)
    constructor
    · intro c hc
      unfold analyticBand at *
      simp only [Set.mem_setOf_eq] at hc ⊢
      refine hc.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg k)))
        (abs_nonneg _)
    · exact ⟨_, (BandProof.exp_mem _ _).mpr h,
        fun hc => (lt_irrefl _) ((BandProof.exp_mem _ _).mp hc)⟩
