import OMAStatements.S_mo_123463
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

open Filter

namespace DominantPole

private lemma polynomial_limit {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) :
    Tendsto (fun t : ℝ => (∑ k : Fin m, a k * t ^ k.val) / t ^ (m - 1))
      atTop (nhds (a ⟨m - 1, by omega⟩)) := by
  let j : Fin m := ⟨m - 1, by omega⟩
  have h : ∀ k : Fin m, Tendsto (fun t : ℝ => a k * (t ^ k.val / t ^ (m - 1)))
      atTop (nhds (if k = j then a k else 0)) := by
    intro k
    by_cases hk : k = j
    · subst k
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [j, div_self (pow_ne_zero _ ht.ne'), mul_one]
    · rw [if_neg hk]
      have hlt : k.val < m - 1 := by
        have hne : k.val ≠ m - 1 := fun e => hk (Fin.ext e)
        omega
      simpa only [mul_zero] using
        (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hlt).const_mul (a k)
  simpa only [div_eq_mul_inv, Finset.sum_mul, mul_assoc, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, j] using
    (tendsto_finsetSum Finset.univ fun k _ => h k)

private lemma remainder_limit (n : ℕ) (x C δ : ℝ) (R : ℝ → ℝ) (hδ : 0 < δ)
    (hR : ∀ᶠ t in atTop, |R t| ≤ C * Real.exp ((x - δ) * t)) :
    Tendsto (fun t => R t / (Real.exp (x * t) * t ^ n)) atTop (nhds 0) := by
  have hd : Tendsto (fun t : ℝ => δ * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hδ).2 tendsto_id
  have he : Tendsto (fun t : ℝ => C * Real.exp (-(δ * t))) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hd).const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
  filter_upwards [hR, eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have hp := Real.exp_pos (x * t)
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  rw [Function.comp_apply, abs_div, abs_of_pos (mul_pos hp (pow_pos ht0 n)), div_mul_eq_div_div]
  calc
    _ ≤ |R t| / Real.exp (x * t) :=
      div_le_self (div_nonneg (abs_nonneg _) hp.le) (one_le_pow₀ ht1)
    _ ≤ C * Real.exp ((x - δ) * t) / Real.exp (x * t) :=
      div_le_div_of_nonneg_right ht hp.le
    _ = _ := by rw [mul_div_assoc, ← Real.exp_sub, sub_mul, sub_right_comm, sub_self, zero_sub]

end DominantPole

theorem OMA.solution : type_of% @OMA.S_mo_123463.main := by
  intro m hm x C δ c R hδ hR
  constructor
  · have hp := DominantPole.polynomial_limit hm (fun k => c k / (k.val.factorial : ℝ))
    have hr := DominantPole.remainder_limit (m - 1) x C δ R hδ hR
    simp only [OMA.S_mo_123463.dominantPoleExpansion, add_div,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
    simpa only [add_zero] using hp.add hr
  · intro hc
    exact div_pos hc (by exact_mod_cast Nat.factorial_pos (m - 1))
