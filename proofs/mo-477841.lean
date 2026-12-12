import OMAStatements.S_mo_477841
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

namespace OMA.S_mo_477841.Helper

open Filter

lemma half_factorial (n : ℕ) :
    pochhammer (1 / 2) n * (n.factorial : ℂ) =
      ((2 * n).factorial : ℂ) / (4 : ℂ) ^ n := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    have step : pochhammer (1 / 2) (n + 1) =
        pochhammer (1 / 2) n * (1 / 2 + (n : ℂ)) := by
      simp only [pochhammer, Finset.prod_range_succ]
    rw [step, Nat.factorial_succ, Nat.cast_mul,
      mul_comm (↑(n + 1 : ℕ) : ℂ) (↑n.factorial), mul_mul_mul_comm, ih,
      show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

lemma half_term (w : ℂ) (n : ℕ) :
    (-w ^ 2 / 4) ^ n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) =
      (-1 : ℂ) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ) := by
  rw [half_factorial, show -w ^ 2 / 4 = ((-1 : ℂ) * w ^ 2) / 4 by ring,
    div_pow, mul_pow, ← pow_mul, div_div_div_cancel_right₀ (pow_ne_zero n (by norm_num))]

lemma scaled_term (a w : ℂ) (ha : a ≠ 0) (n : ℕ) :
    pochhammer a n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) *
        (-w ^ 2 / (4 * a)) ^ n =
      (∏ j ∈ Finset.range n, (1 + (j : ℂ) / a)) *
        ((-1 : ℂ) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ)) := by
  have hp : pochhammer a n / a ^ n = ∏ j ∈ Finset.range n, (1 + (j : ℂ) / a) := by
    have hpow : a ^ n = ∏ _j ∈ Finset.range n, a := by
      rw [Finset.prod_const, Finset.card_range]
    rw [pochhammer, hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [add_div, div_self ha]
  rw [← hp, ← half_term, show -w ^ 2 / (4 * a) = (-w ^ 2 / 4) / a by ring, div_pow]
  ring

lemma prod_limit (n : ℕ) :
    Tendsto (fun a : ℂ => ∏ j ∈ Finset.range n, (1 + (j : ℂ) / a))
      (cocompact ℂ) (nhds 1) := by
  have hi : Tendsto (fun a : ℂ => a⁻¹) (cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hj (j : ℕ) : Tendsto (fun a : ℂ => 1 + (j : ℂ) / a)
      (cocompact ℂ) (nhds 1) := by
    simpa [div_eq_mul_inv] using (hi.const_mul (j : ℂ)).const_add (1 : ℂ)
  simpa using tendsto_finsetProd (Finset.range n) (fun j _ => hj j)

lemma prod_bound (a : ℂ) (ha : 1 ≤ ‖a‖) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, (1 + (j : ℂ) / a)‖ ≤ (n.factorial : ℝ) := by
  have hf : (∏ j ∈ Finset.range n, (1 + (j : ℝ))) = (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  rw [norm_prod, ← hf]
  refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
  calc
    ‖1 + (j : ℂ) / a‖ ≤ ‖(1 : ℂ)‖ + ‖(j : ℂ) / a‖ := norm_add_le _ _
    _ = 1 + (j : ℝ) / ‖a‖ := by simp
    _ ≤ 1 + (j : ℝ) := add_le_add_right (div_le_self (Nat.cast_nonneg j) ha) _

lemma hyp_limit (w : ℂ) :
    Tendsto (fun a : ℂ => hyp1F1 a (1 / 2) (-w ^ 2 / (4 * a)))
      (cocompact ℂ) (nhds (Complex.cos w)) := by
  have he : ∀ᶠ a : ℂ in cocompact ℂ, 1 ≤ ‖a‖ ∧ a ≠ 0 := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)] with a ha
    exact ⟨ha, norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ha)⟩
  rw [Complex.cos_eq_tsum]
  refine tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (‖w‖ ^ 2)) ?_ ?_
  · intro n
    have ht := (prod_limit n).mul_const
      ((-1 : ℂ) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ))
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [he] with a ha
    exact (scaled_term a w ha.2 n).symm
  · filter_upwards [he] with a ha
    intro n
    have hs : (n.factorial : ℝ) * (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
      rw [two_mul]
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (n + n))
        (Nat.factorial_mul_factorial_dvd_factorial_add n n)
    have hpos (k : ℕ) : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [scaled_term a w ha.2 n, norm_mul]
    have hn : ‖(-1 : ℂ) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ)‖ =
        (‖w‖ ^ 2) ^ n / ((2 * n).factorial : ℝ) := by
      simp [norm_pow, pow_mul]
    rw [hn]
    refine (mul_le_mul_of_nonneg_right (prod_bound a ha.1 n) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (hpos (2 * n)) (hpos n), mul_comm (n.factorial : ℝ),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)

end OMA.S_mo_477841.Helper

open OMA.S_mo_477841 OMA.S_mo_477841.Helper

theorem OMA.solution : type_of% @OMA.S_mo_477841.main := by
  intro w
  refine ⟨?_, hyp_limit w⟩
  rw [hyp0F1, Complex.cos_eq_tsum]
  exact tsum_congr (half_term w)
