import OMAStatements.S_mo_415025
import Mathlib

namespace OMA.H415025

lemma fact_tendsto (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p])) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) < ε := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
    exact ⟨k, by simpa [zpow_neg, inv_pow] using hk⟩
  refine ⟨p ^ k, fun N hN => ?_⟩
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hk
  have hd : (p : ℤ) ^ k ∣ ((N.factorial : ℕ) : ℤ) := by
    have h1 : p ^ k ∣ N.factorial :=
      (Nat.dvd_factorial (by have := (Fact.out : p.Prime).pos; positivity) le_rfl).trans
        (Nat.factorial_dvd_factorial hN)
    exact_mod_cast h1
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) ((N.factorial : ℕ) : ℤ) k).2 hd
  simpa using this

lemma sum1 (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]) = (N.factorial : ℚ_[p]) - 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast; ring

lemma sum2 (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])
      = (N.factorial : ℚ_[p]) * ((N : ℚ_[p]) - 1) + 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast; ring

end OMA.H415025

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  have h := OMA.H415025.fact_tendsto p
  constructor
  · simp_rw [OMA.H415025.sum1]
    simpa using h.sub_const 1
  · simp_rw [OMA.H415025.sum2]
    have hN : Filter.Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun N : ℕ => ‖((N.factorial : ℕ) : ℚ_[p])‖) Filter.atTop (nhds 0) := by
        simpa using h.norm
      refine squeeze_zero_norm (fun N => ?_) h0
      rw [norm_mul]
      have : ‖((N : ℚ_[p]) - 1)‖ ≤ 1 := by
        have := Padic.norm_int_le_one (p := p) ((N : ℤ) - 1)
        simpa using this
      calc _ ≤ ‖((N.factorial : ℕ) : ℚ_[p])‖ * 1 := by gcongr
        _ = _ := mul_one _
    simpa using hN.add_const 1
