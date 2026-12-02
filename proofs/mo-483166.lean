import OMAStatements.S_mo_483166
import Mathlib

open OMA.S_mo_483166 in
theorem OMA.solution : type_of% @OMA.S_mo_483166.main := by
  intro μ₀ hadd huniv hfin h01 A hA
  unfold mu at hA
  set f : ℕ → ℝ := fun n => A.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1) with hf
  set g : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 2) with hg
  have gs : Summable g := by
    have : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_two
    refine (this.mul_left ((1/2:ℝ)^2)).congr (fun n => ?_)
    simp only [hg]; ring
  have gsum : ∑' n, g n = 1 / 2 := by
    have : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n+2) = (1/2)^2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
      rw [← tsum_mul_left]; congr 1; ext n; ring
    rw [hg]; simp only
    rw [this, tsum_geometric_two]; norm_num
  have f0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]; apply Set.indicator_nonneg; intro m _; positivity
  have fg : ∀ n, f n ≤ g n := fun n => by
    simp only [hf, hg]
    by_cases h : (n+1) ∈ A
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; positivity
  have fs : Summable f := Summable.of_nonneg_of_le f0 fg gs
  rcases h01 A with h | h
  · -- μ₀ A = 0
    rw [h] at hA
    have hS : ∑' n, f n = 1 / 2 := by linarith
    have all : ∀ n, (n+1) ∈ A := by
      intro n
      by_contra hn
      have hlt : f n < g n := by
        simp only [hf, hg]
        rw [Set.indicator_of_notMem hn]; positivity
      have := Summable.tsum_lt_tsum fg hlt fs gs
      linarith
    have hfinc : Aᶜ.Finite := by
      apply (Set.finite_singleton (0:ℕ)).subset
      intro x hx
      by_contra hx0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      exact hx (all k)
    have := hadd A Aᶜ disjoint_compl_right
    rw [Set.union_compl_self, huniv, h, hfin _ hfinc] at this
    norm_num at this
  · rw [h] at hA
    have hS : ∑' n, f n = 0 := by linarith
    have hz := (hasSum_zero_iff_of_nonneg f0).1 (hS ▸ fs.hasSum)
    have hfinA : A.Finite := by
      apply (Set.finite_singleton (0:ℕ)).subset
      intro x hx
      by_contra hx0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      have h1 := congrFun hz k
      simp only [hf] at h1
      rw [Set.indicator_of_mem hx, Pi.zero_apply] at h1
      have h2 : (0:ℝ) < (1/2)^(k.succ+1) := by positivity
      linarith
    have := hfin A hfinA
    linarith
