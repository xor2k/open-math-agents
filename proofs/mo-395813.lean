import OMAStatements.S_mo_395813
import Mathlib

open Metric

namespace OMA.H395813

lemma proper_part {E : Type*} [MetricSpace E] [ProperSpace E] (c : ℕ → E) (r : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ r n)
    (h : ∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) :
    (⋂ n, closedBall (c n) (r n)).Nonempty := by
  have hanti : Antitone (fun n => closedBall (c n) (r n)) :=
    antitone_nat_of_succ_le h
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closedBall (c n) (r n)) h
    (fun n => ⟨c n, mem_closedBall_self (h0 n)⟩)
    (isCompact_closedBall _ _) (fun n => Metric.isClosed_closedBall)

lemma rat_part : ¬ (∀ (c : ℕ → ℚ) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
      (∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) →
        (⋂ n, closedBall (c n) (r n)).Nonempty) := by
  intro H
  have hs : (0 : ℝ) < √2 := by positivity
  have hex : ∀ n : ℕ, ∃ q : ℚ, √2 - (1/2) ^ n / 4 < q ∧ (q : ℝ) < √2 := fun n =>
    exists_rat_btwn (by have : (0:ℝ) < (1/2) ^ n / 4 := by positivity
                        linarith)
  choose c hc1 hc2 using hex
  have hr : ∀ n : ℕ, (0:ℝ) ≤ 3 * (1/2) ^ n := fun n => by positivity
  have hnest : ∀ n, closedBall (c (n + 1)) (3 * (1/2) ^ (n+1)) ⊆ closedBall (c n) (3 * (1/2) ^ n) := by
    intro n x hx
    rw [mem_closedBall, Rat.dist_eq] at hx ⊢
    have e1 := hc1 n
    have e2 := hc2 n
    have e3 := hc1 (n+1)
    have e4 := hc2 (n+1)
    have hp : (1/2:ℝ) ^ (n+1) = (1/2) ^ n / 2 := by rw [pow_succ]; ring
    have hpos : (0:ℝ) < (1/2) ^ n := by positivity
    rw [hp] at e3 hx
    rw [abs_le] at hx ⊢
    constructor <;> push_cast at * <;> linarith [hx.1, hx.2]
  obtain ⟨q, hq⟩ := H c (fun n => 3 * (1/2) ^ n) hr hnest
  rw [Set.mem_iInter] at hq
  have hq' : ∀ n : ℕ, |(q:ℝ) - √2| ≤ 4 * (1/2) ^ n := by
    intro n
    have := hq n
    rw [mem_closedBall, Rat.dist_eq] at this
    have e1 := hc1 n
    have e2 := hc2 n
    rw [abs_le] at this ⊢
    push_cast at this
    have hpos : (0:ℝ) < (1/2) ^ n := by positivity
    constructor <;> linarith [this.1, this.2]
  have hz : |(q:ℝ) - √2| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity) (show (1/2:ℝ) < 1 by norm_num)
    have := hq' n
    linarith
  have : (q:ℝ) = √2 := by
    have := abs_eq_zero.mp hz
    linarith
  have hirr : Irrational √2 := irrational_sqrt_two
  exact hirr ⟨q, this⟩

end OMA.H395813

theorem OMA.solution : type_of% @OMA.S_mo_395813.main :=
  ⟨fun c r h0 h => OMA.H395813.proper_part c r h0 h,
   fun c r h0 h => OMA.H395813.proper_part c r h0 h, OMA.H395813.rat_part⟩
