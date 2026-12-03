import OMAStatements.S_arxiv_1902_07301
import Mathlib

open scoped BigOperators Function

section Helpers

open OMA.S_arxiv_1902_07301

private lemma minimal_not_mem_iff_maximal_mem_row {P : Type} [PartialOrder P]
    (I : LowerSet P) (p : P) :
    Minimal (· ∉ I) p ↔ Maximal (· ∈ row I) p := by
  constructor
  · rintro ⟨hp_not, hp_min⟩
    refine ⟨subset_lowerClosure (by exact hp_not |> fun h => ⟨h, hp_min⟩), ?_⟩
    rintro x hx hpx
    rw [row, mem_lowerClosure] at hx
    rcases hx with ⟨q, ⟨hq_not, hq_min⟩, hxq⟩
    have hqp : q ≤ p := hq_min hp_not (hpx.trans hxq)
    exact hxq.trans hqp
  · rintro ⟨hp_row, hp_max⟩
    rw [row, mem_lowerClosure] at hp_row
    rcases hp_row with ⟨q, hq_min, hpq⟩
    have hq_row : q ∈ row I := subset_lowerClosure hq_min
    have hqp : q ≤ p := hp_max hq_row hpq
    have hpq_eq : p = q := le_antisymm hpq hqp
    subst hpq_eq
    exact hq_min

private lemma enter_eq_leave_row {P : Type} [PartialOrder P]
    (p : P) (I : LowerSet P) :
    enter p I = leave p (row I) := by
  classical
  simp only [enter, leave]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((minimal_not_mem_iff_maximal_mem_row I p).mp h1) h2
  · exact absurd ((minimal_not_mem_iff_maximal_mem_row I p).mpr h2) h1
  · rfl

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  classical
  intro P _ _ δ hCDE I k hk hper
  open OMA.S_arxiv_1902_07301 in
  let w : LowerSet P → ℝ := fun J =>
    ∑ i ∈ Finset.range k, if (row^[i]) I = J then (1 : ℝ) else 0
  have hw_nonneg : ∀ J, 0 ≤ w J := by
    intro J
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs <;> norm_num
  have hsum_mul : ∀ f : LowerSet P → ℝ,
      (∑ J : LowerSet P, w J * f J) = ∑ i ∈ Finset.range k, f ((row^[i]) I) := by
    intro f
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hsum_w : (∑ J : LowerSet P, w J) = (k : ℝ) := by
    have h := hsum_mul (fun _ => (1 : ℝ))
    simpa using h
  have hbal : ∀ p : P,
      (∑ J : LowerSet P, w J * enter p J) = ∑ J : LowerSet P, w J * leave p J := by
    intro p
    rw [hsum_mul (enter p), hsum_mul (leave p)]
    have h1 : (∑ i ∈ Finset.range k, enter p ((row^[i]) I)) =
        ∑ i ∈ Finset.range k, leave p ((row^[i + 1]) I) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [enter_eq_leave_row, Function.iterate_succ_apply']
    rw [h1]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Function.iterate_zero, id_eq] at hper ⊢
    rw [hper, add_comm]
  have hmain := hCDE w hw_nonneg hbal
  rw [hsum_mul downDegree, hsum_w, mul_comm] at hmain
  exact hmain
