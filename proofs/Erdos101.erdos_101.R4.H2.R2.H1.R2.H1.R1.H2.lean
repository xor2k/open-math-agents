import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1
open EuclideanGeometry MvPolynomial

set_option maxHeartbeats 1000000 in
open Classical in
lemma erdos101_iteratedFiberCover
    (α : Type) (G : Finset ℝ² → Finset α → Prop)
    (S : Finset ℝ² → α → Finset ℝ²)
    (hered : ∀ V A B, G V A → B ⊆ A → G V B)
    (hfour : ∀ V A, G V A → ∀ a ∈ A, (S V a).card = 4)
    (capture : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ V A, N ≤ V.card → G V A → ε * (V.card : ℝ) ^ 2 ≤ A.card →
      ∀ f : α → ℝ², (∀ a ∈ A, f a ∈ S V a) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * A.card ≤ (A.filter (fun a => eval (fun j => f a j) F = 0)).card) :
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ V A, N ≤ V.card → G V A → ε * (V.card : ℝ) ^ 2 ≤ A.card →
      ∀ T : α → Finset ℝ², (∀ a ∈ A, T a ⊆ S V a) →
      (∀ a ∈ A, (T a).card ≤ n) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * A.card ≤ (A.filter (fun a => ∀ p ∈ T a, eval (fun j => p j) F = 0)).card := by
  intro n
  induction n with
  | zero =>
    intro ε hε
    refine ⟨0, 1, zero_lt_one, 0, ?_⟩
    intro V A hN hGA hdense T hTsub hTcard
    refine ⟨1, one_ne_zero, by simp, ?_⟩
    rw [one_mul, Nat.cast_le]
    apply Finset.card_le_card
    intro a ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    intro p hp
    have hpos : 0 < (T a).card := Finset.card_pos.mpr ⟨p, hp⟩
    exact (Nat.not_lt_zero _ (hpos.trans_le (hTcard a ha))).elim
  | succ n ih =>
    intro ε hε
    obtain ⟨d₁, c₁, hc₁, N₁, h₁⟩ := capture ε hε
    obtain ⟨d₂, c₂, hc₂, N₂, h₂⟩ := ih (c₁ * ε) (mul_pos hc₁ hε)
    refine ⟨d₁ + d₂, c₂ * c₁, mul_pos hc₂ hc₁, max N₁ N₂, ?_⟩
    intro V A hN hGA hdense T hTsub hTcard
    have hchoose : ∀ a : α, ∃ p : ℝ²,
        a ∈ A → p ∈ S V a ∧ ((T a).Nonempty → p ∈ T a) := by
      intro a
      by_cases ha : a ∈ A
      · by_cases ht : (T a).Nonempty
        · obtain ⟨p, hp⟩ := ht
          exact ⟨p, fun _ => ⟨hTsub a ha hp, fun _ => hp⟩⟩
        · have hs : (S V a).Nonempty := by
            apply Finset.card_pos.mp
            rw [hfour V A hGA a ha]
            exact Nat.zero_lt_succ 3
          obtain ⟨p, hp⟩ := hs
          exact ⟨p, fun _ => ⟨hp, fun h => (ht h).elim⟩⟩
      · exact ⟨0, fun h => (ha h).elim⟩
    let f : α → ℝ² := fun a => Classical.choose (hchoose a)
    have hf : ∀ a ∈ A, f a ∈ S V a ∧ ((T a).Nonempty → f a ∈ T a) :=
      fun a => Classical.choose_spec (hchoose a)
    obtain ⟨P, hP, hdP, hcP⟩ :=
      h₁ V A ((le_max_left N₁ N₂).trans hN) hGA hdense f
        (fun a ha => (hf a ha).1)
    let B := A.filter (fun a => eval (fun j => f a j) P = 0)
    have hBsub : B ⊆ A := Finset.filter_subset _ _
    have hBzero : ∀ a ∈ B, eval (fun j => f a j) P = 0 := by
      intro a ha
      change a ∈ A.filter (fun b => eval (fun j => f b j) P = 0) at ha
      exact (Finset.mem_filter.mp ha).2
    have hcB : c₁ * (A.card : ℝ) ≤ (B.card : ℝ) := hcP
    have hdB : (c₁ * ε) * (V.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hdense hc₁.le).trans hcB
    let U : α → Finset ℝ² := fun a => (T a).erase (f a)
    have hUsub : ∀ a ∈ B, U a ⊆ S V a := by
      intro a ha p hp
      change p ∈ (T a).erase (f a) at hp
      exact hTsub a (hBsub ha) (Finset.mem_erase.mp hp).2
    have hUcard : ∀ a ∈ B, (U a).card ≤ n := by
      intro a ha
      by_cases ht : (T a).Nonempty
      · have hlt : (U a).card < (T a).card :=
          Finset.card_erase_lt_of_mem ((hf a (hBsub ha)).2 ht)
        exact Nat.le_of_lt_succ (hlt.trans_le (hTcard a (hBsub ha)))
      · have he : T a = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        simp [U, he]
    obtain ⟨Q, hQ, hdQ, hcQ⟩ :=
      h₂ V B ((le_max_right N₁ N₂).trans hN) (hered V A B hGA hBsub)
        hdB U hUsub hUcard
    refine ⟨P * Q, mul_ne_zero hP hQ, ?_, ?_⟩
    · exact (MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hdP hdQ)
    · have hsub :
          (B.filter (fun a => ∀ p ∈ U a, eval (fun j => p j) Q = 0)) ⊆
            (A.filter (fun a => ∀ p ∈ T a, eval (fun j => p j) (P * Q) = 0)) := by
        intro a ha
        obtain ⟨haB, hQa⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨hBsub haB, ?_⟩
        intro p hp
        rw [MvPolynomial.eval_mul]
        by_cases heq : p = f a
        · rw [heq, hBzero a haB, zero_mul]
        · have hpU : p ∈ U a := Finset.mem_erase.mpr ⟨heq, hp⟩
          rw [hQa p hpU, mul_zero]
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hcB hc₂.le).trans
        (hcQ.trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R1.H2 := by
  unfold H2
  intro α G S hered hfour capture ε hε
  obtain ⟨d, c, hc, N, h⟩ :=
    erdos101_iteratedFiberCover α G S hered hfour capture 4 ε hε
  refine ⟨d, c, hc, N, ?_⟩
  intro V A hN hGA hdense
  apply h V A hN hGA hdense (S V)
  · intro a ha p hp
    exact hp
  · intro a ha
    exact (hfour V A hGA a ha).le
