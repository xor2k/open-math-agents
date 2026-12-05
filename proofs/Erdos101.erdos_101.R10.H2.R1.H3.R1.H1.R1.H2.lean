import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Averaging over ordered pairs of distinct vertices in dense subsets. -/

open OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1

lemma erdos101_offDiag_card_lower {α : Type} (S : Finset α) (x : ℝ)
    (hx : 2 ≤ x) (hS : x ≤ (S.card : ℝ)) :
    x ^ 2 / 2 ≤ (S.offDiag.card : ℝ) := by
  have hx0 : 0 ≤ x / 2 := by linarith only [hx]
  have hhalf : x / 2 ≤ (S.card : ℝ) - 1 := by linarith only [hx, hS]
  calc
    x ^ 2 / 2 = x * (x / 2) := by ring
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) :=
      mul_le_mul hS hhalf hx0 (Nat.cast_nonneg _)
    _ = (S.offDiag.card : ℝ) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self S.card), Nat.cast_mul]
      ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H2 := by
  unfold H2
  intro a ha
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / a)
  have hb : 0 < a ^ 3 / 4 := div_pos (pow_pos ha 3) (by norm_num)
  refine ⟨a ^ 3 / 4, hb, N, ?_⟩
  intro α β _ _ U D W hNU hD hW
  classical
  let u : ℝ := U.card
  have hNU' : (N : ℝ) ≤ u := by
    dsimp [u]
    exact_mod_cast hNU
  have hu : 0 < u :=
    lt_of_lt_of_le (div_pos (by norm_num) ha) (hN.trans hNU')
  have hlarge : 2 ≤ a * u := by
    calc
      2 ≤ u * a := (div_le_iff₀ ha).mp (hN.trans hNU')
      _ = a * u := mul_comm _ _
  let r : β → α × α → Prop := fun n p => p ∈ (W n).offDiag
  have hlower : ∀ n ∈ D, (a * u) ^ 2 / 2 ≤
      ((Finset.bipartiteAbove r U.offDiag n).card : ℝ) := by
    intro n hn
    have hset : Finset.bipartiteAbove r U.offDiag n = (W n).offDiag := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_bipartiteAbove, r]
      exact ⟨fun hp => hp.2, fun hp => ⟨Finset.offDiag_mono (hW n hn).1 hp, hp⟩⟩
    rw [hset]
    exact erdos101_offDiag_card_lower (W n) (a * u) hlarge (hW n hn).2
  by_contra hnone
  have hupper : ∀ p ∈ U.offDiag,
      ((Finset.bipartiteBelow r D p).card : ℝ) ≤ a ^ 3 / 4 * u ^ 2 := by
    intro p hp
    obtain ⟨hp₁, hp₂, hne⟩ := Finset.mem_offDiag.mp hp
    have hset : Finset.bipartiteBelow r D p =
        D.filter (fun n => p.1 ∈ W n ∧ p.2 ∈ W n) := by
      apply Finset.ext
      intro n
      simp only [Finset.mem_bipartiteBelow, Finset.mem_filter, r, Finset.mem_offDiag]
      constructor
      · rintro ⟨hn, hpW, hqW, _⟩
        exact ⟨hn, hpW, hqW⟩
      · rintro ⟨hn, hpW, hqW⟩
        exact ⟨hn, hpW, hqW, hne⟩
    rw [hset]
    exact le_of_lt (lt_of_not_ge (fun h => hnone ⟨p.1, hp₁, p.2, hp₂, hne, h⟩))
  have hcount : (D.card : ℝ) * ((a * u) ^ 2 / 2) ≤
      (U.offDiag.card : ℝ) * (a ^ 3 / 4 * u ^ 2) := by
    simpa only [nsmul_eq_mul] using
      (Finset.card_nsmul_le_card_nsmul r (s := D) (t := U.offDiag) hlower hupper)
  have hU : (U.offDiag.card : ℝ) ≤ u ^ 2 := by
    have h : U.offDiag.card ≤ U.card * U.card := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    change (U.offDiag.card : ℝ) ≤ (U.card : ℝ) ^ 2
    rw [pow_two, ← Nat.cast_mul]
    exact_mod_cast h
  have hle : (a * u ^ 2) * ((a * u) ^ 2 / 2) ≤ u ^ 2 * (a ^ 3 / 4 * u ^ 2) :=
    (mul_le_mul_of_nonneg_right hD (by positivity)).trans
      (hcount.trans (mul_le_mul_of_nonneg_right hU (by positivity)))
  have hpos : 0 < a ^ 3 * u ^ 4 := mul_pos (pow_pos ha 3) (pow_pos hu 4)
  have hlt : u ^ 2 * (a ^ 3 / 4 * u ^ 2) < (a * u ^ 2) * ((a * u) ^ 2 / 2) := by
    calc
      _ = (a ^ 3 * u ^ 4) / 4 := by ring
      _ < (a ^ 3 * u ^ 4) / 2 := by linarith only [hpos]
      _ = _ := by ring
  exact (not_lt_of_ge hle) hlt
