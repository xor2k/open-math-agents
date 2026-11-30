import OMAStatements.S_mo_412499
import Mathlib

namespace OMA.P_mo_412499
open OMA.S_mo_412499 Finset

theorem upper {n : ℕ} : ∀ (rs : List (Finset (Fin n))) (avail : Finset (Fin n)),
    checks rs avail ≤ n * ∑ j ∈ range rs.length, avail.card.descFactorial j := by
  intro rs
  induction rs with
  | nil => intro avail; simp [checks]
  | cons r rs ih =>
    intro avail
    have hsum : ∑ c ∈ r ∩ avail, checks rs (avail.erase c) ≤
        (r ∩ avail).card * (n * ∑ j ∈ range rs.length, (avail.card - 1).descFactorial j) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply sum_le_sum
      intro c hc
      have := ih (avail.erase c)
      rwa [card_erase_of_mem (mem_inter.mp hc).2] at this
    have hr : r.card ≤ n := (card_le_univ r).trans (by simp)
    have hra : (r ∩ avail).card ≤ avail.card := card_le_card inter_subset_right
    simp only [checks]
    rw [List.length_cons, sum_range_succ', Nat.descFactorial_zero]
    rcases Nat.eq_zero_or_pos avail.card with h0 | hpos
    · rw [h0] at hra
      have : (r ∩ avail).card = 0 := by omega
      rw [this, zero_mul] at hsum
      calc r.card + ∑ c ∈ r ∩ avail, checks rs (avail.erase c) ≤ n := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    · obtain ⟨a, ha⟩ : ∃ a, avail.card = a + 1 := ⟨avail.card - 1, by omega⟩
      rw [ha] at hra hsum ⊢
      simp only [Nat.add_sub_cancel] at hsum
      simp only [Nat.succ_descFactorial_succ, ← Finset.mul_sum]
      set X := ∑ j ∈ range rs.length, a.descFactorial j
      have h2 : (r ∩ avail).card * (n * X) ≤ (a + 1) * (n * X) := Nat.mul_le_mul_right _ hra
      nlinarith

theorem exact_rep {n : ℕ} : ∀ (L : ℕ) (avail : Finset (Fin n)),
    checks (List.replicate L (univ : Finset (Fin n))) avail =
      n * ∑ j ∈ range L, avail.card.descFactorial j := by
  intro L
  induction L with
  | zero => intro avail; simp [checks]
  | succ L ih =>
    intro avail
    rw [List.replicate_succ]
    simp only [checks, univ_inter, card_univ, Fintype.card_fin]
    have hsum : ∑ c ∈ avail, checks (List.replicate L (univ : Finset (Fin n))) (avail.erase c) =
        avail.card * (n * ∑ j ∈ range L, (avail.card - 1).descFactorial j) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply sum_congr rfl
      intro c hc
      rw [ih, card_erase_of_mem hc]
    rw [hsum, sum_range_succ', Nat.descFactorial_zero]
    rcases Nat.eq_zero_or_pos avail.card with h0 | hpos
    · rw [h0]
      simp
    · obtain ⟨a, ha⟩ : ∃ a, avail.card = a + 1 := ⟨avail.card - 1, by omega⟩
      rw [ha, Nat.add_sub_cancel]
      simp only [Nat.succ_descFactorial_succ, ← Finset.mul_sum]
      ring

theorem Sbound : ∀ a : ℕ, ∑ j ∈ range a, a.descFactorial j + 1 ≤ 2 * a.factorial := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ', Nat.descFactorial_zero]
    simp only [Nat.succ_descFactorial_succ, ← Finset.mul_sum, Nat.factorial_succ]
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0; simp
    · nlinarith

theorem singles {n : ℕ} : ∀ (l : List (Fin n)), l.Nodup → ∀ avail : Finset (Fin n),
    (∀ i ∈ l, i ∈ avail) → checks (l.map fun i => ({i} : Finset (Fin n))) avail = l.length := by
  intro l
  induction l with
  | nil => intros; simp [checks]
  | cons i l ih =>
    intro hnd avail hmem
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, checks, card_singleton]
    rw [singleton_inter_of_mem (hmem i (by simp)), sum_singleton, ih hnd.2]
    · simp; ring
    · intro j hj
      rw [mem_erase]
      exact ⟨fun h => hnd.1 (h ▸ hj), hmem j (by simp [hj])⟩

end OMA.P_mo_412499

open OMA.S_mo_412499 OMA.P_mo_412499 in
theorem OMA.solution : type_of% @OMA.S_mo_412499.main := by
  refine ⟨fun n hn => ⟨?_, ?_, ?_⟩, by decide, by decide, by decide, by decide⟩
  · intro rows hlen
    have h1 := upper rows Finset.univ
    rw [hlen, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Sbound n
    unfold run
    calc checks rows Finset.univ ≤ n * ∑ j ∈ Finset.range n, n.descFactorial j := h1
      _ ≤ n * (2 * n.factorial) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * n * n.factorial := by ring
  · unfold run
    rw [exact_rep, Finset.card_univ, Fintype.card_fin]
    apply Nat.mul_le_mul_left
    have h3 : n.descFactorial (n - 1) = n.factorial := by
      have := Nat.factorial_mul_descFactorial (show n - 1 ≤ n by omega)
      rw [show n - (n - 1) = 1 by omega, Nat.factorial_one, one_mul] at this
      exact this
    rw [← h3]
    exact Finset.single_le_sum (f := fun j => n.descFactorial j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  · unfold run
    rw [singles _ (List.nodup_finRange n) _ (fun i _ => Finset.mem_univ i), List.length_finRange]
