import OMAStatements.S_mo_467955
import Mathlib

namespace H467955

theorem greedy {X : Type} [Fintype X] [DecidableEq X] (𝓕 : Finset (Finset X))
    (h : ∀ Y : Finset X, ∃ F ∈ 𝓕, Y.card ≤ 100 * (F ∩ Y).card) (k : ℕ) :
    ∀ Y : Finset X, ∃ T ⊆ 𝓕, T.card ≤ k ∧
      100 ^ k * (Y.filter (fun x => ∀ F ∈ T, x ∉ F)).card ≤ 99 ^ k * Y.card := by
  induction k with
  | zero => intro Y; exact ⟨∅, by simp, by simp, by simp ⟩
  | succ k ih =>
    intro Y
    obtain ⟨F, hF, hY⟩ := h Y
    obtain ⟨T, hT, hTc, hTu⟩ := ih (Y \ F)
    refine ⟨insert F T, Finset.insert_subset hF hT, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · have hsub : (Y.filter (fun x => ∀ G ∈ insert F T, x ∉ G)) ⊆
          ((Y \ F).filter (fun x => ∀ G ∈ T, x ∉ G)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, forall_eq_or_imp] at hx ⊢
        exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
      have h1 := Finset.card_le_card hsub
      have h2 : (Y \ F).card + (F ∩ Y).card = Y.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter Y F
      have h3 : 100 * (Y \ F).card ≤ 99 * Y.card := by omega
      calc 100 ^ (k+1) * _ ≤ 100 * (100 ^ k * ((Y \ F).filter (fun x => ∀ G ∈ T, x ∉ G)).card) := by
            rw [pow_succ, mul_comm (100 ^ k) 100, mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ ≤ 100 * (99 ^ k * (Y \ F).card) := Nat.mul_le_mul_left _ hTu
        _ = 99 ^ k * (100 * (Y \ F).card) := by ring
        _ ≤ 99 ^ k * (99 * Y.card) := Nat.mul_le_mul_left _ h3
        _ = 99 ^ (k+1) * Y.card := by ring

end H467955

theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  refine ⟨100, fun X _ _ 𝓕 h => ?_⟩
  set n := Fintype.card X
  set L := Nat.log 2 n
  obtain ⟨T, hT, hTc, hTu⟩ := H467955.greedy 𝓕 h (100 * (L + 1)) Finset.univ
  refine ⟨T, hT, ?_, hTc⟩
  have hn : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have key : 99 ^ (100 * (L + 1)) * 2 ^ (L + 1) ≤ 100 ^ (100 * (L + 1)) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  have hpos : 0 < 99 ^ (100 * (L + 1)) := by positivity
  have : (Finset.univ.filter (fun x : X => ∀ F ∈ T, x ∉ F)).card = 0 := by
    by_contra hne
    have h1 : 1 ≤ (Finset.univ.filter (fun x : X => ∀ F ∈ T, x ∉ F)).card := by omega
    rw [Finset.card_univ] at hTu
    have hTu' : 100 ^ (100 * (L + 1)) * (Finset.univ.filter (fun x : X => ∀ F ∈ T, x ∉ F)).card ≤ 99 ^ (100 * (L + 1)) * n := hTu
    have : 99 ^ (100 * (L + 1)) * n < 99 ^ (100 * (L + 1)) * 2 ^ (L + 1) :=
      Nat.mul_lt_mul_of_pos_left hn hpos
    have h4 : 100 ^ (100 * (L + 1)) * 1 ≤ 100 ^ (100 * (L + 1)) * (Finset.univ.filter (fun x : X => ∀ F ∈ T, x ∉ F)).card :=
      Nat.mul_le_mul_left _ h1
    omega
  intro x
  by_contra hx
  push Not at hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  exact this (Finset.mem_univ x) hx
