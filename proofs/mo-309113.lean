import OMAStatements.S_mo_309113
import Mathlib

open OMA.S_mo_309113

private lemma pervBound (p : Nat → Nat) (hp : IsPerversity p)
    (k : Nat) (hk : 2 ≤ k) : p k ≤ k - 2 := by
  induction k, hk using Nat.le_induction with
  | base => exact hp.1.le
  | succ k hk ih =>
    have h := (hp.2 k hk).2
    omega

theorem OMA.solution : type_of% @OMA.S_mo_309113.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i x
    fin_cases i <;> fin_cases x <;> simp [cwNotStratified]
  · intro h
    have bad := h 1 0 ⟨0, rfl, by simp [cwNotStratified]⟩ 1 rfl
    exact (by simp [cwNotStratified] : ¬ cwNotStratified.inClosure 1 1) bad
  · intro p hp
    refine ⟨pervBound p hp, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [dualPerv]
    · intro k hk
      obtain ⟨h₁, h₂⟩ := hp.2 k hk
      unfold dualPerv
      omega
    · intro k hk
      have h := pervBound p hp k hk
      unfold dualPerv
      omega
    · intro k hk
      have h := pervBound p hp k hk
      unfold dualPerv
      omega
  · refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_⟩
    all_goals
      intro k hk
      simp only [dualPerv, zeroPerv, topPerv, lowerMidPerv, upperMidPerv]
      omega
  · intro n p b hn hp hb i hi
    have h := pervBound p hp n hn
    have hd : dualPerv p n = n - 2 - p n := rfl
    simp only [ihSuspBetti]
    split_ifs <;> try omega
    · rw [hb i (by omega)]
      congr 1 <;> omega
    · rw [hb (i - 1) (by omega)]
      congr 1 <;> omega
  · refine ⟨by decide, ?_⟩
    intro i hi
    interval_cases i <;> decide
