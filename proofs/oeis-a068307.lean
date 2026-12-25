import OMAStatements.S_oeis_a068307
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a068307

lemma mem_a (n p q r : ℕ) : ((p, q, r) ∈ (((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    (fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n))) ↔
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ p + q + r = n := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, h⟩ <;> omega

lemma a_pos (n p q r : ℕ) (h : p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ p + q + r = n) :
    0 < a n := Finset.card_pos.mpr ⟨(p, q, r), (mem_a n p q r).2 h⟩

lemma even_case (n : ℕ) (hn : Even n) : a n = goldbach2 (n - 2) := by
  unfold a goldbach2
  refine Finset.card_nbij' (fun t => t.2) (fun t => (2, t)) ?_ ?_ ?_ ?_
  · rintro ⟨p, q, r⟩ h
    obtain ⟨hp, hq, hr, h1, h2, h3⟩ := (mem_a n p q r).1 h
    have := hp.two_le
    have hp2 : p = 2 := by
      have := hp.eq_two_or_odd
      have := hq.eq_two_or_odd
      have := hr.eq_two_or_odd
      obtain ⟨k, hk⟩ := hn
      omega
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, hq, hr, h2, ?_⟩ <;> omega
  · rintro ⟨q, r⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product, Finset.mem_range] at h
    obtain ⟨-, hq, hr, h2, h3⟩ := h
    have := hq.two_le
    exact (mem_a n 2 q r).2 ⟨Nat.prime_two, hq, hr, this, h2, by omega⟩
  · rintro ⟨p, q, r⟩ h
    obtain ⟨hp, hq, hr, h1, h2, h3⟩ := (mem_a n p q r).1 h
    have := hp.two_le
    have hp2 : p = 2 := by
      have := hp.eq_two_or_odd
      have := hq.eq_two_or_odd
      have := hr.eq_two_or_odd
      obtain ⟨k, hk⟩ := hn
      omega
    simp [hp2]
  · intro t _
    rfl

lemma sum_case (n : ℕ) : a n = ∑ k ∈ Finset.Icc 1 (n / 3),
    ∑ i ∈ Finset.Icc k ((n - k) / 2),
      if k.Prime ∧ i.Prime ∧ (n - i - k).Prime then 1 else 0 := by
  rw [Finset.sum_sigma', ← Finset.card_filter]
  unfold a
  refine Finset.card_nbij' (fun t => ⟨t.1, t.2.1⟩) (fun s => (s.1, s.2, n - s.2 - s.1)) ?_ ?_ ?_ ?_
  · rintro ⟨p, q, r⟩ h
    obtain ⟨hp, hq, hr, h1, h2, h3⟩ := (mem_a n p q r).1 h
    have := hp.two_le
    have e : n - q - p = r := by omega
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_sigma, Finset.mem_Icc, e]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hp, hq, hr⟩ <;> omega
  · rintro ⟨k, i⟩ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_sigma, Finset.mem_Icc] at h
    obtain ⟨h1, hp, hq, hr⟩ := h
    exact (mem_a n k i (n - i - k)).2 ⟨hp, hq, hr, by omega, by omega, by omega⟩
  · rintro ⟨p, q, r⟩ h
    obtain ⟨hp, hq, hr, h1, h2, h3⟩ := (mem_a n p q r).1 h
    have e : n - q - p = r := by omega
    simp [e]
  · intro t _
    rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a068307.main := by
  refine ⟨OMA_Helpers.even_case, ?_, OMA_Helpers.sum_case, ?_⟩
  · intro n hn
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)
    rintro ⟨p, q, r⟩ h
    obtain ⟨hp, hq, hr, h1, h2, h3⟩ := (OMA_Helpers.mem_a n p q r).1 h
    have := hp.two_le
    omega
  · intro n ho h1 h2
    obtain ⟨k, rfl⟩ := ho
    have hk1 : 3 ≤ k := by omega
    have hk2 : k ≤ 17 := by omega
    clear h1 h2
    interval_cases k
    · exact OMA_Helpers.a_pos _ 2 2 3 (by norm_num)
    · exact OMA_Helpers.a_pos _ 3 3 3 (by norm_num)
    · exact OMA_Helpers.a_pos _ 3 3 5 (by norm_num)
    · exact OMA_Helpers.a_pos _ 3 5 5 (by norm_num)
    · exact OMA_Helpers.a_pos _ 5 5 5 (by norm_num)
    · exact OMA_Helpers.a_pos _ 5 5 7 (by norm_num)
    · exact OMA_Helpers.a_pos _ 5 7 7 (by norm_num)
    · exact OMA_Helpers.a_pos _ 7 7 7 (by norm_num)
    · exact OMA_Helpers.a_pos _ 5 7 11 (by norm_num)
    · exact OMA_Helpers.a_pos _ 7 7 11 (by norm_num)
    · exact OMA_Helpers.a_pos _ 3 11 13 (by norm_num)
    · exact OMA_Helpers.a_pos _ 5 11 13 (by norm_num)
    · exact OMA_Helpers.a_pos _ 7 11 13 (by norm_num)
    · exact OMA_Helpers.a_pos _ 11 11 11 (by norm_num)
    · exact OMA_Helpers.a_pos _ 11 11 13 (by norm_num)
