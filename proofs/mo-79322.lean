import OMAStatements.S_mo_79322
import Mathlib

namespace H79322

lemma mem (n : ℕ) (hn : 0 < n) (d : ℕ) : d ∈ OMA.S_mo_79322.pairedDivisors n ↔ d ∣ n := by
  simp only [OMA.S_mo_79322.pairedDivisors, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_image]
  constructor
  · rintro (⟨_, h⟩ | ⟨e, ⟨_, he⟩, rfl⟩)
    · exact h
    · exact Nat.div_dvd_of_dvd he
  · intro hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    by_cases hs : d ≤ n.sqrt
    · exact Or.inl ⟨⟨hd0, hs⟩, hd⟩
    · right
      rw [not_le] at hs
      have hlt : n < d * d := by have := Nat.sqrt_lt'.mp hs; nlinarith
      obtain ⟨k, rfl⟩ := hd
      have hk0 : 0 < k := Nat.pos_of_mul_pos_left hn
      refine ⟨k, ⟨⟨hk0, ?_⟩, Dvd.intro_left d rfl⟩, ?_⟩
      · rw [Nat.le_sqrt]
        nlinarith
      · rw [Nat.mul_div_cancel _ hk0]

end H79322

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  refine ⟨H79322.mem n hn, ?_, ?_⟩
  · intro h
    have hm := Finset.max'_mem _ h
    rw [Finset.mem_filter, H79322.mem n hn] at hm
    refine ⟨hm, ?_⟩
    rintro d ⟨hd, hdm⟩
    apply Finset.le_max'
    rw [Finset.mem_filter, H79322.mem n hn]; exact ⟨hd, hdm⟩
  · intro h
    have hm := Finset.min'_mem _ h
    rw [Finset.mem_filter, H79322.mem n hn] at hm
    refine ⟨hm, ?_⟩
    rintro d ⟨hd, hdm⟩
    apply Finset.min'_le
    rw [Finset.mem_filter, H79322.mem n hn]; exact ⟨hd, hdm⟩
