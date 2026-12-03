import OMAStatements.S_arxiv_2209_04597
import Mathlib

namespace OMA.helperA
theorem helper (P m : ℕ) (hP : 0 < P) :
    ∑ j ∈ Finset.range (P*m), (if P ∣ j then (P:ℤ) else 0) = (P:ℤ) * m := by
  rw [← Finset.sum_filter]
  have : (Finset.range (P*m)).filter (fun j => P ∣ j) = (Finset.range m).image (P * ·) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨h1, k, rfl⟩
      exact ⟨k, by nlinarith, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right _ _⟩
  rw [this, Finset.sum_const, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hP h)]
  simp [mul_comm]

end OMA.helperA

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := by
  intro C d hne hpos hcop hd hdv
  have key : ∀ j, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1)
      = ∑ S ∈ C.powerset, (if (∏ c ∈ S, c) ∣ j then (∏ c ∈ S, (c:ℤ)) else 0) * (-1) ^ (C \ S).card := by
    intro j
    have : ∀ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) = (if c ∣ j then (c:ℤ) else 0) + (-1) := by
      intro c _; split_ifs <;> ring
    rw [Finset.prod_congr rfl this, Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSC := Finset.mem_powerset.1 hS
    congr 1
    · have h1 : (∏ c ∈ S, (if c ∣ j then (c:ℤ) else 0)) = if (∀ c ∈ S, c ∣ j) then ∏ c ∈ S, (c:ℤ) else 0 := by
        by_cases h : ∀ c ∈ S, c ∣ j
        · rw [if_pos h]; exact Finset.prod_congr rfl fun c hc => if_pos (h c hc)
        · rw [if_neg h]; push Not at h
          obtain ⟨c, hc, hn⟩ := h
          exact Finset.prod_eq_zero hc (if_neg hn)
      rw [h1]
      have h2 : (∀ c ∈ S, c ∣ j) ↔ (∏ c ∈ S, c) ∣ j := by
        constructor
        · intro h
          exact Finset.prod_dvd_of_isRelPrime
            (fun a ha b hb hab => Nat.coprime_iff_isRelPrime.mp (hcop (hSC ha) (hSC hb) hab)) h
        · intro h c hc; exact (Finset.dvd_prod_of_mem _ hc).trans h
      simp only [h2]
    · simp
  have hS : ∀ S ∈ C.powerset, (∏ c ∈ S, c) ∣ d := by
    intro S hS
    have hSC := Finset.mem_powerset.1 hS
    exact Finset.prod_dvd_of_isRelPrime
      (fun a ha b hb hab => Nat.coprime_iff_isRelPrime.mp (hcop (hSC ha) (hSC hb) hab))
      (fun c hc => hdv c (hSC hc))
  simp only [key]
  rw [Finset.sum_comm]
  have : ∀ S ∈ C.powerset, ∑ j ∈ Finset.range d, (if (∏ c ∈ S, c) ∣ j then (∏ c ∈ S, (c:ℤ)) else 0) * (-1) ^ (C \ S).card = (d:ℤ) * (-1) ^ (C \ S).card := by
    intro S hSm
    obtain ⟨m, hm⟩ := hS S hSm
    have hP : 0 < ∏ c ∈ S, c := Finset.prod_pos fun c hc => hpos c (Finset.mem_powerset.1 hSm hc)
    rw [← Finset.sum_mul]
    congr 1
    have := OMA.helperA.helper (∏ c ∈ S, c) m hP
    rw [← hm] at this
    push_cast at this
    rw [this, hm]; push_cast; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have h0 : ∑ S ∈ C.powerset, (-1 : ℤ) ^ (C \ S).card = 0 := by
    have := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
    rw [← this]
    refine Finset.sum_nbij' (fun S => C \ S) (fun S => C \ S) ?_ ?_ ?_ ?_ ?_
    · intro S hS; simp
    · intro S hS; simp
    · intro S hS; have := Finset.mem_powerset.1 hS; simp [Finset.sdiff_sdiff_eq_self this]
    · intro S hS; have := Finset.mem_powerset.1 hS; simp [Finset.sdiff_sdiff_eq_self this]
    · intro S hS; have := Finset.mem_powerset.1 hS; simp [Finset.sdiff_sdiff_eq_self this]
  rw [h0]; simp
