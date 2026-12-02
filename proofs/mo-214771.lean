import OMAStatements.S_mo_214771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  intro pairs lcms products
  have hsub : lcms ⊆ products := by
    intro x hx
    simp only [lcms, pairs, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨a, b⟩, ⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, rfl⟩ := hx
    simp only [products, pairs, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha1
    refine ⟨(a, b / Nat.gcd a b), ⟨⟨ha1, han⟩, ?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_right a b)) hg
    · exact (Nat.div_le_self _ _).trans hbn
    · show a * (b / Nat.gcd a b) = Nat.lcm a b
      rw [Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b)]
  refine ⟨Finset.card_le_card hsub, fun hn => ?_⟩
  apply Finset.card_lt_card
  refine ⟨hsub, fun hall => ?_⟩
  have hmem : n * n ∈ products := by
    simp only [products, pairs, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
    exact ⟨(n, n), ⟨⟨by omega, le_rfl⟩, by omega, le_rfl⟩, rfl⟩
  have := hall hmem
  simp only [lcms, pairs, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc] at this
  obtain ⟨⟨a, b⟩, ⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, h⟩ := this
  have h : Nat.lcm a b = n * n := h
  have hle : Nat.lcm a b ≤ a * b := Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul a b)
  have hab : a * b ≤ n * n := Nat.mul_le_mul han hbn
  have ha : a = n := by nlinarith
  have hb : b = n := by nlinarith
  subst ha; subst hb
  simp at h
  nlinarith
