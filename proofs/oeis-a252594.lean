import OMAStatements.S_oeis_a252594
import Mathlib

open Finset Filter Topology

namespace H252594
open OMA.S_oeis_a252594 Finset Filter Topology

theorem odd_pow (k : ℕ) (hk : Odd k) : ∀ b : ℕ, 2 ^ (b + 1) ∣ k ^ (2 ^ b) - 1 := by
  intro b
  induction b with
  | zero =>
    rcases hk with ⟨r, rfl⟩
    exact ⟨r, by simp⟩
  | succ b ih =>
    have h1 : 1 ≤ k ^ 2 ^ b := Nat.one_le_pow _ _ (by rcases hk with ⟨r, rfl⟩; omega)
    have hfac : k ^ 2 ^ (b + 1) - 1 = (k ^ 2 ^ b - 1) * (k ^ 2 ^ b + 1) := by
      rw [pow_succ, pow_mul]
      zify [h1, Nat.one_le_pow _ _ (show 0 < k ^ 2 ^ b by omega)]
      ring
    rw [hfac, pow_succ]
    apply mul_dvd_mul ih
    have : Odd (k ^ 2 ^ b) := hk.pow
    rcases this with ⟨r, hr⟩
    exact ⟨r + 1, by omega⟩

theorem lower (a : ℕ) (ha : 1 ≤ a) : 2 ^ (a - 1) ≤ countRoots (2 ^ a) := by
  unfold countRoots
  have hsub : (range (2 ^ (a - 1))).image (fun j => 2 * j + 1) ⊆
      (range (2 ^ a)).filter (fun k => 0 < k ∧ k ^ (2 ^ a) % 2 ^ a = 1) := by
    intro k hk
    simp only [mem_image, mem_range] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
      rw [← pow_succ']; congr 1; omega
    simp only [mem_filter, mem_range]
    refine ⟨by omega, by omega, ?_⟩
    have hd := odd_pow (2 * j + 1) (by exact ⟨j, by ring⟩) a
    have hd' : 2 ^ a ∣ (2 * j + 1) ^ 2 ^ a - 1 := (pow_dvd_pow 2 (Nat.le_succ a)).trans hd
    have h1 : 1 ≤ (2 * j + 1) ^ 2 ^ a := Nat.one_le_pow _ _ (by omega)
    have hlt : 1 < 2 ^ a := Nat.one_lt_two_pow (by omega)
    have := (Nat.modEq_iff_dvd' h1).2 hd'
    rw [Nat.ModEq] at this
    rw [← this, Nat.mod_eq_of_lt hlt]
  calc 2 ^ (a - 1) = ((range (2 ^ (a - 1))).image (fun j => 2 * j + 1)).card := by
        rw [card_image_of_injective _ (fun x y h => by simp at h; omega), card_range]
    _ ≤ _ := card_le_card hsub

theorem upper (m : ℕ) : 2 * countRoots m ≤ m := by
  unfold countRoots
  set S := (range m).filter (fun k => 0 < k ∧ k ^ m % m = 1) with hS
  have key : ∃ g : ℕ → ℕ, Set.InjOn g S ∧ (∀ k ∈ S, g k ∈ range m) ∧ ∀ k ∈ S, g k ∉ S := by
    rcases Nat.even_or_odd m with hm | hm
    · refine ⟨fun k => k - 1, ?_, ?_, ?_⟩
      · intro x hx y hy h
        simp only [hS, coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
        simp only at h; omega
      · intro k hk
        simp only [hS, mem_filter, mem_range] at hk ⊢; omega
      · have hodd : ∀ k ∈ S, Odd k := by
          intro k hk
          simp only [hS, mem_filter, mem_range] at hk
          by_contra he
          rw [Nat.not_odd_iff_even] at he
          have h1 : Even (k ^ m % m) := by
            rw [Nat.even_iff]
            rw [Nat.mod_mod_of_dvd _ (even_iff_two_dvd.1 hm)]
            have : Even (k ^ m) := he.pow_of_ne_zero (by omega)
            exact Nat.even_iff.1 this
          rw [hk.2.2] at h1
          exact Nat.not_even_one h1
        intro k hk hk'
        have h1 := hodd k hk
        have h2 : Odd (k - 1) := hodd _ hk'
        simp only [hS, mem_filter, mem_range] at hk
        rcases h1 with ⟨r, hr⟩; rcases h2 with ⟨t, ht⟩; omega
    · refine ⟨fun k => m - k, ?_, ?_, ?_⟩
      · intro x hx y hy h
        simp only [hS, coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
        simp only at h; omega
      · intro k hk
        simp only [hS, mem_filter, mem_range] at hk ⊢; omega
      · intro k hk hk'
        simp only [hS, mem_filter, mem_range] at hk hk'
        have hm3 : 3 ≤ m := by
          rcases hm with ⟨r, hr⟩
          rcases Nat.lt_or_ge m 3 with h | h
          · interval_cases m <;> omega
          · exact h
        have e1 : ((k ^ m : ℕ) : ZMod m) = 1 := by
          rw [← ZMod.natCast_mod, hk.2.2]; simp
        have e2 : (((m - k) ^ m : ℕ) : ZMod m) = 1 := by
          rw [← ZMod.natCast_mod, hk'.2.2]; simp
        have e3 : (((m - k) ^ m : ℕ) : ZMod m) = -((k ^ m : ℕ) : ZMod m) := by
          push_cast
          rw [Nat.cast_sub hk.1.le, ZMod.natCast_self, zero_sub, hm.neg_pow]
        rw [e3, e1] at e2
        have h2 : ((2 : ℕ) : ZMod m) = 0 := by
          have : (2 : ZMod m) = 1 - (-1) := by ring
          push_cast; rw [this, e2]; ring
        rw [ZMod.natCast_eq_zero_iff] at h2
        have := Nat.le_of_dvd (by norm_num) h2
        omega
  obtain ⟨g, hinj, hrange, hnot⟩ := key
  have hdisj : Disjoint S (S.image g) := by
    rw [disjoint_left]
    intro k hk hk'
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hk'
    exact hnot j hj hk
  have hcard : (S ∪ S.image g).card ≤ m := by
    calc (S ∪ S.image g).card ≤ (range m).card := by
          apply card_le_card
          intro x hx
          rcases mem_union.1 hx with hx | hx
          · exact (mem_filter.1 hx).1
          · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx; exact hrange j hj
      _ = m := card_range m
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj] at hcard
  omega

theorem count_pow (a : ℕ) (ha : 1 ≤ a) : countRoots (2 ^ a) = 2 ^ (a - 1) := by
  have h1 := lower a ha
  have h2 := upper (2 ^ a)
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem record (a : ℕ) (ha : 1 ≤ a) : IsRecord (2 ^ a) := by
  refine ⟨by positivity, fun m _ hm => ?_⟩
  have h2 := upper m
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [count_pow a ha]
  omega

end H252594

open H252594 OMA.S_oeis_a252594 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252594.main) := by
  intro h
  have hg : Tendsto (fun a : ℕ => 2 ^ (a + 1)) atTop (atTop ⊓ 𝓟 {n | IsRecord n}) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun a => record (a + 1) (by omega))⟩
    exact tendsto_atTop_mono (fun a => (Nat.lt_two_pow_self (n := a + 1)).le) (tendsto_add_atTop_nat 1)
  have h2 := h.comp hg
  have hc : ((fun n : ℕ => (countRoots n : ℝ) / n) ∘ fun a : ℕ => 2 ^ (a + 1)) = fun _ => (1 / 2 : ℝ) := by
    funext a
    simp only [Function.comp_apply]
    rw [count_pow (a + 1) (by omega), Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [hc] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at this
