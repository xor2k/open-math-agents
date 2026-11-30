import OMAStatements.S_mo_98736
import Mathlib

namespace OMA.P_mo_98736

open OMA.S_mo_98736 Filter Finset Classical
open scoped Topology

noncomputable section

/-- fractional part of n sqrt 3 -/
def xf (n : ℕ) : ℝ := Int.fract ((n : ℝ) * Real.sqrt 3)

/-- count of n in [1, N] with fract (n sqrt 3) below c -/
def cnt (c : ℝ) (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (fun n => xf n < c)).card

/-- MISSING LEMMA (Weyl equidistribution of n sqrt 3 modulo 1, for initial intervals). -/
lemma equidist (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℕ => (cnt c N : ℝ) / N) atTop (𝓝 c) := by
  sorry

lemma floor_shift (n r k : ℕ) :
    ⌊((n : ℝ) + k * r) * Real.sqrt 3⌋ = ⌊(n : ℝ) * Real.sqrt 3⌋ + k * ⌊(r : ℝ) * Real.sqrt 3⌋ +
      ⌊xf n + k * Int.fract ((r : ℝ) * Real.sqrt 3)⌋ := by
  have e : ((n : ℝ) + k * r) * Real.sqrt 3 = (xf n + k * Int.fract ((r : ℝ) * Real.sqrt 3)) +
      ((⌊(n : ℝ) * Real.sqrt 3⌋ + k * ⌊(r : ℝ) * Real.sqrt 3⌋ : ℤ) : ℝ) := by
    simp only [xf, Int.fract]; push_cast; ring
  rw [e, Int.floor_add_intCast]
  ring

lemma incr (y s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ⌊y + s⌋ = ⌊y⌋ ∨ ⌊y + s⌋ = ⌊y⌋ + 1 := by
  have h1 : ⌊y⌋ ≤ ⌊y + s⌋ := Int.floor_mono (by linarith)
  have h2 : ⌊y + s⌋ < ⌊y⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    have := Int.lt_floor_add_one y
    linarith
  omega

/-- The per-n criterion, valid for n > 3 r. -/
lemma td_iff (r n : ℕ) (hn : 3 * r < n) :
    thirdDifference n r = 0 ↔
      (xf n + 3 * Int.fract ((r : ℝ) * Real.sqrt 3) < 1 ∨
        3 ≤ xf n + 3 * Int.fract ((r : ℝ) * Real.sqrt 3)) := by
  set s := Int.fract ((r : ℝ) * Real.sqrt 3) with hs
  set x := xf n with hx
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have f1 := floor_shift n r 1
  have f2 := floor_shift n r 2
  have f3 := floor_shift n r 3
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at f1 f2 f3
  set G := ⌊(n : ℝ) * Real.sqrt 3⌋
  set A := ⌊(r : ℝ) * Real.sqrt 3⌋
  set E1 := ⌊x + s⌋ with hE1
  set E2 := ⌊x + 2 * s⌋ with hE2
  set E3 := ⌊x + 3 * s⌋ with hE3
  have hTD : thirdDifference n r = Real.sqrt 2 *
      (((n : ℤ) * (-3 * E1 + 3 * E2 - E3) + (r : ℤ) * (-3 * E1 + 6 * E2 - 3 * E3) : ℤ) : ℝ) := by
    unfold thirdDifference OMA.S_mo_98736.sequence
    push_cast
    rw [f1, f2, f3]
    push_cast
    ring
  have hE0 : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hx0, hx1⟩
  have d1 := incr x s hs0 hs1
  have d2 := incr (x + s) s hs0 hs1
  have d3 := incr (x + 2 * s) s hs0 hs1
  rw [hE0] at d1
  rw [show x + s + s = x + 2 * s by ring] at d2
  rw [show x + 2 * s + s = x + 3 * s by ring] at d3
  rw [← hE1] at d1 d2
  rw [← hE2] at d2 d3
  rw [← hE3] at d3
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  rw [hTD, mul_eq_zero, or_iff_right hsq, Int.cast_eq_zero]
  have k0 : x + 3 * s < 1 ↔ E3 = 0 := by
    rw [hE3, Int.floor_eq_zero_iff]; constructor
    · intro h; exact ⟨by linarith, h⟩
    · intro h; exact h.2
  have k3 : 3 ≤ x + 3 * s ↔ E3 = 3 := by
    rw [hE3]; constructor
    · intro h
      have : (3 : ℤ) ≤ ⌊x + 3 * s⌋ := Int.le_floor.2 (by exact_mod_cast h)
      have : ⌊x + 3 * s⌋ < 4 := Int.floor_lt.2 (by push_cast; linarith)
      omega
    · intro h
      have := Int.floor_le (x + 3 * s)
      rw [h] at this
      exact_mod_cast this
  rw [k0, k3]
  have hn' : (3 : ℤ) * r < n := by exact_mod_cast hn
  rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2 <;> rcases d3 with d3 | d3 <;>
    constructor <;> intro h <;> first | omega | (exfalso; nlinarith) | (rw [d3, d2, d1]; ring)

lemma card_Icc_le (r : ℕ) : ((Finset.Icc 1 (3 * r)).card : ℝ) ≤ 3 * r := by
  rw [Nat.card_Icc]; push_cast; simp

lemma count_close (r : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ n, 3 * r < n → (P n ↔ Q n)) (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) - ((Finset.Icc 1 N).filter Q).card| ≤ 3 * r := by
  have sub1 : (Finset.Icc 1 N).filter P ⊆ (Finset.Icc 1 N).filter Q ∪ Finset.Icc 1 (3 * r) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hr : 3 * r < n
    · left; exact ⟨hn.1, (h n hr).1 hn.2⟩
    · right; omega
  have sub2 : (Finset.Icc 1 N).filter Q ⊆ (Finset.Icc 1 N).filter P ∪ Finset.Icc 1 (3 * r) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    by_cases hr : 3 * r < n
    · left; exact ⟨hn.1, (h n hr).2 hn.2⟩
    · right; omega
  have c1 := (Finset.card_le_card sub1).trans (Finset.card_union_le _ _)
  have c2 := (Finset.card_le_card sub2).trans (Finset.card_union_le _ _)
  have c3 := card_Icc_le r
  have c1' : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ ((Finset.Icc 1 N).filter Q).card +
      (Finset.Icc 1 (3 * r)).card := by exact_mod_cast c1
  have c2' : (((Finset.Icc 1 N).filter Q).card : ℝ) ≤ ((Finset.Icc 1 N).filter P).card +
      (Finset.Icc 1 (3 * r)).card := by exact_mod_cast c2
  rw [abs_le]; constructor <;> linarith

lemma limP (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter
      (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)).card : ℝ) / N) atTop
      (𝓝 (max 0 (1 - 3 * s) + max 0 (3 * s - 2))) := by
  have hx0 : ∀ n, 0 ≤ xf n := fun n => Int.fract_nonneg _
  have hx1 : ∀ n, xf n < 1 := fun n => Int.fract_lt_one _
  rcases lt_or_ge s (1/3) with h1 | h1
  · have e : ∀ N, ((Finset.Icc 1 N).filter (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)) =
        (Finset.Icc 1 N).filter (fun n => xf n < 1 - 3 * s) := by
      intro N; ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact ⟨h, by linarith⟩
        · have := hx1 n; linarith
      · rintro ⟨h, h'⟩; exact ⟨h, Or.inl (by linarith)⟩
    simp only [e]
    rw [show max 0 (1 - 3 * s) + max 0 (3 * s - 2) = 1 - 3 * s by
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring]
    exact equidist (1 - 3 * s) (by linarith) (by linarith)
  · rcases le_or_gt s (2/3) with h2 | h2
    · have e : ∀ N, ((Finset.Icc 1 N).filter
          (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)) = ∅ := by
        intro N; ext n
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h
        have := hx0 n; have := hx1 n
        rcases h with h | h <;> linarith
      simp only [e, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [show max 0 (1 - 3 * s) + max 0 (3 * s - 2) = 0 by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring]
      exact tendsto_const_nhds
    · have e : ∀ N, (((Finset.Icc 1 N).filter
          (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)).card : ℝ) =
          N - cnt (3 - 3 * s) N := by
        intro N
        have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
          (fun n => xf n < 3 - 3 * s)
        rw [Nat.card_Icc] at hsplit
        have hf : ((Finset.Icc 1 N).filter (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)) =
            (Finset.Icc 1 N).filter (fun n => ¬ xf n < 3 - 3 * s) := by
          ext n; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h, h' | h'⟩
            · have := hx0 n; exact ⟨h, by linarith⟩
            · exact ⟨h, by linarith⟩
          · rintro ⟨h, h'⟩; exact ⟨h, Or.inr (by linarith)⟩
        rw [hf]
        unfold cnt
        have : ((Finset.Icc 1 N).filter (fun n => ¬ xf n < 3 - 3 * s)).card =
            N - ((Finset.Icc 1 N).filter (fun n => xf n < 3 - 3 * s)).card := by omega
        rw [this, Nat.cast_sub (by omega)]
      simp only [e]
      rw [show max 0 (1 - 3 * s) + max 0 (3 * s - 2) = 1 - (3 - 3 * s) by
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring]
      have hq := (tendsto_const_nhds (x := (1 : ℝ))).sub (equidist (3 - 3 * s) (by linarith) (by linarith))
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp

theorem main_aux : type_of% @OMA.S_mo_98736.main := by
  intro r hr s
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hs1 : s < 1 := Int.fract_lt_one _
  have hlim := limP s hs0 hs1
  have hclose : ∀ N : ℕ, |proportion r N - (((Finset.Icc 1 N).filter
      (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)).card : ℝ) / N| ≤ 3 * r / N := by
    intro N
    unfold proportion
    rw [← sub_div, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (count_close r (fun n => thirdDifference n r = 0)
        (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s) (fun n hn => td_iff r n hn) N)
      (Nat.cast_nonneg N)
  have hzero : Tendsto (fun N : ℕ => proportion r N - (((Finset.Icc 1 N).filter
      (fun n => xf n + 3 * s < 1 ∨ 3 ≤ xf n + 3 * s)).card : ℝ) / N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (tendsto_const_div_atTop_nhds_zero_nat (3 * (r : ℝ)))
    rw [Real.norm_eq_abs]; exact hclose N
  have := hlim.add hzero
  rw [add_zero] at this
  refine this.congr (fun N => ?_)
  ring

end

end OMA.P_mo_98736

theorem OMA.solution : type_of% @OMA.S_mo_98736.main := OMA.P_mo_98736.main_aux
