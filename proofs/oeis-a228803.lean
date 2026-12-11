import OMAStatements.S_oeis_a228803

namespace OMA.A228803Helper
open OMA.S_oeis_a228803

theorem cont_nil : continuants [] = (1, 0) := rfl

theorem cont_cons (b : Bool) (w : List Bool) :
    continuants (b :: w) =
      (digit b * (continuants w).1 + (continuants w).2, (continuants w).1) := by
  first
    | rfl
    | (rcases hc : continuants w with ⟨p, q⟩; simp [continuants, hc])

theorem digit_false : digit false = 1 := by first | rfl | simp [digit]
theorem digit_true : digit true = 2 := by first | rfl | simp [digit]

theorem digit_pos (b : Bool) : 1 ≤ digit b := by
  cases b <;> simp [digit_false, digit_true]

theorem cont_pos (w : List Bool) : 0 < (continuants w).1 := by
  induction w with
  | nil => exact Nat.one_pos
  | cons b w ih =>
    rw [cont_cons]
    show 0 < digit b * (continuants w).1 + (continuants w).2
    have h1 : 1 * (continuants w).1 ≤ digit b * (continuants w).1 :=
      Nat.mul_le_mul (digit_pos b) le_rfl
    omega

theorem cont_le (w : List Bool) : (continuants w).2 ≤ (continuants w).1 := by
  cases w with
  | nil => exact Nat.zero_le 1
  | cons b w =>
    rw [cont_cons]
    show (continuants w).1 ≤ digit b * (continuants w).1 + (continuants w).2
    have h1 : 1 * (continuants w).1 ≤ digit b * (continuants w).1 :=
      Nat.mul_le_mul (digit_pos b) le_rfl
    omega

theorem cont_coprime (w : List Bool) :
    Nat.Coprime (continuants w).1 (continuants w).2 := by
  induction w with
  | nil =>
    show Nat.Coprime 1 0
    first | exact Nat.coprime_one_left 0 | rfl
  | cons b w ih =>
    rw [cont_cons]
    show Nat.Coprime (digit b * (continuants w).1 + (continuants w).2) (continuants w).1
    rw [Nat.coprime_mul_right_add_left]
    exact ih.symm

theorem tail_eq (w : List Bool) :
    tail w = ((continuants w).2 : ℚ) / ((continuants w).1 : ℚ) := by
  induction w with
  | nil =>
    show (0 : ℚ) = ((0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)
    simp
  | cons b w ih =>
    have hX : ((continuants w).1 : ℚ) ≠ 0 := by exact_mod_cast (cont_pos w).ne'
    rw [cont_cons]
    show ((digit b : ℚ) + tail w)⁻¹ =
      (((continuants w).1 : ℕ) : ℚ) /
        (((digit b * (continuants w).1 + (continuants w).2 : ℕ)) : ℚ)
    rw [ih, Nat.cast_add, Nat.cast_mul]
    have e : (digit b : ℚ) + ((continuants w).2 : ℚ) / ((continuants w).1 : ℚ) =
        ((digit b : ℚ) * (continuants w).1 + (continuants w).2) / (continuants w).1 := by
      rw [add_div, mul_div_assoc, div_self hX, mul_one]
    rw [e, inv_div]

theorem den_tail (w : List Bool) : (tail w).den = (continuants w).1 := by
  rw [tail_eq]
  have hc : Nat.Coprime ((continuants w).2 : ℤ).natAbs ((continuants w).1 : ℤ).natAbs := by
    simpa using (cont_coprime w).symm
  have hb : (0 : ℤ) < ((continuants w).1 : ℤ) := by exact_mod_cast cont_pos w
  have h := Rat.den_div_eq_of_coprime hb hc
  push_cast at h
  exact_mod_cast h

theorem value_den (b : Bool) (w : List Bool) : (value b w).den = (continuants w).1 := by
  show (((digit b : ℕ) : ℚ) + tail w).den = _
  rw [Rat.natCast_add_den, den_tail]

theorem isDen_iff (d : ℕ) : IsDenominator d ↔ ∃ w, (continuants w).1 = d := by
  constructor
  · rintro ⟨b, w, h⟩
    exact ⟨w, by rw [← value_den b w]; exact h⟩
  · rintro ⟨w, h⟩
    exact ⟨false, w, by rw [value_den]; exact h⟩

theorem accepts_complete (w : List Bool) :
    accepts (continuants w).1 (continuants w).2 = true := by
  induction w with
  | nil =>
    show accepts 1 0 = true
    rw [accepts]
    simp
  | cons b w ih =>
    have hX := cont_pos w
    rw [cont_cons]
    show accepts (digit b * (continuants w).1 + (continuants w).2) (continuants w).1 = true
    rw [accepts]
    have h1 : ¬ ((continuants w).1 = 0) := by omega
    cases b with
    | false =>
      rw [digit_false]
      have h2 : (continuants w).1 ≤ 1 * (continuants w).1 + (continuants w).2 := by omega
      rw [if_neg h1, if_pos h2]
      rw [show 1 * (continuants w).1 + (continuants w).2 - (continuants w).1
          = (continuants w).2 by omega, ih]
      simp
    | true =>
      rw [digit_true]
      have h2 : (continuants w).1 ≤ 2 * (continuants w).1 + (continuants w).2 := by omega
      have h3 : 2 * (continuants w).1 ≤ 2 * (continuants w).1 + (continuants w).2 := by omega
      rw [if_neg h1, if_pos h2, if_pos h3]
      rw [show 2 * (continuants w).1 + (continuants w).2 - 2 * (continuants w).1
          = (continuants w).2 by omega, ih]
      simp

theorem accepts_sound : ∀ n p q, p + q ≤ n → accepts p q = true →
    ∃ w, continuants w = (p, q) := by
  intro n
  induction n with
  | zero =>
    intro p q hpq h
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [accepts] at h
    simp at h
  | succ n ih =>
    intro p q hpq h
    rw [accepts] at h
    by_cases hq : q = 0
    · subst hq
      rw [if_pos rfl] at h
      have hp : p = 1 := by simpa using h
      subst hp
      exact ⟨[], rfl⟩
    · rw [if_neg hq] at h
      by_cases hle : q ≤ p
      · rw [if_pos hle, Bool.or_eq_true] at h
        rcases h with h | h
        · obtain ⟨w, hw⟩ := ih q (p - q) (by omega) h
          refine ⟨false :: w, ?_⟩
          rw [cont_cons, hw, digit_false]
          show (1 * q + (p - q), q) = (p, q)
          rw [show 1 * q + (p - q) = p by omega]
        · by_cases h2 : 2 * q ≤ p
          · rw [if_pos h2] at h
            obtain ⟨w, hw⟩ := ih q (p - 2 * q) (by omega) h
            refine ⟨true :: w, ?_⟩
            rw [cont_cons, hw, digit_true]
            show (2 * q + (p - 2 * q), q) = (p, q)
            rw [show 2 * q + (p - 2 * q) = p by omega]
          · rw [if_neg h2] at h
            simp at h
      · rw [if_neg hle] at h
        simp at h

theorem hasDen_iff (d : ℕ) : hasDenominator d = true ↔ ∃ w, (continuants w).1 = d := by
  simp only [hasDenominator, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨q, -, h⟩
    obtain ⟨w, hw⟩ := accepts_sound (d + q) d q le_rfl h
    exact ⟨w, congrArg Prod.fst hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(continuants w).2, by have := cont_le w; omega, accepts_complete w⟩

theorem rep_ge (N : ℕ) : N + 1 ≤ (continuants (List.replicate N true)).1 := by
  induction N with
  | zero => exact Nat.le_refl 1
  | succ N ih =>
    rw [List.replicate_succ, cont_cons, digit_true]
    show N + 1 + 1 ≤ 2 * (continuants (List.replicate N true)).1
      + (continuants (List.replicate N true)).2
    omega

theorem infinite_den : (setOf IsDenominator).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  have hmem : (continuants (List.replicate M true)).1 ∈ setOf IsDenominator := by
    show IsDenominator _
    exact (isDen_iff _).2 ⟨_, rfl⟩
  have h1 := hM hmem
  have h2 := rep_ge M
  omega

end OMA.A228803Helper

open OMA.S_oeis_a228803 OMA.A228803Helper in
theorem OMA.solution : type_of% @OMA.S_oeis_a228803.main := by
  have hinf := infinite_den
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · classical
    have h1 : IsDenominator 1 := (isDen_iff 1).2 ⟨[], rfl⟩
    have h0 : ¬ IsDenominator 0 := by
      intro h
      obtain ⟨w, hw⟩ := (isDen_iff 0).1 h
      have := cont_pos w
      omega
    have hc : Nat.count IsDenominator 1 = 0 := by
      first
        | simp [Nat.count_succ, h0]
        | rw [Nat.count_succ, Nat.count_zero, if_neg h0]
    have key := Nat.nth_count h1
    rw [hc] at key
    show Nat.nth IsDenominator (1 - 1) = 1
    rw [Nat.sub_self]
    exact key
  · have key : StrictMono (Nat.nth IsDenominator) := Nat.nth_strictMono hinf
    intro i j hij
    show Nat.nth IsDenominator (i + 1 - 1) < Nat.nth IsDenominator (j + 1 - 1)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact key hij
  · ext d
    constructor
    · rintro ⟨i, rfl⟩
      show IsDenominator (Nat.nth IsDenominator (i + 1 - 1))
      rw [Nat.add_sub_cancel]
      exact Nat.nth_mem_of_infinite hinf i
    · intro hd
      have hr : d ∈ Set.range (Nat.nth IsDenominator) := by
        rw [Nat.range_nth_of_infinite hinf]
        exact hd
      obtain ⟨i, hi⟩ := hr
      refine ⟨i, ?_⟩
      show Nat.nth IsDenominator (i + 1 - 1) = d
      rw [Nat.add_sub_cancel]
      exact hi
  · intro d
    rw [hasDen_iff, isDen_iff]
  · exact (isDen_iff 720).2
      ⟨[false, true, false, false, false, false, false, false, false, false, false, true, false],
        by first | rfl | decide⟩
