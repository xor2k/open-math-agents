import OMAStatements.S_mo_498751
import Mathlib

namespace P498751
open OMA.S_mo_498751

def R (b : ℕ) : ℕ := (827 * b + 495) % 991

def G (b : ℕ) : ℕ := (R b - 495) + (495 - R b)

lemma gap_eq (b : ℕ) (hb : 4 ≤ b) : gap b = G b := by
  unfold gap
  rw [dif_pos (by omega)]
  apply le_antisymm
  · apply Finset.inf'_le_of_le _ (b := (827 * b + 495) / 991)
    · simp only [Finset.mem_Ico]; omega
    · unfold G R; omega
  · apply Finset.le_inf'
    intro a _
    unfold G R
    rcases lt_trichotomy a ((827 * b + 495) / 991) with h | h | h <;> omega

lemma small_gaps : gap 2 = 663 ∧ gap 3 = 499 ∧ gap 8 = 321 ∧ gap 9 = 485 ∧ gap 14 = 314 ∧
    gap 15 = 478 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma core (r b α β γ : ℕ) (hb : 10 ≤ b) (hr : r < 991) (hα : α = (r - 495) + (495 - r))
    (hβ : β = ((r + 984) % 991 - 495) + (495 - (r + 984) % 991))
    (hγ : γ = ((r + 7) % 991 - 495) + (495 - (r + 7) % 991))
    (h492 : r = 492 → 19 ≤ b) (h499 : r = 499 → 24 ≤ b) :
    (α * (b - 6) < β * b ∧ α * (b + 6) < γ * b) ↔ (492 ≤ r ∧ r ≤ 498) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 10 := ⟨b - 10, by omega⟩
  have e6 : c + 10 - 6 = c + 4 := by omega
  rw [e6]
  by_cases hA : r ≤ 6
  · interval_cases r <;> subst hα hβ hγ <;> simp only [Nat.reduceMod, Nat.reduceSub,
      Nat.reduceAdd] <;> omega
  by_cases hB : r ≤ 488
  · obtain ⟨j, rfl⟩ : ∃ j, r = 488 - j := ⟨488 - r, by omega⟩
    have h1 : α = j + 7 := by omega
    have h3 : γ = j := by omega
    subst h1 h3
    constructor
    · rintro ⟨-, h⟩; nlinarith
    · intro h; omega
  by_cases hC : r ≤ 501
  · interval_cases r <;> subst hα hβ hγ <;> simp only [Nat.reduceMod, Nat.reduceSub,
      Nat.reduceAdd] <;> omega
  by_cases hF : r ≤ 983
  · obtain ⟨j, rfl⟩ : ∃ j, r = 502 + j := ⟨r - 502, by omega⟩
    have h1 : α = j + 7 := by omega
    have h2 : β = j := by omega
    have h3 : γ = j + 14 := by omega
    subst h1 h2 h3
    constructor
    · rintro ⟨h, h'⟩; nlinarith
    · intro h; omega
  · interval_cases r <;> subst hα hβ hγ <;> simp only [Nat.reduceMod, Nat.reduceSub,
      Nat.reduceAdd] <;> omega

set_option maxRecDepth 100000 in
lemma res_iff : ∀ ρ < 991, (ρ ∈ ([0,139,284,423,568,707,852] : List ℕ) ↔
    (492 ≤ (827 * ρ + 495) % 991 ∧ (827 * ρ + 495) % 991 ≤ 498)) := by
  decide

lemma circ (b : ℕ) :
    ‖(((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991)) : ℝ) : UnitAddCircle)‖ =
      (G b : ℝ) / 991 := by
  rw [UnitAddCircle.norm_eq]
  set q := (827 * b + 495) / 991 with hq
  set m := b / 6 with hm
  have hr : R b < 991 := Nat.mod_lt _ (by norm_num)
  have hdiv : 827 * b + 495 = 991 * q + R b := by unfold R; omega
  have hb6 : b = 6 * m + b % 6 := by omega
  have hdiv' : (827 * (b : ℝ) + 495) = 991 * (q : ℝ) + (R b : ℝ) := by exact_mod_cast hdiv
  have hb6' : (b : ℝ) = 6 * (m : ℝ) + ((b % 6 : ℕ) : ℝ) := by exact_mod_cast hb6
  have ht : (5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991)) =
      (((q : ℤ) - 5 * (m : ℤ) : ℤ) : ℝ) + ((R b : ℝ) - 495) / 991 := by
    push_cast
    linarith
  have hround : round (((R b : ℝ) - 495) / 991) = 0 := by
    rw [round_eq_zero_iff, Set.mem_Ico]
    have : (R b : ℝ) ≤ 990 := by exact_mod_cast (by omega : R b ≤ 990)
    constructor
    · rw [le_div_iff₀ (by norm_num)]; have := (Nat.cast_nonneg (R b) : (0:ℝ) ≤ _); linarith
    · rw [div_lt_iff₀ (by norm_num)]; linarith
  rw [ht, round_intCast_add, hround, add_zero, add_sub_cancel_left, abs_div]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 991)]
  congr 1
  unfold G
  rcases le_total (R b) 495 with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (R b : ℝ) ≤ 495 := by exact_mod_cast h
      linarith)]
    push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (495 : ℝ) ≤ R b := by exact_mod_cast h
      linarith)]
    push_cast; ring

lemma R_sub (b : ℕ) (hb : 6 ≤ b) : R (b - 6) = (R b + 984) % 991 := by unfold R; omega

lemma R_add (b : ℕ) : R (b + 6) = (R b + 7) % 991 := by unfold R; omega

lemma R492 (b : ℕ) (h : R b = 492) : 19 ≤ b := by
  by_contra hlt
  push Not at hlt
  unfold R at h
  interval_cases b <;> omega

lemma R499 (b : ℕ) (h : R b = 499) : 24 ≤ b := by
  by_contra hlt
  push Not at hlt
  unfold R at h
  interval_cases b <;> omega

lemma err_lt (b b' : ℕ) (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    err b < err b' ↔ gap b * b' < gap b' * b := by
  unfold err
  have h1 : (0 : ℝ) < 991 * b := by positivity
  have h2 : (0 : ℝ) < 991 * b' := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  constructor
  · intro h
    have : ((gap b * b' : ℕ) : ℝ) * 991 < ((gap b' * b : ℕ) : ℝ) * 991 := by
      push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this (by norm_num)
  · intro h
    have : ((gap b * b' : ℕ) : ℝ) < ((gap b' * b : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith

end P498751

open OMA.S_mo_498751 P498751 in
theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    unfold branch
    apply ContinuousOn.div _ continuousOn_id (fun x hx => ne_of_gt hx)
    apply Continuous.continuousOn
    apply Continuous.max
    · apply continuous_norm.comp
      apply (AddCircle.continuous_mk' (1 : ℝ)).comp
      fun_prop
    · fun_prop
  · intro b hb
    unfold err branch
    simp only
    rw [circ b]
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    rw [← div_div]
    congr 1
    rcases (by omega : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ 7 ≤ b) with
      rfl | rfl | rfl | rfl | rfl | hb7
    · rw [small_gaps.1]
      have : G 2 = 328 := by decide
      rw [this]; norm_num
    · rw [small_gaps.2.1]
      have : G 3 = 492 := by decide
      rw [this]; norm_num
    · rw [gap_eq 4 (by norm_num)]
      have : G 4 = 335 := by decide
      rw [this]; norm_num
    · rw [gap_eq 5 (by norm_num)]
      have : G 5 = 171 := by decide
      rw [this]; norm_num
    · rw [gap_eq 6 (by norm_num)]
      have : G 6 = 7 := by decide
      rw [this]; norm_num
    · rw [gap_eq b (by omega)]
      have h7 : (7 : ℝ) ≤ b := by exact_mod_cast hb7
      have : 1 - 164 * (b : ℝ) / 991 ≤ (G b : ℝ) / 991 := by
        have h1 : (0:ℝ) ≤ (G b : ℝ) / 991 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
        have h2 : 1 - 164 * (b : ℝ) / 991 < 0 := by
          rw [sub_neg, lt_div_iff₀ (by norm_num)]; linarith
        linarith
      rw [max_eq_left this]
  · intro b hb
    unfold localMinimum
    rw [err_lt b (b - 6) (by omega) (by omega), err_lt b (b + 6) (by omega) (by omega)]
    obtain ⟨g2, g3, g8, g9, g14, g15⟩ := small_gaps
    rcases (by omega : b = 8 ∨ b = 9 ∨ 10 ≤ b) with rfl | rfl | hb10
    · simp only [Nat.reduceSub, Nat.reduceAdd, g2, g8, g14]
      decide
    · simp only [Nat.reduceSub, Nat.reduceAdd, g3, g9, g15]
      decide
    rw [gap_eq b (by omega), gap_eq (b - 6) (by omega), gap_eq (b + 6) (by omega)]
    have hR : R b < 991 := Nat.mod_lt _ (by norm_num)
    have hres := res_iff (b % 991) (Nat.mod_lt _ (by norm_num))
    have hRb : R b = (827 * (b % 991) + 495) % 991 := by unfold R; omega
    rw [hres, ← hRb]
    apply core (R b) b _ _ _ hb10 hR rfl
    · unfold G; rw [R_sub b (by omega)]
    · unfold G; rw [R_add b]
    · exact R492 b
    · exact R499 b
