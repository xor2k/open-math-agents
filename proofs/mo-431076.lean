import OMAStatements.S_mo_431076
import Mathlib

open scoped BigOperators
open OMA.S_mo_431076

namespace OMA

private lemma binary_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma word_card_pos (n : ℕ) : 0 < (Fintype.card (Word n) : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma parity_zero_right {n : ℕ} (d : Word n) : parity d 0 = 0 := by
  simp [parity]

private lemma parity_add_right {n : ℕ} (d x y : Word n) :
    parity d (x + y) = parity d x + parity d y := by
  simp [parity, mul_add, Finset.sum_add_distrib]

private lemma parity_comm {n : ℕ} (d x : Word n) : parity d x = parity x d := by
  exact Finset.sum_congr rfl fun i _ => mul_comm (d i) (x i)

private lemma character_zero_right {n : ℕ} (d : Word n) : character d 0 = 1 := by
  simp [character, parity_zero_right]

private lemma character_add_right {n : ℕ} (d x y : Word n) :
    character d (x + y) = character d x * character d y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases binary_cases (parity d x) with hx | hx <;>
    rcases binary_cases (parity d y) with hy | hy <;>
    simp [character, parity_add_right, hx, hy, h11]

private lemma character_add_left {n : ℕ} (d e x : Word n) :
    character (d + e) x = character d x * character e x := by
  simpa only [character, parity_comm _ x] using character_add_right x d e

private lemma sum_character {n : ℕ} (w : Word n) :
    (∑ d : Word n, character d w) = if w = 0 then (Fintype.card (Word n) : ℝ) else 0 := by
  by_cases hw : w = 0
  · simp [hw, character_zero_right]
  · have ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    let e : Word n := fun j => if i = j then 1 else 0
    have he : parity e w = 1 := by
      have hwi : w i = 1 := (binary_cases (w i)).resolve_left hi
      simp [parity, e, ite_mul, hwi]
    -- Reindex the character sum by translation, as in proofs/Hadamard.HadamardConjecture.R1.H1.lean.
    have shift : (∑ d : Word n, character d w) = ∑ d : Word n, character (e + d) w := by
      symm
      exact Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun _ => rfl)
    simp only [character_add_left, show character e w = -1 by simp [character, he],
      neg_one_mul, Finset.sum_neg_distrib] at shift
    rw [if_neg hw]
    linarith

private lemma moment {n : ℕ} (S : Finset (Word n)) (v : Word n) :
    (∑ d, outcome S d * character d v) =
      ((S.filter fun x => x + v ∈ S).card : ℝ) / S.card := by
  let N : ℝ := Fintype.card (Word n)
  have expand (d : Word n) :
      (∑ x ∈ S, character d x)^2 * character d v =
        ∑ x ∈ S, ∑ y ∈ S, character d (x + y + v) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, character_add_right]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by rw [mul_comm (character d y) (character d x)]
  have orth (x y : Word n) :
      (∑ d : Word n, character d (x + y + v)) = if x + v = y then N else 0 := by
    simp only [sum_character, add_right_comm x y v, add_eq_zero_iff_eq_neg,
      ZModModule.neg_eq_self, N]
  calc
    (∑ d, outcome S d * character d v) =
        (∑ d : Word n, (∑ x ∈ S, character d x)^2 * character d v) / (N * S.card) := by
      simp only [outcome, div_mul_eq_mul_div, Finset.sum_div, N]
    _ = (∑ x ∈ S, ∑ y ∈ S, ∑ d : Word n, character d (x + y + v)) / (N * S.card) := by
      simp_rw [expand]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ((S.filter fun x => x + v ∈ S).card : ℝ) / S.card := by
      simp_rw [orth, Finset.sum_ite_eq]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm _ N, mul_div_mul_left _ _ (word_card_pos n).ne']

private lemma sum_outcome {n : ℕ} (S : Finset (Word n)) (hS : S.Nonempty) :
    (∑ d, outcome S d) = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simpa [character_zero_right, hcard] using moment S (0 : Word n)

-- The parity test in MathOverflow 431076 comes from adding two equal signs or
-- canceling two opposite signs.
private lemma pair_outcome {n : ℕ} (x y d : Word n) (hxy : x ≠ y) :
    outcome {x, y} d =
      if parity d (x + y) = 0 then 2 / (Fintype.card (Word n) : ℝ) else 0 := by
  have hsum : (∑ z ∈ ({x, y} : Finset (Word n)), character d z) =
      character d x + character d y := by
    simp [hxy]
  have hcard : ({x, y} : Finset (Word n)).card = 2 := by simp [hxy]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [outcome, hsum, hcard]
  rcases binary_cases (parity d x) with hx | hx <;>
    rcases binary_cases (parity d y) with hy | hy <;>
    norm_num [character, parity_add_right, hx, hy, h11] <;>
    field_simp [(word_card_pos n).ne'] <;> ring

private lemma translates_of_annihilates {n : ℕ} (S : Finset (Word n)) (hS : S.Nonempty)
    (v : Word n) (h : ∀ d, outcome S d ≠ 0 → parity d v = 0) :
    ∀ x ∈ S, x + v ∈ S := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hterm (d : Word n) : outcome S d * character d v = outcome S d := by
    by_cases hd : outcome S d = 0
    · simp [hd]
    · simp [character, h d hd]
  have hm := moment S v
  simp_rw [hterm, sum_outcome S hS] at hm
  have hoverlap : ((S.filter fun x => x + v ∈ S).card : ℝ) = S.card := by
    simpa only [one_mul] using (div_eq_iff hcard).mp hm.symm
  have hfilter : S.filter (fun x => x + v ∈ S) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by exact_mod_cast hoverlap.ge)
  intro x hx
  exact (Finset.mem_filter.mp (show x ∈ S.filter (fun x => x + v ∈ S) by rwa [hfilter])).2

private lemma pair_annihilator {n : ℕ} (x y v : Word n) (hxy : x ≠ y) :
    (∀ d, outcome {x, y} d ≠ 0 → parity d v = 0) ↔ v = 0 ∨ v = x + y := by
  constructor
  · intro h
    let S : Finset (Word n) := {x, y}
    have hmem : x ∈ S := by simp [S]
    have ht := translates_of_annihilates S ⟨x, hmem⟩ v h x hmem
    rcases (show x + v = x ∨ x + v = y by simpa [S] using ht) with hv | hv
    · exact Or.inl (add_left_cancel (show x + v = x + 0 by simpa using hv))
    · have heq : x + (x + v) = x + y := congrArg (x + ·) hv
      exact Or.inr (by simpa only [← add_assoc, ZModModule.add_self, zero_add] using heq)
  · rintro (rfl | rfl) d hd
    · exact parity_zero_right d
    · by_contra hp
      exact hd (by simp [pair_outcome x y d hxy, hp])

private lemma full_fiber_outcome :
    outcome ((squareFiber 21 21 1).image (bits 5)) (bits 5 16) = 1 / 32 := by
  have hfiber : squareFiber 21 21 1 = {1, 8, 13, 20} := by decide
  have hcard : (({1, 8, 13, 20} : Finset ℕ).image (bits 5)).card = 4 := by decide
  have hwords : Fintype.card (Word 5) = 32 := by simp [ZMod.card]
  rw [hfiber, outcome, hcard, hwords]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [Finset.sum_insert (by decide : bits 5 1 ∉ ({bits 5 8, bits 5 13, bits 5 20} : Finset _)),
    Finset.sum_insert (by decide : bits 5 8 ∉ ({bits 5 13, bits 5 20} : Finset _)),
    Finset.sum_insert (by decide : bits 5 13 ∉ ({bits 5 20} : Finset _)), Finset.sum_singleton]
  norm_num [character,
    show parity (bits 5 16) (bits 5 1) = 0 by decide,
    show parity (bits 5 16) (bits 5 8) = 0 by decide,
    show parity (bits 5 16) (bits 5 13) = 0 by decide,
    show parity (bits 5 16) (bits 5 20) ≠ 0 by decide]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_431076.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n S hS
    refine ⟨?_, OMA.sum_outcome S hS, OMA.moment S⟩
    intro d
    unfold outcome
    positivity
  · exact fun _ x y d hxy => OMA.pair_outcome x y d hxy
  · exact fun _ x y v hxy => OMA.pair_annihilator x y v hxy
  · exact ⟨by decide, by decide, OMA.full_fiber_outcome⟩
  · have h₁ : squareFiber 21 11 1 = {1, 8} := by decide
    have h₄ : squareFiber 21 11 4 = {2, 5} := by decide
    have hm : bits 5 1 + bits 5 8 ≠ bits 5 2 + bits 5 5 := by decide
    refine ⟨h₁, h₄, hm, ?_⟩
    intro v hv₁ hv₄
    simp only [h₁, h₄, Finset.image_insert, Finset.image_singleton] at hv₁ hv₄
    have h18 : bits 5 1 ≠ bits 5 8 := by decide
    have h25 : bits 5 2 ≠ bits 5 5 := by decide
    rcases (OMA.pair_annihilator _ _ v h18).mp hv₁ with hv | hv
    · exact hv
    · rcases (OMA.pair_annihilator _ _ v h25).mp hv₄ with hv' | hv'
      · exact hv'
      · exact (hm (hv.symm.trans hv')).elim
