import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1
import Mathlib

open CollatzConjecture

private def sieveStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < 1048576 ∨ p.1 % 2 = 1 then p
  else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
  else (3 * p.1, 3 * p.2 + 1)

private def fastSieve : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | t + 1, a, b =>
    if a < 1048576 ∨ a % 2 = 1 then b
    else if b % 2 = 0 then fastSieve t (a / 2) (b / 2)
    else fastSieve t (3 * a) (3 * b + 1)

private lemma sieveStep_fixed (p : ℕ × ℕ) (hstop : p.1 < 1048576 ∨ p.1 % 2 = 1) (t : ℕ) :
    sieveStep^[t] p = p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, sieveStep, if_pos hstop]

private lemma fastSieve_eq (t : ℕ) : ∀ p : ℕ × ℕ,
    fastSieve t p.1 p.2 = (sieveStep^[t] p).2 := by
  induction t with
  | zero => intro p; rfl
  | succ t ih =>
    intro p
    simp only [fastSieve]
    by_cases hstop : p.1 < 1048576 ∨ p.1 % 2 = 1
    · rw [if_pos hstop, sieveStep_fixed p hstop (t + 1)]
    · rw [if_neg hstop, Function.iterate_succ_apply]
      have hs : sieveStep p =
          if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1, 3 * p.2 + 1) := by
        unfold sieveStep; exact if_neg hstop
      rw [hs]
      split_ifs with hb
      · exact ih (p.1 / 2, p.2 / 2)
      · exact ih (3 * p.1, 3 * p.2 + 1)

private def fastDrops (start cur : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let nxt := if cur % 2 = 0 then cur / 2 else 3 * cur + 1
    if nxt < start then true else fastDrops start nxt fuel

private lemma collatzStep_eq (n : ℕ) :
    collatzStep n = if n % 2 = 0 then n / 2 else 3 * n + 1 := by
  unfold collatzStep
  simp [Nat.even_iff]

private lemma fastDrops_sound (start cur fuel : ℕ) :
    fastDrops start cur fuel = true → ∃ i, collatzStep^[i] cur < start := by
  induction fuel generalizing cur with
  | zero => simp [fastDrops]
  | succ fuel ih =>
    intro h
    simp only [fastDrops] at h
    set nxt := if cur % 2 = 0 then cur / 2 else 3 * cur + 1
    have hnxt : nxt = collatzStep cur := (collatzStep_eq cur).symm
    split_ifs at h with hlt
    · exact ⟨1, by simpa [hnxt] using hlt⟩
    · obtain ⟨i, hi⟩ := ih nxt h
      exact ⟨i + 1, by rwa [Function.iterate_succ_apply, ← hnxt]⟩

private def checkOne (n : ℕ) : Bool :=
  if n ≤ fastSieve 32 1048576 n then fastDrops n n 290 else true

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne lo && checkRange (lo + 1) len

private lemma checkRange_sound (lo len : ℕ) (h : checkRange lo len = true) :
    ∀ n, lo ≤ n → n < lo + len → checkOne n = true := by
  induction len generalizing lo with
  | zero => intro n h1 h2; omega
  | succ len ih =>
    intro n h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 n hlt (by omega)

private lemma chunk0 : checkRange 600000 30000 = true := by decide +kernel
private lemma chunk1 : checkRange 630000 30000 = true := by decide +kernel
private lemma chunk2 : checkRange 660000 30000 = true := by decide +kernel
private lemma chunk3 : checkRange 690000 30000 = true := by decide +kernel
private lemma chunk4 : checkRange 720000 30000 = true := by decide +kernel
private lemma chunk5 : checkRange 750000 30000 = true := by decide +kernel
private lemma chunk6 : checkRange 780000 30000 = true := by decide +kernel
private lemma chunk7 : checkRange 810000 30000 = true := by decide +kernel
private lemma chunk8 : checkRange 840000 30000 = true := by decide +kernel
private lemma chunk9 : checkRange 870000 30000 = true := by decide +kernel

private lemma checkAll (n : ℕ) (h1 : 600000 ≤ n) (h2 : n < 900000) : checkOne n = true := by
  by_cases c0 : n < 630000
  · exact checkRange_sound 600000 30000 chunk0 n h1 c0
  · by_cases c1 : n < 660000
    · exact checkRange_sound 630000 30000 chunk1 n (by omega) c1
    · by_cases c2 : n < 690000
      · exact checkRange_sound 660000 30000 chunk2 n (by omega) c2
      · by_cases c3 : n < 720000
        · exact checkRange_sound 690000 30000 chunk3 n (by omega) c3
        · by_cases c4 : n < 750000
          · exact checkRange_sound 720000 30000 chunk4 n (by omega) c4
          · by_cases c5 : n < 780000
            · exact checkRange_sound 750000 30000 chunk5 n (by omega) c5
            · by_cases c6 : n < 810000
              · exact checkRange_sound 780000 30000 chunk6 n (by omega) c6
              · by_cases c7 : n < 840000
                · exact checkRange_sound 810000 30000 chunk7 n (by omega) c7
                · by_cases c8 : n < 870000
                  · exact checkRange_sound 840000 30000 chunk8 n (by omega) c8
                  · exact checkRange_sound 870000 30000 chunk9 n (by omega) h2

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H1 := by
  intro n hn1 hn2 hsurv
  dsimp only at hsurv
  have hdiv : n / 1048576 = 0 := Nat.div_eq_of_lt (by omega)
  have hmod : n % 1048576 = n := Nat.mod_eq_of_lt (by omega)
  rw [hdiv, hmod, Nat.mul_zero, Nat.zero_add] at hsurv
  change n ≤ (sieveStep^[32] (1048576, n)).2 at hsurv
  rw [← fastSieve_eq 32 (1048576, n)] at hsurv
  have hcheck := checkAll n hn1 hn2
  unfold checkOne at hcheck
  rw [if_pos hsurv] at hcheck
  exact fastDrops_sound n n 290 hcheck
