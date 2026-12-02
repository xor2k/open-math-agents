import OMAReductions.R_oeis_a279141_R1_H1_R1
import Mathlib

open OMA.S_oeis_a279141

/- As in @braklouis's edge certificate, the strip is indexed by depth
`d = t - x`. Bit `64 * d + y + 31` records whether a cell differs from the
alternating background. Each block of 64 bits has one padding bit, which
supplies the background at either transverse boundary. -/
private def stripMask : ℕ := ((2 ^ 2048 - 1) / (2 ^ 64 - 1)) * (2 ^ 63 - 1)

/- Rule 137 lights a dark center with no live neighbors and preserves a live
center with an odd number of live neighbors. -/
private def nextWord (background : Bool) (w : ℕ) : ℕ :=
  let actual (v : ℕ) := if background then stripMask ^^^ v else v
  let center := actual (w <<< 64)
  let east := actual (w <<< 128)
  let west := actual w
  let north := actual (w <<< 63)
  let south := actual (w <<< 65)
  let births := stripMask ^^^ (center ||| east ||| west ||| north ||| south)
  let survivors := center &&& (east ^^^ west ^^^ north ^^^ south)
  let live := births ||| survivors
  stripMask &&& (if background then live else stripMask ^^^ live)

private def phase (t : ℕ) : Bool := decide (t % 2 = 1)

private def word : ℕ → ℕ
  | 0 => 2 ^ 31
  | t + 1 => nextWord (phase t) (word t)

private def signedBit (w : ℕ) (i : ℤ) : Bool :=
  if 0 ≤ i then w.testBit i.toNat else false

private def stripIndex (d y : ℤ) : ℤ := 64 * d + y + 31

private def stripCell (t : ℕ) (d y : ℤ) : Bool :=
  phase t ^^ signedBit (word t) (stripIndex d y)

private theorem signedBit_and (a b : ℕ) (i : ℤ) :
    signedBit (a &&& b) i = (signedBit a i && signedBit b i) := by
  by_cases h : 0 ≤ i <;> simp [signedBit, h]

private theorem signedBit_or (a b : ℕ) (i : ℤ) :
    signedBit (a ||| b) i = (signedBit a i || signedBit b i) := by
  by_cases h : 0 ≤ i <;> simp [signedBit, h]

private theorem signedBit_xor (a b : ℕ) (i : ℤ) :
    signedBit (a ^^^ b) i = (signedBit a i ^^ signedBit b i) := by
  by_cases h : 0 ≤ i <;> simp [signedBit, h]

private theorem signedBit_shift (w : ℕ) (i : ℤ) (k : ℕ) :
    signedBit (w <<< k) i = signedBit w (i - k) := by
  by_cases hk : (k : ℤ) ≤ i
  · have hi : 0 ≤ i := by omega
    simp [signedBit, hi, hk]
  · by_cases hi : 0 ≤ i <;> simp [signedBit, hi, hk]

private theorem rule137 (c e w n s : Bool) :
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      (!(c || e || w || n || s) || (c && (e ^^ w ^^ n ^^ s))) := by
  revert c e w n s
  decide

private theorem nextWord_bit (p : Bool) (w : ℕ) (i : ℤ)
    (hm : signedBit stripMask i = true) :
    let c := p ^^ signedBit w (i - 64)
    let e := p ^^ signedBit w (i - 128)
    let west := p ^^ signedBit w i
    let n := p ^^ signedBit w (i - 63)
    let s := p ^^ signedBit w (i - 65)
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + west.toNat + n.toNat + s.toNat)) =
      ((!p) ^^ signedBit (nextWord p w) i) := by
  dsimp only
  rw [rule137]
  cases p <;>
    simp [nextWord, signedBit_and, signedBit_or, signedBit_xor, signedBit_shift, hm]

private theorem phase_next (t : ℕ) : phase (t + 1) = !(phase t) := by
  by_cases h : t % 2 = 1
  · simp [phase, h, show (t + 1) % 2 ≠ 1 by omega]
  · simp [phase, h, show (t + 1) % 2 = 1 by omega]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem mask_bits : ∀ i : Fin 2048,
    stripMask.testBit i = decide (i.val % 64 ≠ 63) := by
  decide +kernel

private theorem signedBit_mask {i : ℤ} (h₀ : 0 ≤ i) (hi : i < 2048) :
    signedBit stripMask i = decide (i % 64 ≠ 63) := by
  have h := mask_bits ⟨i.toNat, by omega⟩
  change stripMask.testBit i.toNat = decide (i.toNat % 64 ≠ 63) at h
  rw [signedBit, if_pos h₀, h]
  simp only [show i.toNat % 64 ≠ 63 ↔ i % 64 ≠ 63 by omega]

private theorem stripMask_at (d y : ℤ) (hd : d ≤ 31) (hy₀ : -32 ≤ y) (hy₁ : y ≤ 32) :
    signedBit stripMask (stripIndex d y) = decide (0 ≤ d ∧ -31 ≤ y ∧ y ≤ 31) := by
  by_cases hi : 0 ≤ stripIndex d y
  · have hmax : stripIndex d y < 2048 := by unfold stripIndex; omega
    rw [signedBit_mask hi hmax, decide_eq_decide, stripIndex, add_assoc,
      Int.mul_add_emod_self_left]
    unfold stripIndex at hi
    omega
  · have hout : ¬ (0 ≤ d ∧ -31 ≤ y ∧ y ≤ 31) := by unfold stripIndex at hi; omega
    simp [signedBit, hi, hout]

private theorem initial_bit (i : ℤ) : signedBit (word 0) i = decide (i = 31) := by
  by_cases hi : 0 ≤ i
  · have h : (31 : ℕ) = i.toNat ↔ i = 31 := by omega
    simp only [word, signedBit, if_pos hi, Nat.testBit_two_pow, h]
  · simp [signedBit, hi, show i ≠ 31 by omega]

private theorem padding_bit (t : ℕ) (i : ℤ)
    (hm : signedBit stripMask i = false) (hi : i ≠ 31) :
    signedBit (word t) i = false := by
  cases t with
  | zero => simp [initial_bit, hi]
  | succ t => simp [word, nextWord, signedBit_and, hm]

private theorem strip_boundary (t : ℕ) (d y : ℤ) (hd : d ≤ 31)
    (hy₀ : -32 ≤ y) (hy₁ : y ≤ 32) (h : ¬ (0 ≤ d ∧ -31 ≤ y ∧ y ≤ 31)) :
    cell 137 t ((t : ℤ) - d) y = stripCell t d y := by
  have habs : (t : ℤ) < |(t : ℤ) - d| + |y| := by
    have hxAbs := le_abs_self ((t : ℤ) - d)
    have hyAbs := le_abs_self y
    have hyNegAbs := neg_le_abs y
    omega
  rw [OMA.R_oeis_a279141_R1.outside _ _ _ habs]
  have hm : signedBit stripMask (stripIndex d y) = false := by
    rw [stripMask_at d y hd hy₀ hy₁]
    exact decide_eq_false h
  have hseed : stripIndex d y ≠ 31 := by unfold stripIndex; omega
  simp [stripCell, padding_bit t _ hm hseed, phase]

private theorem strip_sound (t : ℕ) (d y : ℤ)
    (hd : d ≤ 31) (hy₀ : -32 ≤ y) (hy₁ : y ≤ 32) :
    cell 137 t ((t : ℤ) - d) y = stripCell t d y := by
  induction t generalizing d y with
  | zero =>
    have h : ((0 : ℤ) - d = 0 ∧ y = 0) ↔ stripIndex d y = 31 := by
      unfold stripIndex
      omega
    simp only [cell, Nat.cast_zero, stripCell, initial_bit, show phase 0 = false by decide,
      Bool.false_xor, h]
  | succ t ih =>
    by_cases h : 0 ≤ d ∧ -31 ≤ y ∧ y ≤ 31
    · have hm : signedBit stripMask (stripIndex d y) = true := by
        rw [stripMask_at d y hd hy₀ hy₁]
        exact decide_eq_true h
      have hc : ((t + 1 : ℕ) : ℤ) - d = (t : ℤ) - (d - 1) := by omega
      have he : ((t + 1 : ℕ) : ℤ) - d + 1 = (t : ℤ) - (d - 2) := by omega
      have hw : ((t + 1 : ℕ) : ℤ) - d - 1 = (t : ℤ) - d := by omega
      rw [cell]
      dsimp only
      rw [he, hw, hc, ih (d - 1) y (by omega) hy₀ hy₁,
        ih (d - 2) y (by omega) hy₀ hy₁, ih d y hd hy₀ hy₁,
        ih (d - 1) (y + 1) (by omega) (by omega) (by omega),
        ih (d - 1) (y - 1) (by omega) (by omega) (by omega)]
      have hcenter : stripIndex d y - 64 = stripIndex (d - 1) y := by unfold stripIndex; omega
      have heast : stripIndex d y - 128 = stripIndex (d - 2) y := by unfold stripIndex; omega
      have hnorth : stripIndex d y - 63 = stripIndex (d - 1) (y + 1) := by unfold stripIndex; omega
      have hsouth : stripIndex d y - 65 = stripIndex (d - 1) (y - 1) := by unfold stripIndex; omega
      simpa only [stripCell, word, phase_next, hcenter, heast, hnorth, hsouth] using
        nextWord_bit (phase t) (word t) (stripIndex d y) hm
    · exact strip_boundary (t + 1) d y hd hy₀ hy₁ h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem cycle_start : word 66 = word 34 := by
  decide +kernel

private theorem word_cycle (n : ℕ) : word (n + 66) = word (n + 34) := by
  induction n with
  | zero => exact cycle_start
  | succ n ih =>
    change nextWord (phase (n + 66)) (word (n + 66)) =
      nextWord (phase (n + 34)) (word (n + 34))
    have hp : phase (n + 66) = phase (n + 34) := by
      unfold phase
      rw [show (n + 66) % 2 = (n + 34) % 2 by omega]
    rw [ih, hp]

private theorem strip_cycle (t : ℕ) (ht : 34 ≤ t) (d y : ℤ) :
    stripCell (t + 32) d y = stripCell t d y := by
  have hw := word_cycle (t - 34)
  rw [show t - 34 + 66 = t + 32 by omega, show t - 34 + 34 = t by omega] at hw
  have hp : phase (t + 32) = phase t := by
    unfold phase
    rw [show (t + 32) % 2 = t % 2 by omega]
  simp only [stripCell, hw, hp]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem finite_dark : ∀ (t : Fin 42) (d : Fin 17),
    3 ≤ (t.val + 24 : ℤ) - (d.val + 15 : ℤ) →
    (9 * (t.val + 24 : ℤ) + 1 - (d.val + 15 : ℤ)) % 24 = 0 →
    stripCell (t.val + 24) (d.val + 15 : ℤ) 1 = false := by
  decide +kernel

private theorem strip_dark (t : ℕ) (d : ℤ) (ht : 24 ≤ t)
    (hd₀ : 15 ≤ d) (hd₁ : d ≤ 31) (hx : 3 ≤ (t : ℤ) - d)
    (hr : (9 * (t : ℤ) + 1 - d) % 24 = 0) : stripCell t d 1 = false := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < 66
    · let i : Fin 42 := ⟨t - 24, by omega⟩
      let j : Fin 17 := ⟨(d - 15).toNat, by omega⟩
      have hi : i.val + 24 = t := by dsimp [i]; omega
      have hi' : (i.val + 24 : ℤ) = (t : ℤ) := by exact_mod_cast hi
      have hj : (j.val + 15 : ℤ) = d := by dsimp [j]; omega
      simpa only [hi, hj] using
        finite_dark i j (by rwa [hi', hj]) (by rwa [hi', hj])
    · let s := t - 32
      have he : s + 32 = t := by dsimp [s]; omega
      have hs : 34 ≤ s := by omega
      rw [← he, strip_cycle s hs]
      exact ih s (by omega) (by omega) (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a279141_R1_H1_R1.H1 := by
  intro t x ht hx hlo hhi hm
  let d : ℤ := (t : ℤ) - x
  have hd : (t : ℤ) - d = x := by dsimp [d]; omega
  have hd₀ : 15 ≤ d := by dsimp [d]; omega
  have hd₁ : d ≤ 31 := by dsimp [d]; omega
  rw [← hd, strip_sound t d 1 hd₁ (by decide) (by decide)]
  exact strip_dark t d ht hd₀ hd₁ (by omega) (by omega)
