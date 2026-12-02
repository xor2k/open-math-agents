import OMAStatements.S_oeis_a179118
import Mathlib.Tactic

namespace OMA
open S_oeis_a179118

private theorem repeat_add (a b x : Nat) :
    repeatCollatz (a + b) x = repeatCollatz b (repeatCollatz a x) := by
  induction a generalizing x with
  | zero => simp [repeatCollatz]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (collatzStep x)

/-- A block of halvings, counting the odd steps separately. -/
private def accelerated : Nat → Nat → Nat × Nat
  | 0, x => (x, 0)
  | k + 1, x =>
    if x % 2 = 0 then accelerated k (x / 2)
    else
      let (y, b) := accelerated k ((3 * x + 1) / 2)
      (y, b + 1)

private theorem accelerated_correct (k x : Nat) :
    (accelerated k x).1 = repeatCollatz (k + (accelerated k x).2) x ∧
      (accelerated k x).2 ≤ k := by
  induction k generalizing x with
  | zero => simp [accelerated, repeatCollatz]
  | succ k ih =>
    by_cases hx : x % 2 = 0
    · simp only [accelerated, if_pos hx]
      have h := ih (x / 2)
      refine ⟨?_, by omega⟩
      rw [show k + 1 + (accelerated k (x / 2)).2 =
        (k + (accelerated k (x / 2)).2) + 1 by omega]
      simpa only [repeatCollatz, collatzStep, if_pos hx] using h.1
    · simp only [accelerated, if_neg hx]
      have h := ih ((3 * x + 1) / 2)
      cases he : accelerated k ((3 * x + 1) / 2) with
      | mk y b =>
        rw [he] at h
        change y = repeatCollatz (k + b) ((3 * x + 1) / 2) ∧ b ≤ k at h
        change y = repeatCollatz (k + 1 + (b + 1)) x ∧ b + 1 ≤ k + 1
        have hy : (3 * x + 1) % 2 = 0 := by omega
        refine ⟨?_, by omega⟩
        rw [show k + 1 + (b + 1) = ((k + b) + 1) + 1 by omega]
        simpa only [repeatCollatz, collatzStep, if_neg hx, if_pos hy] using h.1

private theorem accelerated_offset (k q r : Nat) :
    accelerated k (2 ^ k * q + r) =
      (3 ^ (accelerated k r).2 * q + (accelerated k r).1, (accelerated k r).2) := by
  induction k generalizing q r with
  | zero => simp [accelerated]
  | succ k ih =>
    have hx : 2 ^ (k + 1) * q + r = 2 * (2 ^ k * q) + r := by
      rw [pow_succ]
      ring
    have hm : (2 * (2 ^ k * q) + r) % 2 = r % 2 := by omega
    by_cases hr : r % 2 = 0
    · simp only [accelerated, hx, hm, if_pos hr]
      have hdiv : (2 * (2 ^ k * q) + r) / 2 = 2 ^ k * q + r / 2 := by omega
      rw [hdiv]
      exact ih q (r / 2)
    · simp only [accelerated, hx, hm, if_neg hr]
      have hdiv : (3 * (2 * (2 ^ k * q) + r) + 1) / 2 =
          2 ^ k * (3 * q) + (3 * r + 1) / 2 := by
        rw [show 2 ^ k * (3 * q) = 3 * (2 ^ k * q) by ring]
        omega
      rw [hdiv, ih]
      cases accelerated k ((3 * r + 1) / 2) with
      | mk y b =>
        change (3 ^ b * (3 * q) + y, b + 1) = (3 ^ (b + 1) * q + y, b + 1)
        rw [pow_succ, Nat.mul_assoc]

/-- At offset `32 * r`, store the multiplier, the final residue and the odd-step count
for eight accelerated steps starting at the residue `r`. -/
private def blockTable : Nat :=
  0x233419a11d11488b185b02d9185b02d91859e2d9141e40f3141dc0f3141e40f3141d80f3141d80f3100a0051100a0051141d20f3141d20f30c03401b100a00511d00688b100980511009805110098051185442d90c03401b185382d90c03401b1852a2d910094051100940511009405108010009080100091850e2d90c03401b184fc2d9184fc2d91008e0511008e051141a20f31008e0510c02e01b1008e0511419c0f31419c0f30801000908010009141940f3141940f31008605108010009184a22d9184a22d90c02c01b0c02c01b100820510c02c01b100800510c02c01b1417c0f30800e0090800e0090800e009141780f3141780f31007c051080100091ccd088b1416c0f31416c0f31416c0f3141660f30c02801b100760510c02801b1415e0f31415e0f30c02801b0c02801b0c02601b0c02601b0c02601b0c02801b1414e0f3100700511007005110070051141480f3040040031cb6288b04004003183be2d9141420f3141420f3141420f31006a0511006a051141360f3040040031caae88b141300f3141300f3141300f31837a2d90c02201b100620510c02201b0c02001b0c02001b0c02201b0c02201b1005e0511005e0511005e0510c02201b141120f3141120f30800a0090800a0091410c0f30800a009183162d90800a009100560511005805110058051100580510c01c01b0c01c01b140fa0f3040040031c88a88b182d82d9140f20f3140f20f3140ec0f310050051182bc2d9100500511004c0511004c0510c01a01b0c01a01b1004a0511004a051080080090c01a01b1827e2d9140d60f3140d60f3140d60f3140ce0f308008009140ca0f3080080091c6f488b0c01601b0c01601b0c01601b0c01601b0c01601b140bc0f308008009140b60f3140b60f30c01401b0c01401b1820e2d90c01401b1003a0510c01401b10038051100380510400200304002003181e42d9181e42d9140a00f304002003140980f3140980f310034051100340510c01001b100340511408e0f3100340511819c2d90c01001b0c01001b0c01001b1002c0511002c0510c00e01b040020031816c2d91816c2d910028051100280511002605110028051140700f310028051181422d9181422d9080040090800400910022051100220511002205108004009181122d90c00a01b0c00a01b0c00a01b1001c05108004009180f22d9080040091404c0f31001a0511001a0511001a0510c00801b0c00801b1001605108004009180b62d91001405110014051100140511c1e488b08002009140340f30800200910010051100100510800200908002009140280f3140280f30c00401b080020091000a0511000a0510c00401b0c00401b100080510c00401b140140f30c00401b140100f30c00201b0c00201b0c00201b10004051100040511000205100000001

private def blockEntry (r : Nat) : Nat := (blockTable >>> (r * 32)) &&& 4294967295

private def blockMultiplier (r : Nat) : Nat := blockEntry r &&& 8191
private def blockResidue (r : Nat) : Nat := (blockEntry r >>> 13) &&& 8191
private def blockOdds (r : Nat) : Nat := blockEntry r >>> 26

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem blockTable_correct :
    ∀ r : Fin 256, blockMultiplier r = 3 ^ (accelerated 8 r).2 ∧
      blockResidue r = (accelerated 8 r).1 ∧ blockOdds r = (accelerated 8 r).2 := by
  decide +kernel

private def advance (x : Nat) : Nat × Nat :=
  let r := x &&& 255
  ((x >>> 8) * blockMultiplier r + blockResidue r, 8 + blockOdds r)

private theorem advance_correct (x : Nat) :
    (advance x).1 = repeatCollatz (advance x).2 x ∧ 8 ≤ (advance x).2 ∧
      (advance x).2 ≤ 16 := by
  have hr : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
  have hq : x >>> 8 = x / 256 := Nat.shiftRight_eq_div_pow x 8
  have ht := blockTable_correct ⟨x % 256, Nat.mod_lt _ (by decide)⟩
  change blockMultiplier (x % 256) = _ ∧ blockResidue (x % 256) = _ ∧
    blockOdds (x % 256) = _ at ht
  have ha := accelerated_offset 8 (x / 256) (x % 256)
  rw [show 2 ^ 8 * (x / 256) + x % 256 = x by
    simpa [Nat.add_comm] using Nat.mod_add_div x 256] at ha
  have hc := accelerated_correct 8 x
  rw [ha] at hc
  obtain ⟨hm, hy, hb⟩ := ht
  simp only [advance, hr, hq, hm, hy, hb]
  rw [Nat.mul_comm (x / 256)]
  exact ⟨hc.1, by have := hc.2; omega, by have := hc.2; omega⟩

private def blocks : Nat → Nat → Nat → Nat × Nat
  | 0, t, x => (t, x)
  | k + 1, t, x =>
    if 16 ≤ t then
      let (y, d) := advance x
      blocks k (t - d) y
    else (t, x)

private def groups : Nat → Nat → Nat → Nat × Nat
  | 0, t, x => (t, x)
  | k + 1, t, x =>
    if 16 ≤ t then
      let (r, y) := blocks 64 t x
      groups k r y
    else (t, x)

private def iterate (t x : Nat) : Nat :=
  let (r, y) := groups (t / 512 + 1) t x
  repeatCollatz r y

private theorem blocks_correct (k t x : Nat) :
    let (r, y) := blocks k t x
    repeatCollatz r y = repeatCollatz t x := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    by_cases ht : 16 ≤ t
    · simp only [blocks, if_pos ht]
      have ha := advance_correct x
      cases he : advance x with
      | mk y d =>
        rw [he] at ha
        change y = repeatCollatz d x ∧ 8 ≤ d ∧ d ≤ 16 at ha
        calc
          (let (r, z) := blocks k (t - d) y; repeatCollatz r z) =
              repeatCollatz (t - d) y := ih (t - d) y
          _ = repeatCollatz t x := by
            rw [ha.1, ← repeat_add, Nat.add_sub_of_le (ha.2.2.trans ht)]
    · simp only [blocks, if_neg ht]

private theorem groups_correct (k t x : Nat) :
    let (r, y) := groups k t x
    repeatCollatz r y = repeatCollatz t x := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    by_cases ht : 16 ≤ t
    · simp only [groups, if_pos ht]
      have hb := blocks_correct 64 t x
      cases he : blocks 64 t x with
      | mk r y =>
        rw [he] at hb
        exact (ih r y).trans hb
    · simp only [groups, if_neg ht]

private theorem iterate_correct (t x : Nat) : iterate t x = repeatCollatz t x :=
  groups_correct (t / 512 + 1) t x

private theorem initial_three (x : Nat) :
    repeatCollatz 3 (4 * x + 1) = 3 * x + 1 := by
  have h₁ : collatzStep (4 * x + 1) = 12 * x + 4 := by
    have h : (4 * x + 1) % 2 ≠ 0 := by omega
    simp [collatzStep, h]
    omega
  have h₂ : collatzStep (12 * x + 4) = 6 * x + 2 := by
    have h : (12 * x + 4) % 2 = 0 := by omega
    simp [collatzStep, h]
    omega
  have h₃ : collatzStep (6 * x + 2) = 3 * x + 1 := by
    have h : (6 * x + 2) % 2 = 0 := by omega
    simp [collatzStep, h]
    omega
  change collatzStep (collatzStep (collatzStep _)) = _
  rw [h₁, h₂, h₃]

private theorem initial_even_aux (k x : Nat) :
    repeatCollatz (3 * k) (4 ^ k * x + 1) = 3 ^ k * x + 1 := by
  induction k generalizing x with
  | zero => simp [repeatCollatz]
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 + 3 * k by omega, repeat_add,
      show 4 ^ (k + 1) * x = 4 * (4 ^ k * x) by rw [pow_succ]; ring,
      initial_three, show 3 * (4 ^ k * x) = 4 ^ k * (3 * x) by ring,
      ih, pow_succ, Nat.mul_assoc]

/-- After `n + phase n` steps from `2^n + 1`, the power of two has become a power of
three. The two parities of `n` end at different positions in the cycle of 1. -/
private def phase (n : Nat) : Nat := (n + 1) / 2
private def seed (n : Nat) : Nat := 3 ^ phase n + (1 + n % 2)

private theorem initial (n : Nat) :
    repeatCollatz (n + phase n) (2 ^ n + 1) = seed n := by
  have pow_even (k : Nat) : 2 ^ (2 * k) = 4 ^ k := by
    rw [pow_mul]
    rfl
  have even_aux (k x : Nat) :
      repeatCollatz (3 * k) (4 ^ k * x + 1) = 3 ^ k * x + 1 := initial_even_aux k x
  by_cases hn : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    have hp : phase n = n / 2 := by unfold phase; omega
    rw [seed, hp, hn, Nat.add_zero, show n + n / 2 = 3 * (n / 2) by omega]
    conv_lhs => rw [show 2 ^ n = 4 ^ (n / 2) by conv_lhs => rw [he]; rw [pow_even]]
    simpa only [Nat.mul_one] using even_aux (n / 2) 1
  · have he : n = 2 * (n / 2) + 1 := by omega
    have hp : phase n = n / 2 + 1 := by unfold phase; omega
    have hr : n % 2 = 1 := by omega
    have hpow : 2 ^ n = 4 ^ (n / 2) * 2 := by
      conv_lhs => rw [he]
      rw [pow_succ, pow_even]
    rw [seed, hp, hr, hpow, show n + (n / 2 + 1) = 3 * (n / 2) + 2 by omega,
      repeat_add, even_aux, pow_succ]
    have h₁ : collatzStep (3 ^ (n / 2) * 2 + 1) = 6 * 3 ^ (n / 2) + 4 := by
      have h : (3 ^ (n / 2) * 2 + 1) % 2 ≠ 0 := by omega
      rw [collatzStep, if_neg h]
      omega
    have h₂ : collatzStep (6 * 3 ^ (n / 2) + 4) = 3 ^ (n / 2) * 3 + 2 := by
      have h : (6 * 3 ^ (n / 2) + 4) % 2 = 0 := by omega
      rw [collatzStep, if_pos h]
      omega
    change collatzStep (collatzStep _) = _
    rw [h₁, h₂]

private theorem trajectory (n t : Nat) (ht : phase n ≤ t) :
    repeatCollatz (n + t) (2 ^ n + 1) = iterate (t - phase n) (seed n) := by
  rw [iterate_correct, ← initial, ← repeat_add]
  congr 1
  omega

private theorem cycle (k : Nat) :
    repeatCollatz k 1 = 1 ∨ repeatCollatz k 1 = 2 ∨ repeatCollatz k 1 = 4 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [repeat_add]
    rcases ih with h | h | h <;> rw [h] <;> decide

private theorem no_earlier {n t : Nat} (h : 4 < repeatCollatz t (2 ^ n + 1))
    (i : Nat) (hi : i ≤ t) : repeatCollatz i (2 ^ n + 1) ≠ 1 := by
  intro he
  rw [← Nat.add_sub_of_le hi, repeat_add, he] at h
  rcases cycle (t - i) with h₁ | h₂ | h₄ <;> omega

private def heightOK (n h : Nat) : Bool :=
  decide (n + phase n + 3 ≤ h) && (iterate (h - 3 - n - phase n) (seed n) == 8)

private theorem heightOK_sound {n h : Nat} (hcheck : heightOK n h = true) : hasHeight n h := by
  simp only [heightOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨hle, hval⟩ := hcheck
  have he : repeatCollatz (h - 3) (2 ^ n + 1) = 8 := by
    rw [show h - 3 = n + (h - 3 - n) by omega, trajectory n (h - 3 - n) (by omega)]
    exact hval
  refine ⟨?_, ?_⟩
  · rw [show h = (h - 3) + 3 by omega, repeat_add, he]
    rfl
  · intro i hi
    by_cases hsmall : i ≤ h - 3
    · apply no_earlier (t := h - 3) _ i hsmall
      rw [he]
      decide
    · have hrest : i = (h - 3) + 1 ∨ i = (h - 3) + 2 := by omega
      rcases hrest with h₁ | h₂
      · rw [h₁, repeat_add, he]
        decide
      · rw [h₂, repeat_add, he]
        decide

private theorem height_unique {n h k : Nat} (hh : hasHeight n h) (hk : hasHeight n k) : h = k := by
  rcases lt_trichotomy h k with hlt | heq | hgt
  · exact False.elim (hk.2 h hlt hh.1)
  · exact heq
  · exact False.elim (hh.2 k hgt hk.1)

/-- Both trajectories are read at the same value of "steps minus starting index". -/
private def mergeOK (n p t : Nat) : Bool :=
  decide (33237 ≤ p ∧ p < n ∧ phase n ≤ t ∧ phase p ≤ t ∧ t ≤ 211631) &&
    let x := iterate (t - phase n) (seed n)
    let y := iterate (t - phase p) (seed p)
    decide (4 < x) && (x == y)

private theorem merge_sound {n p t : Nat} (hcheck : mergeOK n p t = true)
    (previous : ∀ i, 33237 ≤ i → i < n → hasHeight i (i + 211631)) :
    hasHeight n (n + 211631) := by
  simp only [mergeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨hp, hpn, hnt, hpt, ht⟩, hlarge, hsame⟩ := hcheck
  have hh := previous p hp hpn
  have hx := trajectory n t hnt
  have hy := trajectory p t hpt
  rw [← hx] at hlarge
  rw [← hx, ← hy] at hsame
  have suffix (d : Nat) :
      repeatCollatz (n + t + d) (2 ^ n + 1) = repeatCollatz (p + t + d) (2 ^ p + 1) := by
    rw [repeat_add (n + t), repeat_add (p + t), hsame]
  refine ⟨?_, ?_⟩
  · have hs := suffix (211631 - t)
    rw [show n + t + (211631 - t) = n + 211631 by omega,
      show p + t + (211631 - t) = p + 211631 by omega] at hs
    exact hs.trans hh.1
  · intro j hj
    by_cases hjt : j ≤ n + t
    · exact no_earlier hlarge j hjt
    · have h := suffix (j - (n + t))
      rw [show n + t + (j - (n + t)) = j by omega] at h
      rw [h]
      exact hh.2 _ (by omega)

private def joinsOK : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | n, (p, t) :: more => mergeOK n p t && joinsOK (n + 1) more

private theorem joins_sound {rows : List (Nat × Nat)} {next : Nat}
    (hcheck : joinsOK next rows = true)
    (previous : ∀ n, 33237 ≤ n → n < next → hasHeight n (n + 211631)) :
    ∀ n, 33237 ≤ n → n < next + rows.length → hasHeight n (n + 211631) := by
  induction rows generalizing next with
  | nil => simpa using previous
  | cons row more ih =>
    obtain ⟨p, t⟩ := row
    simp only [joinsOK, Bool.and_eq_true] at hcheck
    have hnext := merge_sound hcheck.1 previous
    have hp : ∀ n, 33237 ≤ n → n < next + 1 → hasHeight n (n + 211631) := by
      intro n hn hlt
      obtain hlt | rfl : n < next ∨ n = next := by omega
      · exact previous n hn hlt
      · exact hnext
    intro n hn hlt
    apply ih hcheck.2 hp n hn
    simp only [List.length_cons] at hlt
    omega

private def breakOK (row : Nat × Nat × Nat) : Bool :=
  let (b, h, k) := row
  heightOK b h && heightOK (b + 1) k && decide (h + 1 ≠ k)

private theorem break_sound {row : Nat × Nat × Nat} (hcheck : breakOK row = true) :
    ¬ ∃ h, hasHeight row.1 h ∧ hasHeight (row.1 + 1) (h + 1) := by
  obtain ⟨b, h, k⟩ := row
  simp only [breakOK, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rintro ⟨z, hz, hz'⟩
  have h₁ := height_unique hz (heightOK_sound hcheck.1.1)
  have h₂ := height_unique hz' (heightOK_sound hcheck.1.2)
  exact hcheck.2 (by omega)

private def gapsOK : Nat → List (Nat × Nat × Nat) → Bool
  | lo, [] => decide (38969 < lo)
  | lo, row :: more => decide (row.1 < lo + 1030) && gapsOK (row.1 + 1) more

private theorem gaps_cover {rows : List (Nat × Nat × Nat)} {lo start : Nat}
    (hcheck : gapsOK lo rows = true) (hle : lo ≤ start) (hstart : start ≤ 38969) :
    ∃ row ∈ rows, start ≤ row.1 ∧ row.1 < start + 1030 := by
  induction rows generalizing lo with
  | nil =>
    simp only [gapsOK, decide_eq_true_eq] at hcheck
    omega
  | cons row more ih =>
    simp only [gapsOK, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    by_cases h : start ≤ row.1
    · exact ⟨row, List.mem_cons_self, h, by omega⟩
    · obtain ⟨r, hr, h₁, h₂⟩ := ih hcheck.2 (by omega)
      exact ⟨r, List.mem_cons_of_mem _ hr, h₁, h₂⟩

private theorem longest_of_breaks {rows : List (Nat × Nat × Nat)}
    (hcover : gapsOK 0 rows = true) (hbreaks : rows.all breakOK = true)
    (start length height : Nat) (hrun : isRun start length height) :
    length ≤ 1030 := by
  by_contra! hlen
  have hstart : start ≤ 38969 := by have := hrun.2.1; omega
  obtain ⟨row, hmem, hlo, hhi⟩ := gaps_cover hcover (Nat.zero_le _) hstart
  have hc := List.all_eq_true.mp hbreaks row hmem
  have h₁ := hrun.2.2 (row.1 - start) (by omega)
  have h₂ := hrun.2.2 (row.1 - start + 1) (by omega)
  rw [Nat.add_sub_of_le hlo] at h₁
  rw [← Nat.add_assoc, Nat.add_sub_of_le hlo, ← Nat.add_assoc] at h₂
  exact break_sound hc ⟨_, h₁, h₂⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem firstHeight : hasHeight 33237 (33237 + 211631) :=
  heightOK_sound (by decide +kernel)

private theorem beforeJoins :
    ∀ n, 33237 ≤ n → n < 33238 → hasHeight n (n + 211631) := by
  intro n hlo hhi
  have he : n = 33237 := by omega
  subst n
  exact firstHeight

/- Each row lists an earlier index and the common value of steps minus index at the
   merger. The index being verified increases by one per row, starting at 33238. -/
private def joinRows0 : List (Nat × Nat) :=
  [(33237, 16622), (33237, 17108), (33239, 16625), (33237, 16720), (33241, 16624),
   (33237, 16925), (33243, 16656), (33239, 16797), (33245, 16626), (33239, 16667),
   (33247, 16629), (33247, 16638), (33249, 16628), (33237, 26729), (33237, 17735),
   (33251, 16643), (33253, 16630), (33251, 16732), (33255, 16633), (33252, 17670),
   (33257, 16632), (33251, 16737), (33259, 16677), (33257, 17060), (33261, 16634),
   (33255, 16700), (33263, 16637), (33252, 16784), (33265, 16636), (33255, 16697),
   (33265, 16645), (33267, 16651), (33269, 16638), (33252, 16767), (33271, 16641),
   (33271, 16645), (33273, 16640), (33271, 16676), (33257, 16855), (33251, 17324),
   (33277, 16642), (33257, 17031), (33279, 16645), (33276, 16672), (33281, 16644),
   (33277, 17097), (33283, 16663), (33237, 94497), (33285, 16646), (33252, 17378),
   (33287, 16649), (33287, 16676), (33289, 16648), (33283, 16824), (33287, 16706),
   (33292, 16661), (33293, 16650), (33291, 16696), (33295, 16653), (33277, 16889),
   (33297, 16652), (33297, 16825), (33297, 16757), (33285, 17049)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck0 : joinsOK 33238 joinRows0 = true := by
  decide +kernel

private def joinRows1 : List (Nat × Nat) :=
  [(33301, 16654), (33285, 16791), (33303, 16657), (33291, 16782), (33305, 16656),
   (33301, 16747), (33301, 16823), (33303, 16726), (33309, 16658), (33307, 16701),
   (33311, 16661), (33308, 16683), (33313, 16660), (33251, 17978), (33315, 16679),
   (33285, 17232), (33317, 16662), (33315, 16762), (33319, 16665), (33319, 16671),
   (33321, 16664), (33251, 18329), (33319, 16680), (33323, 16951), (33325, 16666),
   (33319, 16699), (33327, 16669), (33325, 16946), (33329, 16668), (33323, 16896),
   (33329, 16683), (33331, 16851), (33333, 16670), (33323, 16755), (33335, 16673),
   (33335, 16677), (33337, 16672), (33333, 16735), (33331, 16723), (33339, 16690),
   (33341, 16674), (33340, 16701), (33343, 16677), (33329, 16754), (33345, 16676),
   (33251, 18714), (33345, 16690), (33323, 17835), (33349, 16678), (33347, 16831),
   (33351, 16681), (33351, 16689), (33353, 16680), (33323, 17330), (33351, 16697),
   (33285, 20675), (33357, 16682), (33355, 16695), (33359, 16685), (33351, 16736),
   (33361, 16684), (33357, 16991), (33361, 16691), (33355, 16871)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck1 : joinsOK 33302 joinRows1 = true := by
  decide +kernel

private def joinRows2 : List (Nat × Nat) :=
  [(33365, 16686), (33347, 17099), (33367, 16689), (33365, 16764), (33369, 16688),
   (33367, 16841), (33371, 16752), (33367, 16777), (33373, 16690), (33373, 16734),
   (33375, 16693), (33323, 18010), (33377, 16692), (33377, 16719), (33379, 16706),
   (33377, 16753), (33381, 16694), (33377, 16765), (33383, 16697), (33375, 16724),
   (33385, 16696), (33377, 17153), (33387, 16736), (33387, 16722), (33389, 16698),
   (33389, 16713), (33391, 16701), (33357, 18103), (33393, 16700), (33393, 17172),
   (33387, 16893), (33285, 20201), (33397, 16702), (33393, 16913), (33399, 16705),
   (33399, 16709), (33401, 16704), (33399, 16752), (33395, 16794), (33397, 17009),
   (33405, 16706), (33405, 16763), (33407, 16709), (33407, 16721), (33409, 16708),
   (33405, 16813), (33411, 16738), (33397, 16803), (33413, 16710), (33395, 17013),
   (33415, 16713), (33415, 16746), (33417, 16712), (33411, 16806), (33415, 16786),
   (33411, 16753), (33421, 16714), (33285, 28917), (33423, 16717), (33405, 16974),
   (33425, 16716), (33423, 16928), (33423, 16883), (33423, 17476)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck2 : joinsOK 33366 joinRows2 = true := by
  decide +kernel

private def joinRows3 : List (Nat × Nat) :=
  [(33429, 16718), (33429, 16743), (33431, 16721), (33429, 16807), (33433, 16720),
   (33425, 16831), (33429, 16987), (33435, 16751), (33437, 16722), (33429, 16833),
   (33439, 16725), (33439, 16732), (33441, 16724), (33435, 16828), (33443, 16735),
   (33443, 16813), (33445, 16726), (33436, 16862), (33447, 16729), (33447, 16735),
   (33449, 16728), (33423, 18007), (33447, 16827), (33452, 16797), (33453, 16730),
   (33453, 16742), (33455, 16733), (33453, 16767), (33457, 16732), (33451, 17179),
   (33457, 16743), (33459, 17078), (33461, 16734), (33461, 16755), (33463, 16737),
   (33463, 16741), (33465, 16736), (33459, 16798), (33467, 16758), (33468, 16754),
   (33469, 16738), (33451, 17395), (33471, 16741), (33471, 16809), (33473, 16740),
   (33471, 16827), (33471, 16752), (33471, 16978), (33477, 16742), (33237, 67744),
   (33479, 16745), (33477, 16771), (33481, 16744), (33471, 17055), (33477, 16861),
   (33484, 16774), (33485, 16746), (33484, 16808), (33487, 16749), (33477, 16856),
   (33489, 16748), (33477, 16937), (33489, 16755), (33451, 17926)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck3 : joinsOK 33430 joinRows3 = true := by
  decide +kernel

private def joinRows4 : List (Nat × Nat) :=
  [(33493, 16750), (33491, 16775), (33495, 16753), (33493, 16792), (33497, 16752),
   (33479, 16912), (33479, 17801), (33500, 16791), (33501, 16754), (33493, 17045),
   (33503, 16757), (33499, 16775), (33505, 16756), (33503, 16812), (33503, 16808),
   (33507, 16769), (33509, 16758), (33479, 17892), (33511, 16761), (33511, 16870),
   (33513, 16760), (33500, 16922), (33513, 16778), (33515, 16783), (33517, 16762),
   (33515, 16791), (33519, 16765), (33515, 16892), (33521, 16764), (33500, 16994),
   (33521, 16773), (33479, 17941), (33525, 16766), (33525, 16781), (33527, 16769),
   (33527, 16773), (33529, 16768), (33525, 16836), (33531, 16816), (33531, 16789),
   (33533, 16770), (33531, 16811), (33535, 16773), (33511, 17623), (33537, 16772),
   (33537, 16841), (33537, 16789), (33479, 19043), (33541, 16774), (33541, 16846),
   (33543, 16777), (33543, 16787), (33545, 16776), (33537, 17116), (33541, 17198),
   (33548, 16801), (33549, 16778), (33548, 16872), (33551, 16781), (33548, 16798),
   (33553, 16780), (33500, 17743), (33551, 16789), (33555, 16821)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck4 : joinsOK 33494 joinRows4 = true := by
  decide +kernel

private def joinRows5 : List (Nat × Nat) :=
  [(33557, 16782), (33537, 16955), (33559, 16785), (33559, 16803), (33561, 16784),
   (33559, 16865), (33555, 17115), (33541, 18328), (33565, 16786), (33565, 16873),
   (33567, 16789), (33547, 16935), (33569, 16788), (33569, 16884), (33479, 20614),
   (33571, 16818), (33573, 16790), (33573, 16811), (33575, 16793), (33575, 16799),
   (33577, 16792), (33479, 43107), (33572, 16938), (33567, 16851), (33581, 16794),
   (33581, 16804), (33583, 16797), (33572, 18430), (33585, 16796), (33565, 17055),
   (33585, 16809), (33579, 17417), (33589, 16798), (33587, 16914), (33591, 16801),
   (33591, 16805), (33593, 16800), (33587, 16860), (33591, 16823), (33595, 16814),
   (33597, 16802), (33595, 16835), (33599, 16805), (33579, 17242), (33601, 16804),
   (33579, 16979), (33599, 16820), (33601, 17022), (33605, 16806), (33603, 16845),
   (33607, 16809), (33607, 16817), (33609, 16808), (33605, 16852), (33607, 16842),
   (33612, 16822), (33613, 16810), (33611, 16834), (33615, 16813), (33605, 16959),
   (33617, 16812), (33585, 16933), (33617, 16819), (33579, 31629)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck5 : joinsOK 33558 joinRows5 = true := by
  decide +kernel

private def joinRows6 : List (Nat × Nat) :=
  [(33621, 16814), (33617, 16912), (33623, 16817), (33619, 16825), (33625, 16816),
   (33621, 18310), (33589, 17282), (33627, 16847), (33629, 16818), (33628, 16966),
   (33631, 16821), (33631, 16832), (33633, 16820), (33628, 16875), (33631, 16842),
   (33635, 16843), (33637, 16822), (33627, 16912), (33639, 16825), (33639, 16859),
   (33641, 16824), (33627, 17120), (33639, 16875), (33644, 16857), (33645, 16826),
   (33643, 16843), (33647, 16829), (33627, 17597), (33649, 16828), (33649, 17060),
   (33643, 16896), (33649, 17453), (33653, 16830), (33653, 16842), (33655, 16833),
   (33655, 16837), (33657, 16832), (33651, 16872), (33659, 16845), (33651, 17013),
   (33661, 16834), (33661, 17002), (33663, 16837), (33663, 16847), (33665, 16836),
   (33653, 17026), (33667, 16896), (33667, 16857), (33669, 16838), (33237, 83058),
   (33671, 16841), (33671, 16853), (33673, 16840), (33663, 16922), (33675, 16857),
   (33676, 16851), (33677, 16842), (33621, 18195), (33679, 16845), (33679, 16892),
   (33681, 16844), (33671, 17397), (33679, 16979), (33679, 17063)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck6 : joinsOK 33622 joinRows6 = true := by
  decide +kernel

private def joinRows7 : List (Nat × Nat) :=
  [(33685, 16846), (33683, 16990), (33687, 16849), (33683, 16954), (33689, 16848),
   (33687, 16867), (33671, 17777), (33687, 16977), (33693, 16850), (33683, 17349),
   (33695, 16853), (33695, 16860), (33697, 16852), (33683, 16934), (33699, 16916),
   (33700, 16878), (33701, 16854), (33700, 16901), (33703, 16857), (33703, 16863),
   (33705, 16856), (33695, 17247), (33703, 16867), (33707, 16882), (33709, 16858),
   (33695, 16943), (33711, 16861), (33707, 16992), (33713, 16860), (33671, 19492),
   (33711, 16889), (33715, 17117), (33717, 16862), (33717, 16894), (33719, 16865),
   (33719, 16869), (33721, 16864), (33671, 20190), (33715, 17043), (33723, 16876),
   (33725, 16866), (33723, 16924), (33727, 16869), (33724, 16960), (33729, 16868),
   (33727, 16903), (33729, 16878), (33671, 17612), (33733, 16870), (33733, 16917),
   (33735, 16873), (33733, 16892), (33737, 16872), (33671, 18686), (33735, 16890),
   (33735, 16897), (33741, 16874), (33739, 16900), (33743, 16877), (33739, 18083),
   (33745, 16876), (33723, 17255), (33745, 16883), (33739, 17142)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck7 : joinsOK 33686 joinRows7 = true := by
  decide +kernel

private def joinRows8 : List (Nat × Nat) :=
  [(33749, 16878), (33749, 16904), (33751, 16881), (33747, 16899), (33753, 16880),
   (33749, 17003), (33747, 17209), (33749, 16920), (33757, 16882), (33756, 16960),
   (33759, 16885), (33759, 16894), (33761, 16884), (33755, 16939), (33756, 17135),
   (33764, 16907), (33765, 16886), (33715, 17947), (33767, 16889), (33767, 16948),
   (33769, 16888), (33767, 17299), (33237, 83427), (33771, 16998), (33773, 16890),
   (33771, 16910), (33775, 16893), (33767, 16924), (33777, 16892), (33771, 17071),
   (33777, 16901), (33779, 16909), (33781, 16894), (33715, 18002), (33783, 16897),
   (33783, 16901), (33785, 16896), (33783, 17218), (33772, 18371), (33787, 17065),
   (33789, 16898), (33789, 16919), (33791, 16901), (33787, 16980), (33793, 16900),
   (33788, 17014), (33793, 16920), (33788, 17313), (33797, 16902), (33797, 17082),
   (33799, 16905), (33793, 16952), (33801, 16904), (33797, 17107), (33788, 17065),
   (33799, 16922), (33805, 16906), (33804, 16943), (33807, 16909), (33799, 17006),
   (33809, 16908), (33772, 20523), (33807, 16938), (33803, 17074)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck8 : joinsOK 33750 joinRows8 = true := by
  decide +kernel

private def joinRows9 : List (Nat × Nat) :=
  [(33813, 16910), (33811, 17121), (33815, 16913), (33815, 17022), (33817, 16912),
   (33811, 17055), (33819, 16956), (33772, 20766), (33821, 16914), (33821, 16944),
   (33823, 16917), (33820, 16936), (33825, 16916), (33811, 18139), (33827, 16931),
   (33819, 16987), (33829, 16918), (33829, 16972), (33831, 16921), (33831, 16927),
   (33833, 16920), (33821, 17342), (33827, 17138), (33715, 19483), (33837, 16922),
   (33821, 17019), (33839, 16925), (33837, 17353), (33841, 16924), (33835, 17090),
   (33841, 16978), (33841, 16985), (33845, 16926), (33843, 17006), (33847, 16929),
   (33847, 16933), (33849, 16928), (33847, 16993), (33845, 16957), (33851, 16944),
   (33853, 16930), (33843, 16984), (33855, 16933), (33821, 17661), (33857, 16932),
   (33843, 17022), (33857, 16950), (33859, 16960), (33861, 16934), (33857, 17077),
   (33863, 16937), (33863, 16945), (33865, 16936), (33821, 19363), (33863, 16956),
   (33867, 17191), (33869, 16938), (33869, 16961), (33871, 16941), (33867, 16976),
   (33873, 16940), (33873, 16971), (33873, 16947), (33857, 17110)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck9 : joinsOK 33814 joinRows9 = true := by
  decide +kernel

private def joinRows10 : List (Nat × Nat) :=
  [(33877, 16942), (33867, 17113), (33879, 16945), (33879, 16994), (33881, 16944),
   (33867, 18002), (33772, 42238), (33883, 16961), (33885, 16946), (33877, 17007),
   (33887, 16949), (33887, 16962), (33889, 16948), (33883, 17010), (33891, 16970),
   (33891, 16978), (33893, 16950), (33883, 17325), (33895, 16953), (33883, 17013),
   (33897, 16952), (33884, 17112), (33884, 17491), (33900, 16977), (33901, 16954),
   (33895, 16980), (33903, 16957), (33900, 17008), (33905, 16956), (33884, 18747),
   (33884, 17151), (33907, 17169), (33909, 16958), (33909, 16972), (33911, 16961),
   (33911, 16965), (33913, 16960), (33900, 17456), (33915, 16979), (33915, 17031),
   (33917, 16962), (33915, 17045), (33919, 16965), (33919, 16979), (33921, 16964),
   (33919, 17034), (33919, 17008), (33923, 17003), (33925, 16966), (33907, 17550),
   (33927, 16969), (33927, 16989), (33929, 16968), (33927, 17422), (33927, 17028),
   (33884, 29065), (33933, 16970), (33931, 17007), (33935, 16973), (33932, 17004),
   (33937, 16972), (33884, 18212), (33935, 16985), (33939, 17160)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck10 : joinsOK 33878 joinRows10 = true := by
  decide +kernel

private def joinRows11 : List (Nat × Nat) :=
  [(33941, 16974), (33939, 17014), (33943, 16977), (33931, 17013), (33945, 16976),
   (33933, 17839), (33939, 17002), (33947, 17029), (33949, 16978), (33949, 17010),
   (33951, 16981), (33951, 16988), (33953, 16980), (33947, 17095), (33955, 16991),
   (33933, 17264), (33957, 16982), (33907, 18628), (33959, 16985), (33959, 16991),
   (33961, 16984), (33933, 18344), (33957, 17206), (33959, 17435), (33965, 16986),
   (33957, 17240), (33967, 16989), (33933, 17422), (33969, 16988), (33963, 17309),
   (33969, 16999), (33965, 17062), (33973, 16990), (33933, 18741), (33975, 16993),
   (33975, 16997), (33977, 16992), (33975, 17089), (33979, 17018), (33975, 17010),
   (33981, 16994), (33969, 17206), (33983, 16997), (33971, 17223), (33985, 16996),
   (33959, 17397), (33985, 17021), (33979, 17075), (33989, 16998), (33987, 17290),
   (33991, 17001), (33989, 17025), (33993, 17000), (33985, 17174), (33993, 17016),
   (33975, 18204), (33997, 17002), (33995, 17026), (33999, 17005), (33999, 17016),
   (34001, 17004), (33997, 17234), (34001, 17011), (33995, 17137)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck11 : joinsOK 33942 joinRows11 = true := by
  decide +kernel

private def joinRows12 : List (Nat × Nat) :=
  [(34005, 17006), (33884, 24235), (34007, 17009), (33997, 17103), (34009, 17008),
   (34003, 17177), (34011, 17139), (33997, 18115), (34013, 17010), (33997, 17995),
   (34015, 17013), (34015, 17034), (34017, 17012), (34011, 17153), (33933, 28086),
   (34020, 17027), (34021, 17014), (34020, 17664), (34023, 17017), (34015, 17132),
   (34025, 17016), (34025, 17123), (34007, 17109), (34028, 17031), (34029, 17018),
   (34020, 17239), (34031, 17021), (34031, 17117), (34033, 17020), (34023, 17069),
   (34033, 17029), (34035, 17043), (34037, 17022), (34023, 17482), (34039, 17025),
   (34039, 17029), (34041, 17024), (34007, 17386), (34043, 17054), (34043, 17039),
   (34045, 17026), (34043, 17131), (34047, 17029), (34039, 17333), (34049, 17028),
   (34007, 17308), (34049, 17041), (34020, 21430), (34053, 17030), (34039, 17187),
   (34055, 17033), (34055, 17043), (34057, 17032), (34049, 17116), (34049, 17146),
   (34059, 17072), (34061, 17034), (34059, 17050), (34063, 17037), (34020, 18206),
   (34065, 17036), (34020, 19039), (34063, 17045), (34065, 17113)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck12 : joinsOK 34006 joinRows12 = true := by
  decide +kernel

private def joinRows13 : List (Nat × Nat) :=
  [(34069, 17038), (34067, 17063), (34071, 17041), (34065, 17822), (34073, 17040),
   (34073, 17078), (34053, 17459), (34065, 17414), (34077, 17042), (34076, 17235),
   (34079, 17045), (34075, 17058), (34081, 17044), (34067, 17191), (34083, 17057),
   (34083, 17061), (34085, 17046), (34067, 17671), (34087, 17049), (34087, 17055),
   (34089, 17048), (34073, 17248), (34073, 17184), (34092, 17105), (34093, 17050),
   (34093, 17060), (34095, 17053), (34067, 17661), (34097, 17052), (34097, 17262),
   (34099, 17116), (34097, 17184), (34101, 17054), (34099, 17082), (34103, 17057),
   (34103, 17061), (34105, 17056), (34067, 18137), (34103, 17079), (34107, 17080),
   (34109, 17058), (34053, 21105), (34111, 17061), (34111, 17092), (34113, 17060),
   (34107, 17140), (34113, 17072), (34111, 18750), (34117, 17062), (34117, 17111),
   (34119, 17065), (34119, 17073), (34121, 17064), (34107, 17916), (34123, 17127),
   (34117, 17101), (34125, 17066), (34124, 17121), (34127, 17069), (34127, 17086),
   (34129, 17068), (34087, 17641), (34129, 17075), (34111, 17590)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck13 : joinsOK 34070 joinRows13 = true := by
  decide +kernel

private def joinRows14 : List (Nat × Nat) :=
  [(34133, 17070), (34131, 17119), (34135, 17073), (34127, 17098), (34137, 17072),
   (34117, 17357), (34133, 17155), (34140, 17095), (34141, 17074), (34139, 17119),
   (34143, 17077), (34139, 17111), (34145, 17076), (33237, 114469), (34145, 17097),
   (34147, 17092), (34149, 17078), (34133, 17171), (34151, 17081), (34151, 17095),
   (34153, 17080), (34111, 18736), (34139, 17238), (34156, 17098), (34157, 17082),
   (34155, 17120), (34159, 17085), (34111, 17733), (34161, 17084), (34155, 17394),
   (34155, 17481), (34107, 17841), (34165, 17086), (34165, 17137), (34167, 17089),
   (34167, 17093), (34169, 17088), (34167, 17131), (34165, 17232), (34147, 18052),
   (34173, 17090), (34155, 17692), (34175, 17093), (34172, 17118), (34177, 17092),
   (34172, 17134), (34173, 17169), (34147, 17513), (34181, 17094), (34161, 17456),
   (34183, 17097), (34155, 18321), (34185, 17096), (34183, 17418), (34185, 17112),
   (34188, 17107), (34189, 17098), (34183, 17167), (34191, 17101), (34185, 17159),
   (34193, 17100), (34147, 22725), (34191, 17111), (34191, 17162)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck14 : joinsOK 34134 joinRows14 = true := by
  decide +kernel

private def joinRows15 : List (Nat × Nat) :=
  [(34197, 17102), (34147, 17927), (34199, 17105), (34185, 17944), (34201, 17104),
   (34201, 17185), (34195, 17154), (34203, 17126), (34205, 17106), (34203, 17134),
   (34207, 17109), (34207, 17116), (34209, 17108), (34204, 17138), (34201, 17195),
   (34195, 18154), (34213, 17110), (34195, 17447), (34215, 17113), (34215, 17119),
   (34217, 17112), (34215, 17253), (34219, 17232), (34213, 17647), (34221, 17114),
   (34213, 17204), (34223, 17117), (34221, 17148), (34225, 17116), (34195, 17747),
   (34219, 17178), (34219, 17173), (34229, 17118), (34213, 17444), (34231, 17121),
   (34231, 17125), (34233, 17120), (34229, 17158), (34235, 17137), (34235, 17132),
   (34237, 17122), (34195, 19100), (34239, 17125), (34231, 17276), (34241, 17124),
   (34241, 17251), (34241, 17134), (34241, 17265), (34245, 17126), (34245, 17168),
   (34247, 17129), (34221, 17281), (34249, 17128), (34239, 17608), (34243, 17184),
   (34252, 17156), (34253, 17130), (34213, 17828), (34255, 17133), (34251, 17153),
   (34257, 17132), (34251, 17243), (34257, 17139), (34255, 17334)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck15 : joinsOK 34198 joinRows15 = true := by
  decide +kernel

private def joinRows16 : List (Nat × Nat) :=
  [(34261, 17134), (34255, 17661), (34263, 17137), (34259, 17150), (34265, 17136)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem joinCheck16 : joinsOK 34262 joinRows16 = true := by
  decide +kernel

private theorem runHeights (n : Nat) (hlo : 33237 ≤ n) (hhi : n < 34267) :
    hasHeight n (n + 211631) := by
  have h0 := joins_sound joinCheck0 beforeJoins
  have h1 := joins_sound joinCheck1 h0
  have h2 := joins_sound joinCheck2 h1
  have h3 := joins_sound joinCheck3 h2
  have h4 := joins_sound joinCheck4 h3
  have h5 := joins_sound joinCheck5 h4
  have h6 := joins_sound joinCheck6 h5
  have h7 := joins_sound joinCheck7 h6
  have h8 := joins_sound joinCheck8 h7
  have h9 := joins_sound joinCheck9 h8
  have h10 := joins_sound joinCheck10 h9
  have h11 := joins_sound joinCheck11 h10
  have h12 := joins_sound joinCheck12 h11
  have h13 := joins_sound joinCheck13 h12
  have h14 := joins_sound joinCheck14 h13
  have h15 := joins_sound joinCheck15 h14
  have h16 := joins_sound joinCheck16 h15
  exact h16 n hlo hhi

private theorem break_check (b h k : Nat) (hx : heightOK b h = true)
    (hy : heightOK (b + 1) k = true) (hne : h + 1 ≠ k) : breakOK (b, h, k) = true := by
  simp only [breakOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hx, hy⟩, hne⟩

private theorem break_cons (row : Nat × Nat × Nat) (more : List (Nat × Nat × Nat))
    (hrow : breakOK row = true) (hmore : more.all breakOK = true) :
    (row :: more).all breakOK = true := by
  rw [List.all_cons, hrow, hmore]
  rfl

/- Each row gives the index of a break and the first hitting times on its two sides. -/
private def breakRows0 : List (Nat × Nat × Nat) :=
  [(1022, 7270, 7452), (2012, 14738, 15256)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck0 : breakRows0.all breakOK = true := by
  have h0a : heightOK 1022 7270 = true := by decide +kernel
  have h0b : heightOK 1023 7452 = true := by decide +kernel
  have h0 := break_check 1022 7270 7452 h0a h0b (by decide)
  have h1a : heightOK 2012 14738 = true := by decide +kernel
  have h1b : heightOK 2013 15256 = true := by decide +kernel
  have h1 := break_check 2012 14738 15256 h1a h1b (by decide)
  exact break_cons (1022, 7270, 7452) [(2012, 14738, 15256)] h0 (
    break_cons (2012, 14738, 15256) [] h1 rfl)

private def breakRows1 : List (Nat × Nat × Nat) :=
  [(3042, 22034, 21138), (3904, 28769, 29305)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck1 : breakRows1.all breakOK = true := by
  have h0a : heightOK 3042 22034 = true := by decide +kernel
  have h0b : heightOK 3043 21138 = true := by decide +kernel
  have h0 := break_check 3042 22034 21138 h0a h0b (by decide)
  have h1a : heightOK 3904 28769 = true := by decide +kernel
  have h1b : heightOK 3905 29305 = true := by decide +kernel
  have h1 := break_check 3904 28769 29305 h1a h1b (by decide)
  exact break_cons (3042, 22034, 21138) [(3904, 28769, 29305)] h0 (
    break_cons (3904, 28769, 29305) [] h1 rfl)

private def breakRows2 : List (Nat × Nat × Nat) :=
  [(4934, 33387, 35854), (5956, 42412, 46187)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck2 : breakRows2.all breakOK = true := by
  have h0a : heightOK 4934 33387 = true := by decide +kernel
  have h0b : heightOK 4935 35854 = true := by decide +kernel
  have h0 := break_check 4934 33387 35854 h0a h0b (by decide)
  have h1a : heightOK 5956 42412 = true := by decide +kernel
  have h1b : heightOK 5957 46187 = true := by decide +kernel
  have h1 := break_check 5956 42412 46187 h1a h1b (by decide)
  exact break_cons (4934, 33387, 35854) [(5956, 42412, 46187)] h0 (
    break_cons (5956, 42412, 46187) [] h1 rfl)

private def breakRows3 : List (Nat × Nat × Nat) :=
  [(6494, 46755, 48475), (7386, 51721, 54431)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck3 : breakRows3.all breakOK = true := by
  have h0a : heightOK 6494 46755 = true := by decide +kernel
  have h0b : heightOK 6495 48475 = true := by decide +kernel
  have h0 := break_check 6494 46755 48475 h0a h0b (by decide)
  have h1a : heightOK 7386 51721 = true := by decide +kernel
  have h1b : heightOK 7387 54431 = true := by decide +kernel
  have h1 := break_check 7386 51721 54431 h1a h1b (by decide)
  exact break_cons (6494, 46755, 48475) [(7386, 51721, 54431)] h0 (
    break_cons (7386, 51721, 54431) [] h1 rfl)

private def breakRows4 : List (Nat × Nat × Nat) :=
  [(8226, 59393, 59880), (9238, 64877, 69045)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck4 : breakRows4.all breakOK = true := by
  have h0a : heightOK 8226 59393 = true := by decide +kernel
  have h0b : heightOK 8227 59880 = true := by decide +kernel
  have h0 := break_check 8226 59393 59880 h0a h0b (by decide)
  have h1a : heightOK 9238 64877 = true := by decide +kernel
  have h1b : heightOK 9239 69045 = true := by decide +kernel
  have h1 := break_check 9238 64877 69045 h1a h1b (by decide)
  exact break_cons (8226, 59393, 59880) [(9238, 64877, 69045)] h0 (
    break_cons (9238, 64877, 69045) [] h1 rfl)

private def breakRows5 : List (Nat × Nat × Nat) :=
  [(10148, 72526, 76120), (11178, 79279, 82038)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck5 : breakRows5.all breakOK = true := by
  have h0a : heightOK 10148 72526 = true := by decide +kernel
  have h0b : heightOK 10149 76120 = true := by decide +kernel
  have h0 := break_check 10148 72526 76120 h0a h0b (by decide)
  have h1a : heightOK 11178 79279 = true := by decide +kernel
  have h1b : heightOK 11179 82038 = true := by decide +kernel
  have h1 := break_check 11178 79279 82038 h1a h1b (by decide)
  exact break_cons (10148, 72526, 76120) [(11178, 79279, 82038)] h0 (
    break_cons (11178, 79279, 82038) [] h1 rfl)

private def breakRows6 : List (Nat × Nat × Nat) :=
  [(11998, 83674, 86348), (13024, 94709, 93839)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck6 : breakRows6.all breakOK = true := by
  have h0a : heightOK 11998 83674 = true := by decide +kernel
  have h0b : heightOK 11999 86348 = true := by decide +kernel
  have h0 := break_check 11998 83674 86348 h0a h0b (by decide)
  have h1a : heightOK 13024 94709 = true := by decide +kernel
  have h1b : heightOK 13025 93839 = true := by decide +kernel
  have h1 := break_check 13024 94709 93839 h1a h1b (by decide)
  exact break_cons (11998, 83674, 86348) [(13024, 94709, 93839)] h0 (
    break_cons (13024, 94709, 93839) [] h1 rfl)

private def breakRows7 : List (Nat × Nat × Nat) :=
  [(13988, 101763, 104450), (14714, 105410, 107673)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck7 : breakRows7.all breakOK = true := by
  have h0a : heightOK 13988 101763 = true := by decide +kernel
  have h0b : heightOK 13989 104450 = true := by decide +kernel
  have h0 := break_check 13988 101763 104450 h0a h0b (by decide)
  have h1a : heightOK 14714 105410 = true := by decide +kernel
  have h1b : heightOK 14715 107673 = true := by decide +kernel
  have h1 := break_check 14714 105410 107673 h1a h1b (by decide)
  exact break_cons (13988, 101763, 104450) [(14714, 105410, 107673)] h0 (
    break_cons (14714, 105410, 107673) [] h1 rfl)

private def breakRows8 : List (Nat × Nat × Nat) :=
  [(15558, 111574, 114713), (16587, 121971, 115742)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck8 : breakRows8.all breakOK = true := by
  have h0a : heightOK 15558 111574 = true := by decide +kernel
  have h0b : heightOK 15559 114713 = true := by decide +kernel
  have h0 := break_check 15558 111574 114713 h0a h0b (by decide)
  have h1a : heightOK 16587 121971 = true := by decide +kernel
  have h1b : heightOK 16588 115742 = true := by decide +kernel
  have h1 := break_check 16587 121971 115742 h1a h1b (by decide)
  exact break_cons (15558, 111574, 114713) [(16587, 121971, 115742)] h0 (
    break_cons (16587, 121971, 115742) [] h1 rfl)

private def breakRows9 : List (Nat × Nat × Nat) :=
  [(17220, 122604, 124947), (17866, 125592, 129628)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck9 : breakRows9.all breakOK = true := by
  have h0a : heightOK 17220 122604 = true := by decide +kernel
  have h0b : heightOK 17221 124947 = true := by decide +kernel
  have h0 := break_check 17220 122604 124947 h0a h0b (by decide)
  have h1a : heightOK 17866 125592 = true := by decide +kernel
  have h1b : heightOK 17867 129628 = true := by decide +kernel
  have h1 := break_check 17866 125592 129628 h1a h1b (by decide)
  exact break_cons (17220, 122604, 124947) [(17866, 125592, 129628)] h0 (
    break_cons (17866, 125592, 129628) [] h1 rfl)

private def breakRows10 : List (Nat × Nat × Nat) :=
  [(18870, 133229, 138790), (19760, 141680, 144165)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck10 : breakRows10.all breakOK = true := by
  have h0a : heightOK 18870 133229 = true := by decide +kernel
  have h0b : heightOK 18871 138790 = true := by decide +kernel
  have h0 := break_check 18870 133229 138790 h0a h0b (by decide)
  have h1a : heightOK 19760 141680 = true := by decide +kernel
  have h1b : heightOK 19761 144165 = true := by decide +kernel
  have h1 := break_check 19760 141680 144165 h1a h1b (by decide)
  exact break_cons (18870, 133229, 138790) [(19760, 141680, 144165)] h0 (
    break_cons (19760, 141680, 144165) [] h1 rfl)

private def breakRows11 : List (Nat × Nat × Nat) :=
  [(20786, 154739, 148213), (21352, 152004, 155306)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck11 : breakRows11.all breakOK = true := by
  have h0a : heightOK 20786 154739 = true := by decide +kernel
  have h0b : heightOK 20787 148213 = true := by decide +kernel
  have h0 := break_check 20786 154739 148213 h0a h0b (by decide)
  have h1a : heightOK 21352 152004 = true := by decide +kernel
  have h1b : heightOK 21353 155306 = true := by decide +kernel
  have h1 := break_check 21352 152004 155306 h1a h1b (by decide)
  exact break_cons (20786, 154739, 148213) [(21352, 152004, 155306)] h0 (
    break_cons (21352, 152004, 155306) [] h1 rfl)

private def breakRows12 : List (Nat × Nat × Nat) :=
  [(22292, 159484, 164585), (23315, 170353, 169090)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck12 : breakRows12.all breakOK = true := by
  have h0a : heightOK 22292 159484 = true := by decide +kernel
  have h0b : heightOK 22293 164585 = true := by decide +kernel
  have h0 := break_check 22292 159484 164585 h0a h0b (by decide)
  have h1a : heightOK 23315 170353 = true := by decide +kernel
  have h1b : heightOK 23316 169090 = true := by decide +kernel
  have h1 := break_check 23315 170353 169090 h1a h1b (by decide)
  exact break_cons (22292, 159484, 164585) [(23315, 170353, 169090)] h0 (
    break_cons (23315, 170353, 169090) [] h1 rfl)

private def breakRows13 : List (Nat × Nat × Nat) :=
  [(24078, 172132, 174555), (24970, 178535, 182760)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck13 : breakRows13.all breakOK = true := by
  have h0a : heightOK 24078 172132 = true := by decide +kernel
  have h0b : heightOK 24079 174555 = true := by decide +kernel
  have h0 := break_check 24078 172132 174555 h0a h0b (by decide)
  have h1a : heightOK 24970 178535 = true := by decide +kernel
  have h1b : heightOK 24971 182760 = true := by decide +kernel
  have h1 := break_check 24970 178535 182760 h1a h1b (by decide)
  exact break_cons (24078, 172132, 174555) [(24970, 178535, 182760)] h0 (
    break_cons (24970, 178535, 182760) [] h1 rfl)

private def breakRows14 : List (Nat × Nat × Nat) :=
  [(25971, 187322, 185772), (26266, 188863, 192894)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck14 : breakRows14.all breakOK = true := by
  have h0a : heightOK 25971 187322 = true := by decide +kernel
  have h0b : heightOK 25972 185772 = true := by decide +kernel
  have h0 := break_check 25971 187322 185772 h0a h0b (by decide)
  have h1a : heightOK 26266 188863 = true := by decide +kernel
  have h1b : heightOK 26267 192894 = true := by decide +kernel
  have h1 := break_check 26266 188863 192894 h1a h1b (by decide)
  exact break_cons (25971, 187322, 185772) [(26266, 188863, 192894)] h0 (
    break_cons (26266, 188863, 192894) [] h1 rfl)

private def breakRows15 : List (Nat × Nat × Nat) :=
  [(27290, 198911, 196707), (28212, 199833, 201447)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck15 : breakRows15.all breakOK = true := by
  have h0a : heightOK 27290 198911 = true := by decide +kernel
  have h0b : heightOK 27291 196707 = true := by decide +kernel
  have h0 := break_check 27290 198911 196707 h0a h0b (by decide)
  have h1a : heightOK 28212 199833 = true := by decide +kernel
  have h1b : heightOK 28213 201447 = true := by decide +kernel
  have h1 := break_check 28212 199833 201447 h1a h1b (by decide)
  exact break_cons (27290, 198911, 196707) [(28212, 199833, 201447)] h0 (
    break_cons (28212, 199833, 201447) [] h1 rfl)

private def breakRows16 : List (Nat × Nat × Nat) :=
  [(29142, 208929, 212735), (30004, 215951, 216063)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck16 : breakRows16.all breakOK = true := by
  have h0a : heightOK 29142 208929 = true := by decide +kernel
  have h0b : heightOK 29143 212735 = true := by decide +kernel
  have h0 := break_check 29142 208929 212735 h0a h0b (by decide)
  have h1a : heightOK 30004 215951 = true := by decide +kernel
  have h1b : heightOK 30005 216063 = true := by decide +kernel
  have h1 := break_check 30004 215951 216063 h1a h1b (by decide)
  exact break_cons (29142, 208929, 212735) [(30004, 215951, 216063)] h0 (
    break_cons (30004, 215951, 216063) [] h1 rfl)

private def breakRows17 : List (Nat × Nat × Nat) :=
  [(30772, 216830, 222960), (31802, 223989, 231184)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck17 : breakRows17.all breakOK = true := by
  have h0a : heightOK 30772 216830 = true := by decide +kernel
  have h0b : heightOK 30773 222960 = true := by decide +kernel
  have h0 := break_check 30772 216830 222960 h0a h0b (by decide)
  have h1a : heightOK 31802 223989 = true := by decide +kernel
  have h1b : heightOK 31803 231184 = true := by decide +kernel
  have h1 := break_check 31802 223989 231184 h1a h1b (by decide)
  exact break_cons (30772, 216830, 222960) [(31802, 223989, 231184)] h0 (
    break_cons (31802, 223989, 231184) [] h1 rfl)

private def breakRows18 : List (Nat × Nat × Nat) :=
  [(32478, 235054, 237123), (33236, 237880, 244868)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck18 : breakRows18.all breakOK = true := by
  have h0a : heightOK 32478 235054 = true := by decide +kernel
  have h0b : heightOK 32479 237123 = true := by decide +kernel
  have h0 := break_check 32478 235054 237123 h0a h0b (by decide)
  have h1a : heightOK 33236 237880 = true := by decide +kernel
  have h1b : heightOK 33237 244868 = true := by decide +kernel
  have h1 := break_check 33236 237880 244868 h1a h1b (by decide)
  exact break_cons (32478, 235054, 237123) [(33236, 237880, 244868)] h0 (
    break_cons (33236, 237880, 244868) [] h1 rfl)

private def breakRows19 : List (Nat × Nat × Nat) :=
  [(34266, 245897, 250365), (35252, 251885, 255859)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck19 : breakRows19.all breakOK = true := by
  have h0a : heightOK 34266 245897 = true := by decide +kernel
  have h0b : heightOK 34267 250365 = true := by decide +kernel
  have h0 := break_check 34266 245897 250365 h0a h0b (by decide)
  have h1a : heightOK 35252 251885 = true := by decide +kernel
  have h1b : heightOK 35253 255859 = true := by decide +kernel
  have h1 := break_check 35252 251885 255859 h1a h1b (by decide)
  exact break_cons (34266, 245897, 250365) [(35252, 251885, 255859)] h0 (
    break_cons (35252, 251885, 255859) [] h1 rfl)

private def breakRows20 : List (Nat × Nat × Nat) :=
  [(35872, 258179, 261313), (36606, 262046, 269895)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck20 : breakRows20.all breakOK = true := by
  have h0a : heightOK 35872 258179 = true := by decide +kernel
  have h0b : heightOK 35873 261313 = true := by decide +kernel
  have h0 := break_check 35872 258179 261313 h0a h0b (by decide)
  have h1a : heightOK 36606 262046 = true := by decide +kernel
  have h1b : heightOK 36607 269895 = true := by decide +kernel
  have h1 := break_check 36606 262046 269895 h1a h1b (by decide)
  exact break_cons (35872, 258179, 261313) [(36606, 262046, 269895)] h0 (
    break_cons (36606, 262046, 269895) [] h1 rfl)

private def breakRows21 : List (Nat × Nat × Nat) :=
  [(37179, 270467, 271838), (38076, 274409, 278502)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem breakCheck21 : breakRows21.all breakOK = true := by
  have h0a : heightOK 37179 270467 = true := by decide +kernel
  have h0b : heightOK 37180 271838 = true := by decide +kernel
  have h0 := break_check 37179 270467 271838 h0a h0b (by decide)
  have h1a : heightOK 38076 274409 = true := by decide +kernel
  have h1b : heightOK 38077 278502 = true := by decide +kernel
  have h1 := break_check 38076 274409 278502 h1a h1b (by decide)
  exact break_cons (37179, 270467, 271838) [(38076, 274409, 278502)] h0 (
    break_cons (38076, 274409, 278502) [] h1 rfl)

/- The last two trajectories are split after 110000 steps from their respective seeds. -/
private def checkpoint0 : Nat := 0x77ee6f5eb93e080964b4bcf18e937c562acec2b162d78b953160bec9e826dfdb5f0c9bc6c5fb8341ed414bd197cd34998b03ffa58f422c8e0e6596e0f49d665f7f20fd02e8471a16b4424a8e91609f427f947e520de3cda66eca70ada59a9c0cfcd760fa621c375cf54d7425cee0d5f7a381321d46091f6f8ca1fa8a103b321f9c8845554e0d30f28d7af4395f093694853d50478d3115ab92e2e98af10bb9b8e064d3e219006fabf3cffdeecab0d2f0190f9d33421a311659398f5f1067915c160815965c71ec4dc47ef6734c1f052cd6e95dc9c48a2370ad4d0ed644d275b8ac4ca1572d89a3e6fa437c3ea8e1c3ca2f13e4c66c8a7611e203398609195643f479f7d39af8ae7b6eb971d22e8b3a28def7b0676b0fba9296197bcdd89ca1cc30688272744536df67a8ff1d03c923424c13def98d68c3ac76c23bdb2d0db0a48916edef74b9b585e0008644484dc19cda426962baa9f2c0f1c1cbe03f3f8ee6f8f39b785449c6c615122c9a9045d21fa06adc93fe7333832a0bbbc77f2f7a60f1f01350fb3bb904b1a3b864eaaeca70f7a8e0f0cacd35d92d99df3727d95363bf5115a68fb51fe849eac93a62f40ed7e68d53c66cc739212752e8fafdeb76af7490c149de909c9def7cd57799f6d9546e7a37ade1e11ead3a22a526daf7dd415685486e718f4f6ba7b64e6a1f7caafd36d19af61af5054188105214776593c3509fcfc8797b88e998b380ff279fd6d08613b2ac69024237334c444161d2c50776fdfeae80196310ca2d5ca24b811475deee76ffd4b26e34bae88d88dc2278aa93fccefff05ded7485a5f9ffd0f8895eb55f576e1d25652d23f5e5c168cac5f4cd0564df3dd6ba53a053f1d065f4d352da746b8a23c5b60b09f1b6f041cba2683774a0455e1f61daa7efebde1e1eb6c3178bd78d157e590c506f8eeb24778238bf9e3ea9f6551a9c9fdc324a03b61e0cc63d247d81cf7eb619a656cb9bf8da74be6d5b963d82861f4c106375ee090d71757a77bf1d4b8a4543060ecd77afe34b9a9e1675569677c401840e0e801c89bd69107054261307ca54940925632b43625fbba5c51bb121417d0bfc64e52e99810a85279e04fd11619e3ee2df2efd9f39a0c2127d8386489d6b48e6e36a38d3f22f91fb862e0f674344d6e7c431d62498e043d7108d5a5a5079f25a8b73d3f94c026fe2f4b1dcab1849d8785547b10662c86e316e079640b4b24dfd0665ad1b3c6294048ff2dce5babd32d65487a06f25c34f00630e5cfc02e780fe88b07dfb790ea6bdb8905270c8d9e2c47c2b375da2ae2271f0eadbb7b9d2250232d98c88a7b9868654b3fb202b92df1d0579be7585f1c24bd169b095b11f870747d70148e0ddaa0ee383d7ee30726c75c668050e8020a23c49aecca7ad3892eaa4334512d562e7e701a770b10315edba543c00503b22f440fc7b8e6be552b42d8420847ec680be4f12a8facd16cfbba5de5154d2f406514904e15c6abcd2c845f6e70c75b0d6dd411489ae2ae7ee351a7a5cc5bb7957b651838073db80ba0a2529b8c26ab7c57bd01b74d4532c3136e8e64e7250055beb9cfce85030ab2862e8cf31cf14433eb704a96c9d7684daf5aa50a97a623ae519a56976acda4128806cf24a22868deb8267362bd761cf84a69947a834762b31227c7f0a94fe4e5864a3133ad5cb1638e0f1c8c9aba54d94d694e94930e3dfb0fea61e95c23b7cbe18afe9a55f0976c2b057e8c15745fe73aeb36b2207624ab6145880cd60abd41927b97975104186a6800fe3729656432ead3d7418eb38cd1873377983b8fe91e31ecf5aebbd932f43cac8e5ae6743065258df9eba1dca7fb992db30d95fc83d1551baa0c3080ed5aed30e589c79a4c249eeaae1a39636a9e10a07b69b103b103e6030232d8d7069990af4533ead3c9daf6b5781123b26a11c51cee774e97dd6c54c73292922673ce0321fe11261bbd489c8b44966934c9b8be263e3be9d519cdd8521bb41d50cc89090ea9040139fc7574e4a53bdb6a8e7722e4bebf08e7cbd93bea80fe7159f9fede3eb9bebd8ca54dcd1094b8f0f31eb80600f22eba3fe3ac9e431dc880c246d7254f4919e57c73b9ac4e5556fefcfdd1c93003ab10835ecb9bb9b6aa98a7b3cb0bc8c25761a3f473ba22bd68d0225fa27180b8ea7cc9697a10248ad910fced09e38914e12904caa660debc2c30b865ab4dcf37383e2590219bb453d33c74314d5fecb949958ed9760a487f339c4cba09164274588723a9290565acaf2e38397da238090921d4026167a4ea52a558a892381690260894d3518a97f1b51e544402449eaa3fe3954a360db099f00283c6ab7d25d9069354129ad845b80944392b19c50e6338bab6b0c48a6b504703d03223cb555e10cbd2106145d738c7ad5e2bf2df002fffe55c104c2235bbc2498a360bb7488b3f198be59b5f3dedda4d2bc9900a9738051d9e28547475f6facb8d31caff8b7f9be29a67b869446630b667381c084ee14ffe92f993e87121fe33fb9a31053bef74e50c48d3e5a8fe618fd318cc618e0306c877052efda9ae06dd93e16de5a12cb3efc295c41b9467df3f1ba27adaff6dbc08b27c0611d2b3ba75da32a8d3508c2f55ffedec0428d3b2cb96cebe5efee67f81f1107301a534d9af079a9156b4fb8026e51f8d6e9abf15f24136bb14e5c10d6b28ec076f064cd78cbe4be64c96ff945f734aa0fdd1b0cc9856d7d501f33ebc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lastHeight0 : heightOK 39018 280826 = true := by
  have ha : iterate 110000 (seed 39018) = checkpoint0 := by decide +kernel
  have hb : iterate 112296 checkpoint0 = 8 := by decide +kernel
  simp only [heightOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨by decide, ?_⟩
  change iterate (110000 + 112296) (seed 39018) = 8
  rw [iterate_correct, repeat_add, ← iterate_correct 110000, ha]
  exact (iterate_correct _ _).symm.trans hb

private def checkpoint1 : Nat := 0x92f6b205b726774142a63f1aa8833fe7babd6111811c668e1c82160e05da877155dd928e819e21ebdc58117511e7a57765469e11288d57e11253b4fb80762e10542ff49b0442a916627a196b658ea6e15daf57a3a599b968c7bc44f3572aa15ab795f4070cb7e0f5a44b58121b06fe9c326049919fe11800742dc3f6aa55e22798395543a03f25f549d471464c23a5c3b3c8c33a56683c15dd4770bb5231ea9ae0b0e574706895bf5f7674516efa9ed5fd9067541ef4593e0dec74a40695e6350253c091d81f81c15851a0dc463b44ce23a0e4bc558a4020ddc41c067dbefdfe1ad333ec50b7e214aa5c14254a47f72e63695a269ec770e9485be77e07e6f0bb314bbb9ed76dfaa4cc3287ffa7695bb00d15114d96209dbd7536acf3165bf46bfba25977453f0ffdb0e3c16c1f33a754419ee5811dbb8e24273b47349e51f8b016ff4d67747ae0f78ae1acb6627a685ba86cffa7d89d9f07e9781ab49b4d07161297b4d2094ebe23ce780281abf98944e2f560c29576264935772c6543c5a38d83b20f57bcf7430d8ba957c843c998b13c8b9aefc4dbf42fcb05a8a5857ab9d6821868bf3e75a84b2b319dda9fb764a530acd86ad4eaf312fe938ac58c2e90204121d01027ffc5ec0cf5b00a4f01b29bb73bf2d2906df0719f73ba89380eab1fe5735661abffcb801db34c9a7a9002c4f8e936c70f6c27028126ffe9dcfe7d9b4013353720de7bb0296460ef742b414efed153f9e8aa454bdea506bc22548d20d22b136e01d4cf89b261c3d0865e5919c4eeb05f5ac9f91ca4d1929553afb5d567c245ee5299ef3ad2fb4a33432914216a7ac5b607d4dfbb93ec9818e522b87d3d92f3d2b4596fb471a3fe7dbb701d114c84cd5badfc5f634589d82f3229e9f565727774303710d5c1772d7376fd25948e0f874990a16dd8f6af821555b143d8da5577d627a6da02152b4d7f269ef07de56b1ecc8679894e2e477a5083913ae3bc1b5584d9f6a24eb7a7cd37f240018195e4303b9be246b0bb81abb2deb147607ae3010aa93bf4054007131970f0d78f6ce4ae05108aee50d0f2a43f4ce2e87523ef0e3b7ff61c154980860e8fbaee7d2115ea14da10cc3fabf141e21d5ffd357656604ab0b8ff9ccd25e41f781798a5c74f7b1d3c16af9ae35a846417cd169bcdcc0be031cdaf7c11fea46d5be3ae00c107f1adf2fdf569d1f1119d74ad363c910954693407367c8cdaf88ef79b5ca0c22ad109fbbe04ded7c6e78d4b7a098e81ba49e8f020793f3a0dcb6507f6df00ffdbb1db61cad5a7202b760349a32e30b78a660288fe56d96f895be12c47bb94768797a0e12f1a9efe970b5ac8dcbfb1b0286d6c64bb6ac87e7110a38e23888d4292e24b145a9dbd021c01bf27e38005801bd3ed929dd2db645cd1353fc51c56896ec017331a893408980fbf63d7a0c70ced244500079d3cb9edf5b2c853ad0194a361681ce342d0ff50bd3de5f0b4f4eb1dca2d527d2802b3891540c31849194903696c307380aeb436f1e867a9606778a4d36aac2b16d6df6b71f7940502ebcc799cb5d654acb6712ab410c00b45fb372964137df17e9c8844d9a3cb2994f99993bcd9d39967a8f0f6fab870e22ee7ee255e300bb30052612e3332c29da880755ad02338011a307e1a1081d39026eff5e405bf3c4e66f92828c3b0c41456137e8f3c690c5389d22a320977d32febb3ad9b9c3c2ac575ccd6c7cd64464b1041ae0f21dbbf9be2ee37b2eb4d768adeb284915dfb5e8d380238161edd270c5a03c484d7d0f5210e13d0b25ef92ab3286dcf9ec1f83f56abbb45d15cc17ce2d19a64514b0b6ba6806997e5dd8c41daa42c130ad32b57fa7fc3b98848e3cf7b6ef874b559916d6d897506b2f56c3fddc90c28af915937c4c4e6817b47e2f6deeef3ab46aca6be2f3183f41a1fd7626b79eac727bfa7ef329e36a2c740c91bc99c386259510fd9030f03fbd87a8e50b61b8b8337a25c594eaf2107a20e40a5c276dc7eab28d8efe762e95051690ed67529cbf150061a77edfc578a7fae9b28bd1f33438f9432b637e05a0f82a8e28fc0ca95300cd915a2852a8ce0831535667c3f2c3897c4cefbbdc6ba0a32e9149c32ba177204f6467c75041678129be2385f090b3704fac76981f41dec47ebbdad85ee93a5899e72a147a80b5d6b2528ec16b1bfc338dae9c1c11cd9342611d0c72f9ec015d8c7e827567f03adfaaf5547e0d57fab27f05fd700f9c5e98bd8906927fdbd4f7440e3152f8536d5a02096e6edb87a4fd2a12c2303c7c03fa4314df4d5eb37f9e5ecb6983feb570e64c5127ad072e0cd75e314fa85255e797d29f4a54a8de7fc61bbf186dc6cf8035f3e95a814450bb9def6ec3f99c099e8bf86b7ef90d262df28f3dec4ffac36110aa2af802eb78358ce0e3ac691e9ba49b75444618fb2853eaedfff371e60e03e59be947d44ed8992ecc2eab4d54631ed4d6ef729668f15148329bd2264f37754abf7c40c7738d24fa18eed99d593d9199852925bfdddb3128dbf4c85f53ae2289e9df5857af68ab9a18b920e0db48c2f26b16835fdacc6e10b8bf060b8e55aaa0023c7659027bba64178dfdeaa019bd4c3ce49f760c96f92b56cdac374569adb0927e2b6866484ab26912bc608933bdeeb3480c55295cf2e281fa02e20458ea810c447fae3e90638e877d6c709b0e75e6966aa147cd9ee0975999758c369a083be3c04014ccf44a08edbe5a74cac8cb8d696a570c63041d5c1707f69da660bc36f1641732e56605ea9185271ae6cdfb163e3116e6c07606892b4936a770a344c2f38e52533c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lastHeight1 : heightOK 39019 284942 = true := by
  have ha : iterate 110000 (seed 39019) = checkpoint1 := by decide +kernel
  have hb : iterate 116410 checkpoint1 = 8 := by decide +kernel
  simp only [heightOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨by decide, ?_⟩
  change iterate (110000 + 116410) (seed 39019) = 8
  rw [iterate_correct, repeat_add, ← iterate_correct 110000, ha]
  exact (iterate_correct _ _).symm.trans hb

private def breakRows22 : List (Nat × Nat × Nat) :=
  [(39018, 280826, 284942)]

private theorem breakCheck22 : breakRows22.all breakOK = true :=
  break_cons (39018, 280826, 284942) []
    (break_check 39018 280826 284942 lastHeight0 lastHeight1 (by decide)) rfl

private def breakBatches : List (List (Nat × Nat × Nat)) :=
  [breakRows0, breakRows1, breakRows2, breakRows3, breakRows4,
   breakRows5, breakRows6, breakRows7, breakRows8, breakRows9,
   breakRows10, breakRows11, breakRows12, breakRows13, breakRows14,
   breakRows15, breakRows16, breakRows17, breakRows18, breakRows19,
   breakRows20, breakRows21, breakRows22]

private theorem breakChecks (rows : List (Nat × Nat × Nat)) (h : rows ∈ breakBatches) :
    rows.all breakOK = true := by
  simp only [breakBatches, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact breakCheck0
  · exact breakCheck1
  · exact breakCheck2
  · exact breakCheck3
  · exact breakCheck4
  · exact breakCheck5
  · exact breakCheck6
  · exact breakCheck7
  · exact breakCheck8
  · exact breakCheck9
  · exact breakCheck10
  · exact breakCheck11
  · exact breakCheck12
  · exact breakCheck13
  · exact breakCheck14
  · exact breakCheck15
  · exact breakCheck16
  · exact breakCheck17
  · exact breakCheck18
  · exact breakCheck19
  · exact breakCheck20
  · exact breakCheck21
  · exact breakCheck22

private theorem allFlatten {batches : List (List (Nat × Nat × Nat))}
    (h : ∀ rows ∈ batches, rows.all breakOK = true) : batches.flatten.all breakOK = true := by
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨rows, hrows, hmem⟩ := List.mem_flatten.mp hrow
  exact List.all_eq_true.mp (h rows hrows) row hmem

private theorem gapCheck : gapsOK 0 breakBatches.flatten = true := by decide +kernel

end OMA

open OMA.S_oeis_a179118

theorem OMA.solution : type_of% @OMA.S_oeis_a179118.main := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_, longest_of_breaks gapCheck (allFlatten breakChecks)⟩
  · intro offset hoff
    have h := runHeights (33237 + offset) (by omega) (by omega)
    rw [show 33237 + offset + 211631 = 244868 + offset by omega] at h
    exact h
  · exact runHeights 34266 (by decide) (by decide)
