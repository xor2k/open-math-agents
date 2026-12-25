import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1
import Mathlib

/-!
# Proof of Peczarski (2008) three-minima lemma for 6-thin posets (`H1`)

We prove that every finite poset `P` with at least 3 minimal elements, each incomparable to
at most 6 elements, has a pair `x, y : P` whose linear-extension probability `Pr(x < y)`
lies in `[1/3, 2/3]`.

## Outline
1. Assuming for contradiction that no pair lies in `[1/3, 2/3]`, the strict preference
   relation `x ≺ y :↔ Pr(x < y) > 2/3` is a strict linear order on `P`.
2. Let `M` be the minimal elements of `P`.
   - If `|M| ≥ 4`, take `m₀ ≺ m₁ ≺ m₂ ≺ m₃` in `M` and delete them to get `Q`.
     Each linear extension `g` of `Q` yields gap bounds `b₀, b₁, b₂, b₃ ≤ 3`.
     Every `(b₀, b₁, b₂, b₃) ∈ {0..3}⁴` satisfies `c₁₂ + c₂₃ + c₃₄ ≤ 2 * tot`,
     contradicting `Pr(mᵢ < mᵢ₊₁) > 2/3`.
   - If `|M| = 3`, write `M = {m₀, m₁, m₂}` with `m₀ ≺ m₁ ≺ m₂` and let `Q = P \ M`.
     Every `g ∈ LinExt Q` has gap bounds `a, b, c ∈ {0..4}` with `min(a, b, c) = 0`,
     forcing `Pr(u < m₂) ≤ 2/3` (hence `< 1/3`) for every `u ∈ U₃ := inc(m₂) \ M`.
     Split `U₃ = W ⊔ R₃` by comparability with `m₁` (`W = U₃ ∩ inc(m₁)`, `R₃ = {u ∈ U₃ | m₁ < u}`).
     The cases `|U₃| ≤ 3` and `|W| ∈ {0, 1, 3, 4}` close pointwise via Farkas weights.
     When `|U₃| = 4` and `|W| = 2`, the four subcases of relations between `W` and `R₃`
     close pointwise (Subcases 2A, 2B-i) or via exact self-inverse prefix-shuffle
     involutions on `LinExt Q` (Subcases 2B-ii, 2C).
-/

namespace OMA.Proof_Peczarski_H1

open Finset

/- ### Section 1: Computable insertion counters and finite certificates -/

private def natSum (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => natSum k f + f k

private lemma natSum_eq_sum_range (n : ℕ) (f : ℕ → ℕ) :
    natSum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natSum, ih, sum_range_succ]

private def sumIcc (a b : ℕ) (f : ℕ → ℕ) : ℕ :=
  if a ≤ b then natSum (b + 1 - a) (fun d => f (a + d)) else 0

private lemma sumIcc_eq_sum_Icc (a b : ℕ) (f : ℕ → ℕ) :
    sumIcc a b f = ∑ x ∈ Icc a b, f x := by
  unfold sumIcc
  split_ifs with h
  · rw [natSum_eq_sum_range]
    refine sum_bij (fun d _ => a + d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      rw [mem_range] at hd
      rw [mem_Icc]
      omega
    · intro d₁ _ d₂ _ he
      omega
    · intro x hx
      rw [mem_Icc] at hx
      exact ⟨x - a, mem_range.mpr (by omega), by omega⟩
  · rw [Icc_eq_empty h, sum_empty]

private def mono4 (u0 u1 u2 u3 : ℕ) : ℕ :=
  sumIcc 0 u0 fun x0 =>
    sumIcc x0 u1 fun x1 =>
      sumIcc x1 u2 fun x2 =>
        if x2 ≤ u3 then u3 + 1 - x2 else 0

private def mono3 (l0 u0 l1 u1 l2 u2 : ℕ) : ℕ :=
  sumIcc l0 u0 fun x0 =>
    sumIcc (max x0 l1) u1 fun x1 =>
      if max x1 l2 ≤ u2 then u2 + 1 - max x1 l2 else 0

private def perms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
   (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

private def perms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

private def get4 (u : Fin 4 → ℕ) (t : Fin 4) : ℕ := u t

private def pos4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (t : Fin 4) : ℕ :=
  if p.1 = t then 0
  else if p.2.1 = t then 1
  else if p.2.2.1 = t then 2
  else 3

private def pos3 (p : Fin 3 × Fin 3 × Fin 3) (t : Fin 3) : ℕ :=
  if p.1 = t then 0
  else if p.2.1 = t then 1
  else 2

private def eval4 (b : Fin 4 → ℕ) (w : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℕ) : ℕ :=
  perms4.foldl (fun acc p => acc + w p * mono4 (b p.1) (b p.2.1) (b p.2.2.1) (b p.2.2.2)) 0

private def tot4 (b : Fin 4 → ℕ) : ℕ := eval4 b (fun _ => 1)
private def c12_4 (b : Fin 4 → ℕ) : ℕ := eval4 b (fun p => if pos4 p 0 < pos4 p 1 then 1 else 0)
private def c23_4 (b : Fin 4 → ℕ) : ℕ := eval4 b (fun p => if pos4 p 1 < pos4 p 2 then 1 else 0)
private def c34_4 (b : Fin 4 → ℕ) : ℕ := eval4 b (fun p => if pos4 p 2 < pos4 p 3 then 1 else 0)

private def vec4 (a b c d : ℕ) : Fin 4 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private def vec3 (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

private def eval3 (b : Fin 3 → ℕ) (k : ℕ) (w : Fin 3 × Fin 3 × Fin 3 → ℕ) : ℕ :=
  perms3.foldl (fun acc p =>
    let l0 := if p.1 = 2 then k else 0
    let l1 := if p.2.1 = 2 then k else 0
    let l2 := if p.2.2 = 2 then k else 0
    acc + w p * mono3 l0 (b p.1) l1 (b p.2.1) l2 (b p.2.2)) 0

private def tot3 (a b c : ℕ) : ℕ := eval3 (vec3 a b c) 0 (fun _ => 1)
private def c12_3 (a b c : ℕ) : ℕ := eval3 (vec3 a b c) 0 (fun p => if pos3 p 0 < pos3 p 1 then 1 else 0)
private def c23_3 (a b c : ℕ) : ℕ := eval3 (vec3 a b c) 0 (fun p => if pos3 p 1 < pos3 p 2 then 1 else 0)
private def g3ge (k a b c : ℕ) : ℕ := eval3 (vec3 a b c) k (fun _ => 1)

private lemma cert_ge4 :
    ∀ a b c d : Fin 4,
      c12_4 (vec4 a b c d) + c23_4 (vec4 a b c d) + c34_4 (vec4 a b c d) ≤
        2 * tot4 (vec4 a b c d) := by
  decide

private lemma cert_g3_le_two_thirds :
    ∀ a b c : Fin 5, (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) →
      3 * g3ge 1 a b c ≤ 2 * tot3 a b c := by
  decide

private lemma cert_c_le3 :
    ∀ a b : Fin 5, ∀ c : Fin 4, (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) →
      3 * c12_3 a b c + 3 * c23_3 a b c ≤ 4 * tot3 a b c := by
  decide

private lemma cert_k0 :
    ∀ a b c : Fin 5, (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) → (b.val = 0 ∨ c.val = 0) →
      3 * c12_3 a b c + 3 * c23_3 a b c ≤ 4 * tot3 a b c := by
  decide

private lemma cert_k4 :
    ∀ a b c : Fin 5, (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) → c.val ≤ b.val →
      3 * c23_3 a b c ≤ 2 * tot3 a b c := by
  decide

private lemma cert_k1 :
    ∀ a b c : Fin 5, (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) → min b.val c.val ≤ 1 →
      let wh := if 1 ≤ b.val ∧ 1 ≤ c.val then g3ge 1 a b c
                else if c.val = 4 then g3ge 4 a b c else 0
      3 * c12_3 a b c + 2 * c23_3 a b c ≤ 3 * tot3 a b c + wh := by
  decide

private lemma cert_k3 :
    ∀ a b c : Fin 5, (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) → min b.val c.val ≤ 3 →
      let rh := if b.val < c.val then g3ge (b.val + 1) a b c else 0
      2 * c23_3 a b c ≤ tot3 a b c + rh := by
  decide

private def maskHas (mask r : ℕ) : Bool := (mask / 2 ^ r) % 2 = 1

private def maskWCount (c mask : ℕ) : ℕ :=
  natSum c fun r => if maskHas mask r then 1 else 0

private def maskRCount (c mask : ℕ) : ℕ := c - maskWCount c mask

private def maskMaxW (c mask : ℕ) : ℕ :=
  natSum c fun r => if maskHas mask r then r + 1 else 0

private def maskSW (a b c mask : ℕ) : ℕ :=
  natSum c fun r => if maskHas mask r then g3ge (r + 1) a b c else 0

private def maskFirstW (c mask : ℕ) : ℕ :=
  match c with
  | 0 => 0
  | 1 => if maskHas mask 0 then 1 else 0
  | 2 => if maskHas mask 0 then 1 else if maskHas mask 1 then 2 else 0
  | 3 => if maskHas mask 0 then 1 else if maskHas mask 1 then 2 else if maskHas mask 2 then 3 else 0
  | _ => if maskHas mask 0 then 1 else if maskHas mask 1 then 2
         else if maskHas mask 2 then 3 else if maskHas mask 3 then 4 else 0

private def maskLastW (c mask : ℕ) : ℕ :=
  match c with
  | 0 => 0
  | 1 => if maskHas mask 0 then 1 else 0
  | 2 => if maskHas mask 1 then 2 else if maskHas mask 0 then 1 else 0
  | 3 => if maskHas mask 2 then 3 else if maskHas mask 1 then 2 else if maskHas mask 0 then 1 else 0
  | _ => if maskHas mask 3 then 4 else if maskHas mask 2 then 3
         else if maskHas mask 1 then 2 else if maskHas mask 0 then 1 else 0

private def maskLastR (c mask : ℕ) : ℕ :=
  match c with
  | 0 => 0
  | 1 => if !maskHas mask 0 then 1 else 0
  | 2 => if !maskHas mask 1 then 2 else if !maskHas mask 0 then 1 else 0
  | 3 => if !maskHas mask 2 then 3 else if !maskHas mask 1 then 2 else if !maskHas mask 0 then 1 else 0
  | _ => if !maskHas mask 3 then 4 else if !maskHas mask 2 then 3
         else if !maskHas mask 1 then 2 else if !maskHas mask 0 then 1 else 0

private def validPrefixMask (b c mask : ℕ) : Bool :=
  decide (maskWCount c mask ≤ 2) &&
  decide (maskRCount c mask ≤ 2) &&
  (List.range (min b c)).all (fun r => maskHas mask r) &&
  (if b < c then !maskHas mask b else true)

private lemma cert_k2_2A :
    ∀ a b c : Fin 5, ∀ mask : Fin 16,
      (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) → min b.val c.val ≤ 2 →
      validPrefixMask b c mask = true →
      (maskRCount c mask = 2 → maskWCount c mask = 2 ∧ maskLastW c mask < maskLastR c mask) →
      4 * c12_3 a b c + 3 * c23_3 a b c ≤ 4 * tot3 a b c + maskSW a b c mask := by
  decide

private lemma cert_k2_2Bi :
    ∀ a b c : Fin 5, ∀ mask : Fin 16,
      (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) → min b.val c.val ≤ 2 →
      validPrefixMask b c mask = true →
      (maskRCount c mask = 2 → 0 < maskFirstW c mask ∧ maskFirstW c mask < maskLastR c mask) →
      let h1 := if maskFirstW c mask = 0 then 0 else g3ge (maskFirstW c mask) a b c
      6 * c12_3 a b c + 6 * c23_3 a b c ≤ 7 * tot3 a b c + 3 * h1 := by
  decide

private lemma cert_k2_2Bii_out :
    ∀ a b c : Fin 5, ∀ mask : Fin 16,
      (a.val = 0 ∨ b.val = 0 ∨ c.val = 0) → min b.val c.val ≤ 2 →
      validPrefixMask b c mask = true →
      maskWCount c mask ≤ 1 →
      (maskRCount c mask = 2 → 0 < maskFirstW c mask ∧ maskFirstW c mask < maskLastR c mask) →
      let h1 := if maskFirstW c mask = 0 then 0 else g3ge (maskFirstW c mask) a b c
      12 * c12_3 a b c + 9 * c23_3 a b c ≤ 13 * tot3 a b c + 3 * h1 := by
  decide

-- Subcase 2B-ii Part 2: w2 appears in prefix 0..c-1 (1 <= c <= 4).
-- Parameters: c (1..4), hasW1 (Bool), w1Idx (0..c-2 when hasW1), w2M1 (Bool),
-- restM1 (Fin 8 bitmask for the c-1 other elements), ta (c..4), tb (c..4 if q=0 else 0).
private def firstBit (c : ℕ) (f : ℕ → Bool) (fallback : ℕ) : ℕ :=
  match c with
  | 0 => fallback
  | 1 => if f 0 then 0 else fallback
  | 2 => if f 0 then 0 else if f 1 then 1 else fallback
  | 3 => if f 0 then 0 else if f 1 then 1 else if f 2 then 2 else fallback
  | _ => if f 0 then 0 else if f 1 then 1 else if f 2 then 2 else if f 3 then 3 else fallback

private def b2iiA (c : ℕ) (w2M1 : Bool) (restM1 : ℕ) (ta pos : ℕ) : ℕ :=
  firstBit c (fun i =>
    if i = pos then w2M1
    else if i < pos then maskHas restM1 i
    else maskHas restM1 (i - 1)) ta

private def b2iiB (c : ℕ) (hasW1 : Bool) (w1Idx tb pos : ℕ) : ℕ :=
  firstBit c (fun i =>
    if i = pos then false
    else
      let ri := if i < pos then i else i - 1
      !(hasW1 && decide (ri = w1Idx))) tb

private def b2iiW1Pos1 (hasW1 : Bool) (w1Idx pos : ℕ) : ℕ :=
  if !hasW1 then 0
  else if w1Idx < pos then w1Idx + 1
  else w1Idx + 2

private def check2BiiOrbit (c : ℕ) (hasW1 : Bool) (w1Idx : ℕ) (w2M1 : Bool)
    (restM1 ta tb : ℕ) : Bool :=
  let q := c - 1 - (if hasW1 then 1 else 0)
  if c = 0 ∨ 4 < c ∨ q > 2 then true
  else if hasW1 && !(w1Idx < c - 1) then true
  else if !hasW1 && w1Idx ≠ 0 then true
  else if q = 2 && !(hasW1 && w1Idx < 2) then true
  else if !(c ≤ ta ∧ ta ≤ 4) then true
  else if q = 0 && !(c ≤ tb ∧ tb ≤ 4) then true
  else if q > 0 && tb ≠ 0 then true
  else
    let allMin0 := (List.range c).all fun pos =>
      let a := b2iiA c w2M1 restM1 ta pos
      let b := b2iiB c hasW1 w1Idx tb pos
      a = 0 || b = 0
    if !allMin0 then true
    else
      let lhs := natSum c fun pos =>
        let a := b2iiA c w2M1 restM1 ta pos
        let b := b2iiB c hasW1 w1Idx tb pos
        12 * c12_3 a b c + 9 * c23_3 a b c
      let rhs := natSum c fun pos =>
        let a := b2iiA c w2M1 restM1 ta pos
        let b := b2iiB c hasW1 w1Idx tb pos
        let p1 := b2iiW1Pos1 hasW1 w1Idx pos
        let h1 := if p1 = 0 then 0 else g3ge p1 a b c
        13 * tot3 a b c + 3 * h1
      decide (lhs ≤ rhs)

private lemma cert_k2_2Bii_in :
    ∀ c : Fin 5, ∀ hasW1 : Bool, ∀ w1Idx : Fin 3, ∀ w2M1 : Bool,
    ∀ restM1 : Fin 8, ∀ ta tb : Fin 5,
      check2BiiOrbit c hasW1 w1Idx w2M1 restM1 ta tb = true := by
  decide

-- Subcase 2C: all shuffles of p elements of W and q elements of R3 in prefix 0..p+q-1.
private def shufMasks (c p : ℕ) : List ℕ :=
  (List.range (2 ^ c)).filter fun mask => maskWCount c mask = p

private def shufWIndex (mask i : ℕ) : ℕ :=
  natSum i fun r => if maskHas mask r then 1 else 0

private def shufRIndex (mask i : ℕ) : ℕ :=
  natSum i fun r => if !maskHas mask r then 1 else 0

private def c2A (c wM1 rM1 ta mask : ℕ) : ℕ :=
  firstBit c (fun i =>
    if maskHas mask i then maskHas wM1 (shufWIndex mask i)
    else maskHas rM1 (shufRIndex mask i)) ta

private def c2B (c tb mask : ℕ) : ℕ :=
  firstBit c (fun i => !maskHas mask i) tb

private def check2COrbit (p q wM1 rM1 ta tb : ℕ) : Bool :=
  let c := p + q
  if !(c ≤ ta ∧ ta ≤ 4) then true
  else if q = 0 && !(c ≤ tb ∧ tb ≤ 4) then true
  else if q > 0 && tb ≠ 0 then true
  else
    let ms := shufMasks c p
    let allMin0 := ms.all fun mask =>
      let a := c2A c wM1 rM1 ta mask
      let b := c2B c tb mask
      a = 0 || b = 0 || c = 0
    if !allMin0 then true
    else
      let lhs := ms.foldl (fun acc mask =>
        let a := c2A c wM1 rM1 ta mask
        let b := c2B c tb mask
        acc + (2 * c12_3 a b c + c23_3 a b c)) 0
      let rhs := ms.foldl (fun acc mask =>
        let a := c2A c wM1 rM1 ta mask
        let b := c2B c tb mask
        acc + 2 * tot3 a b c) 0
      decide (lhs ≤ rhs)

private lemma cert_k2_2C :
    ∀ p q : Fin 3, ∀ wM1 rM1 : Fin 4, ∀ ta tb : Fin 5,
      check2COrbit p q wM1 rM1 ta tb = true := by
  decide

private lemma cert_perms3_has2 :
    ∀ p ∈ perms3, p.1 = 2 ∨ p.2.1 = 2 ∨ p.2.2 = 2 := by
  decide

private lemma cert_g3_mono :
    ∀ k : Fin 5, 1 ≤ k.val → ∀ a b c : Fin 5, g3ge k a b c ≤ g3ge 1 a b c := by
  decide

private lemma cert_g3_le4 :
    ∀ k a b c : Fin 5, g3ge 4 a b c ≤ g3ge k a b c := by
  decide

private lemma cert_maskLastR :
    ∀ c : Fin 5, ∀ mask : Fin 16,
      (0 < maskLastR c mask → maskLastR c mask ≤ c.val ∧ maskHas mask (maskLastR c mask - 1) = false) ∧
      (∀ r : Fin 5, r.val < c.val → maskHas mask r = false → r.val + 1 ≤ maskLastR c mask) := by
  decide

private lemma cert_maskFirstLastW :
    ∀ c : Fin 5, ∀ mask : Fin 16,
      (maskWCount c mask > 0 → 0 < maskFirstW c mask ∧ maskFirstW c mask ≤ c.val ∧
        maskHas mask (maskFirstW c mask - 1) = true ∧
        ∀ r : Fin 5, r.val < c.val → maskHas mask r = true → maskFirstW c mask ≤ r.val + 1) ∧
      (maskWCount c mask = 0 → maskFirstW c mask = 0) ∧
      (maskWCount c mask > 0 → 0 < maskLastW c mask ∧ maskLastW c mask ≤ c.val ∧
        maskHas mask (maskLastW c mask - 1) = true ∧
        ∀ r : Fin 5, r.val < c.val → maskHas mask r = true → r.val + 1 ≤ maskLastW c mask) := by
  decide


private lemma cert_g3_le_two_thirds_nat {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) : 3 * g3ge 1 a b c ≤ 2 * tot3 a b c :=
  cert_g3_le_two_thirds ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h0

private lemma cert_c_le3_nat {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 4)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) : 3 * c12_3 a b c + 3 * c23_3 a b c ≤ 4 * tot3 a b c :=
  cert_c_le3 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h0

private lemma cert_k0_nat {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) (hbc : b = 0 ∨ c = 0) :
    3 * c12_3 a b c + 3 * c23_3 a b c ≤ 4 * tot3 a b c :=
  cert_k0 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h0 hbc

private lemma cert_k4_nat {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) (hcb : c ≤ b) :
    3 * c23_3 a b c ≤ 2 * tot3 a b c :=
  cert_k4 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h0 hcb

private lemma cert_k1_nat {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) (hm : min b c ≤ 1) :
    3 * c12_3 a b c + 2 * c23_3 a b c ≤ 3 * tot3 a b c +
      (if 1 ≤ b ∧ 1 ≤ c then g3ge 1 a b c else if c = 4 then g3ge 4 a b c else 0) :=
  cert_k1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h0 hm

private lemma cert_k3_nat {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) (hm : min b c ≤ 3) :
    2 * c23_3 a b c ≤ tot3 a b c + (if b < c then g3ge (b + 1) a b c else 0) :=
  cert_k3 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h0 hm

private lemma cert_k2_2A_nat {a b c mask : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5) (hm16 : mask < 16)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) (hmin : min b c ≤ 2) (hv : validPrefixMask b c mask = true)
    (hr2 : maskRCount c mask = 2 → maskWCount c mask = 2 ∧ maskLastW c mask < maskLastR c mask) :
    4 * c12_3 a b c + 3 * c23_3 a b c ≤ 4 * tot3 a b c + maskSW a b c mask :=
  cert_k2_2A ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨mask, hm16⟩ h0 hmin hv hr2

private lemma cert_k2_2Bi_nat {a b c mask : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5) (hm16 : mask < 16)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) (hmin : min b c ≤ 2) (hv : validPrefixMask b c mask = true)
    (hr2 : maskRCount c mask = 2 → 0 < maskFirstW c mask ∧ maskFirstW c mask < maskLastR c mask) :
    6 * c12_3 a b c + 6 * c23_3 a b c ≤ 7 * tot3 a b c +
      3 * (if maskFirstW c mask = 0 then 0 else g3ge (maskFirstW c mask) a b c) :=
  cert_k2_2Bi ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨mask, hm16⟩ h0 hmin hv hr2

private lemma cert_k2_2Bii_out_nat {a b c mask : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5) (hm16 : mask < 16)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) (hmin : min b c ≤ 2) (hv : validPrefixMask b c mask = true)
    (hw1 : maskWCount c mask ≤ 1)
    (hr2 : maskRCount c mask = 2 → 0 < maskFirstW c mask ∧ maskFirstW c mask < maskLastR c mask) :
    12 * c12_3 a b c + 9 * c23_3 a b c ≤ 13 * tot3 a b c +
      3 * (if maskFirstW c mask = 0 then 0 else g3ge (maskFirstW c mask) a b c) :=
  cert_k2_2Bii_out ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨mask, hm16⟩ h0 hmin hv hw1 hr2

private lemma cert_g3_le4_nat {k a b c : ℕ} (hk : k < 5) (ha : a < 5) (hb : b < 5) (hc : c < 5) :
    g3ge 4 a b c ≤ g3ge k a b c :=
  cert_g3_le4 ⟨k, hk⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

private lemma cert_k2_2Bii_in_nat {c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4)
    {hasW1 : Bool} {w1Idx : ℕ} (hw1 : w1Idx < 3) {w2M1 : Bool}
    {restM1 : ℕ} (hrm : restM1 < 8) {ta tb : ℕ} (hta : ta < 5) (htb : tb < 5)
    (hq2 : c - 1 - (if hasW1 then 1 else 0) ≤ 2)
    (hg2 : hasW1 = true → w1Idx < c - 1)
    (hg3 : hasW1 = false → w1Idx = 0)
    (hg4 : c - 1 - (if hasW1 then 1 else 0) = 2 → hasW1 = true ∧ w1Idx < 2)
    (hta_bd : c ≤ ta ∧ ta ≤ 4)
    (htb0 : c - 1 - (if hasW1 then 1 else 0) = 0 → c ≤ tb ∧ tb ≤ 4)
    (htbpos : 0 < c - 1 - (if hasW1 then 1 else 0) → tb = 0)
    (hall : ((List.range c).all fun pos =>
      b2iiA c w2M1 restM1 ta pos = 0 || b2iiB c hasW1 w1Idx tb pos = 0) = true) :
    (natSum c fun pos =>
      12 * c12_3 (b2iiA c w2M1 restM1 ta pos) (b2iiB c hasW1 w1Idx tb pos) c +
      9 * c23_3 (b2iiA c w2M1 restM1 ta pos) (b2iiB c hasW1 w1Idx tb pos) c) ≤
    (natSum c fun pos =>
      let p1 := b2iiW1Pos1 hasW1 w1Idx pos
      13 * tot3 (b2iiA c w2M1 restM1 ta pos) (b2iiB c hasW1 w1Idx tb pos) c +
      3 * (if p1 = 0 then 0 else g3ge p1 (b2iiA c w2M1 restM1 ta pos) (b2iiB c hasW1 w1Idx tb pos) c)) := by
  have h := cert_k2_2Bii_in ⟨c, by omega⟩ hasW1 ⟨w1Idx, hw1⟩ w2M1 ⟨restM1, hrm⟩ ⟨ta, hta⟩ ⟨tb, htb⟩
  unfold check2BiiOrbit at h
  dsimp only at h
  have h1 : ¬ (c = 0 ∨ 4 < c ∨ c - 1 - (if hasW1 then 1 else 0) > 2) := by omega
  have h2 : (hasW1 && !decide (w1Idx < c - 1)) = false := by cases hasW1 <;> simp_all
  have h3 : (!hasW1 && decide (w1Idx ≠ 0)) = false := by cases hasW1 <;> simp_all
  have h4 : (decide (c - 1 - (if hasW1 then 1 else 0) = 2) && !(hasW1 && decide (w1Idx < 2))) = false := by
    by_cases hq : c - 1 - (if hasW1 then 1 else 0) = 2
    · obtain ⟨ha, hb⟩ := hg4 hq; simp [ha, hb]
    · simp [hq]
  have h5 : (!decide (c ≤ ta ∧ ta ≤ 4)) = false := by simp [hta_bd]
  have h6 : (decide (c - 1 - (if hasW1 then 1 else 0) = 0) && !decide (c ≤ tb ∧ tb ≤ 4)) = false := by
    by_cases hq : c - 1 - (if hasW1 then 1 else 0) = 0
    · simp [hq, htb0 hq]
    · simp [hq]
  have h7 : (decide (c - 1 - (if hasW1 then 1 else 0) > 0) && decide (tb ≠ 0)) = false := by
    by_cases hq : c - 1 - (if hasW1 then 1 else 0) > 0
    · simp [hq, htbpos hq]
    · simp [hq]
  rw [if_neg h1] at h
  simp only [h2, h3, h4, h5, h6, h7, hall, Bool.not_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
  exact h

private lemma cert_k2_2C_nat {p q wM1 rM1 ta tb : ℕ}
    (hp : p < 3) (hq : q < 3) (hw : wM1 < 4) (hr : rM1 < 4) (hta : ta < 5) (htb : tb < 5)
    (hta_bd : p + q ≤ ta ∧ ta ≤ 4)
    (htb0 : q = 0 → p + q ≤ tb ∧ tb ≤ 4)
    (htbpos : 0 < q → tb = 0)
    (hall : ((shufMasks (p + q) p).all fun mask =>
      c2A (p + q) wM1 rM1 ta mask = 0 || c2B (p + q) tb mask = 0 || p + q = 0) = true) :
    (shufMasks (p + q) p).foldl (fun acc mask =>
      acc + (2 * c12_3 (c2A (p + q) wM1 rM1 ta mask) (c2B (p + q) tb mask) (p + q) +
        c23_3 (c2A (p + q) wM1 rM1 ta mask) (c2B (p + q) tb mask) (p + q))) 0 ≤
    (shufMasks (p + q) p).foldl (fun acc mask =>
      acc + 2 * tot3 (c2A (p + q) wM1 rM1 ta mask) (c2B (p + q) tb mask) (p + q)) 0 := by
  have h := cert_k2_2C ⟨p, hp⟩ ⟨q, hq⟩ ⟨wM1, hw⟩ ⟨rM1, hr⟩ ⟨ta, hta⟩ ⟨tb, htb⟩
  unfold check2COrbit at h
  dsimp only at h
  have h5 : (!decide (p + q ≤ ta ∧ ta ≤ 4)) = false := by simp [hta_bd]
  have h6 : (decide (q = 0) && !decide (p + q ≤ tb ∧ tb ≤ 4)) = false := by
    by_cases hq0 : q = 0
    · rw [decide_eq_true hq0, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq]
      exact htb0 hq0
    · simp [hq0]
  have h7 : (decide (q > 0) && decide (tb ≠ 0)) = false := by
    by_cases hq0 : q > 0
    · simp [hq0, htbpos hq0]
    · simp [hq0]
  simp only [h5, h6, h7, hall, Bool.not_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
  exact h

/- ### Section 2: Linear extensions, equivalence with `F`, and strict preference order -/

open scoped Classical

private def IsLinExt {α : Type*} [Fintype α] [PartialOrder α]
    (e : Fin (Fintype.card α) ≃ α) : Prop :=
  ∀ i j, e i ≤ e j → i ≤ j

private noncomputable def linExt (α : Type*) [Fintype α] [PartialOrder α] :
    Finset (Fin (Fintype.card α) ≃ α) := by
  classical
  exact univ.filter IsLinExt

private lemma mem_linExt {α : Type*} [Fintype α] [PartialOrder α]
    {e : Fin (Fintype.card α) ≃ α} :
    e ∈ linExt α ↔ ∀ i j, e i ≤ e j → i ≤ j := by
  classical
  simp [linExt, IsLinExt]

private lemma isLinExt_iff_symm_mono {α : Type*} [Fintype α] [PartialOrder α]
    (e : Fin (Fintype.card α) ≃ α) :
    e ∈ linExt α ↔ ∀ x y : α, x ≤ y → e.symm x ≤ e.symm y := by
  rw [mem_linExt]
  constructor
  · intro h x y hxy
    have := h (e.symm x) (e.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this hxy
  · intro h i j hij
    have := h (e i) (e j) hij
    simpa only [Equiv.symm_apply_apply] using this

private lemma linExt_nonempty_aux :
    ∀ (n : ℕ) (α : Type*) [Fintype α] [PartialOrder α],
      Fintype.card α = n → (linExt α).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro α _ _ hcard
    classical
    let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    refine ⟨e, mem_linExt.mpr fun i _ _ => ?_⟩
    omega
  | succ k ih =>
    intro α _ _ hcard
    classical
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨m, _, hm_min⟩ := (Set.toFinite (Set.univ : Set α)).exists_minimal Set.univ_nonempty
    let β := {x : α // x ≠ m}
    have hβ : Fintype.card β = k := by
      have h1 := Fintype.card_subtype_compl (fun x : α => x = m)
      have h2 : Fintype.card {x : α // x = m} = 1 := Fintype.card_unique
      change Fintype.card β = Fintype.card α - Fintype.card {x : α // x = m} at h1
      omega
    obtain ⟨e', he'⟩ := ih β hβ
    rw [mem_linExt] at he'
    let toF : Fin (k + 1) → α := fun i =>
      if h : i.val = 0 then m
      else (e' ⟨i.val - 1, by omega⟩).val
    have h_inj : Function.Injective toF := by
      intro i j hij
      dsimp only [toF] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact ((e' ⟨j.val - 1, by omega⟩).property hij.symm).elim
      · exact ((e' ⟨i.val - 1, by omega⟩).property hij).elim
      · have hsub : e' ⟨i.val - 1, by omega⟩ = e' ⟨j.val - 1, by omega⟩ := Subtype.ext hij
        have hidx := e'.injective hsub
        have : i.val - 1 = j.val - 1 := congrArg Fin.val hidx
        exact Fin.ext (by omega)
    have h_bij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨h_inj, by simp [hcard]⟩
    let e : Fin (Fintype.card α) ≃ α := (finCongr hcard).trans (Equiv.ofBijective toF h_bij)
    refine ⟨e, mem_linExt.mpr fun i j hij => ?_⟩
    change toF ⟨i.val, by omega⟩ ≤ toF ⟨j.val, by omega⟩ at hij
    dsimp only [toF] at hij
    split_ifs at hij with hi hj hj
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · exfalso
      have hle := hm_min (Set.mem_univ _) hij
      exact (e' ⟨i.val - 1, by omega⟩).property (le_antisymm hij hle)
    · have hle := he' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij
      have hval : i.val - 1 ≤ j.val - 1 := Fin.le_iff_val_le_val.mp hle
      exact Fin.le_iff_val_le_val.mpr (by omega)

private lemma linExt_nonempty (α : Type*) [Fintype α] [PartialOrder α] :
    (linExt α).Nonempty :=
  linExt_nonempty_aux (Fintype.card α) α rfl

private lemma F_ncard_and_lt_eq {P : Type} [Fintype P] [PartialOrder P]
    (F : Set (P →o ℕ)) (hall : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    F.ncard = (linExt P).card ∧
    ∀ x y : P, {f ∈ F | f x < f y}.ncard =
      ((linExt P).filter fun e => e.symm x < e.symm y).card := by
  classical
  have hnc : Nat.card P = Fintype.card P := Nat.card_eq_fintype_card
  let φ : ∀ e, e ∈ linExt P → (P →o ℕ) := fun e he =>
    ⟨fun x => (e.symm x).val + 1, fun a b hab =>
      Nat.add_le_add_right (Fin.le_iff_val_le_val.mp
        ((isLinExt_iff_symm_mono e).mp he a b hab)) 1⟩
  have hφ_mem : ∀ e (he : e ∈ linExt P), φ e he ∈ F := by
    intro e he
    rw [hall, hnc]
    ext k
    change (∃ x : P, (e.symm x).val + 1 = k) ↔ 1 ≤ k ∧ k ≤ Fintype.card P
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨by omega, (e.symm x).isLt⟩
    · rintro ⟨h1, h2⟩
      refine ⟨e ⟨k - 1, by omega⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      omega
  have hφ_inj : ∀ e₁ (h₁ : e₁ ∈ linExt P) e₂ (h₂ : e₂ ∈ linExt P),
      φ e₁ h₁ = φ e₂ h₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ hEq
    apply Equiv.symm_bijective.injective
    ext x
    have hx := congrArg (fun f : P →o ℕ => f x) hEq
    change (e₁.symm x).val + 1 = (e₂.symm x).val + 1 at hx
    omega
  have hφ_surj : ∀ f ∈ F, ∃ e, ∃ he : e ∈ linExt P, φ e he = f := by
    intro f hf
    have hrange : Set.range f = Set.Icc 1 (Fintype.card P) := hnc ▸ (hall f).mp hf
    have hbd : ∀ x : P, 1 ≤ f x ∧ f x ≤ Fintype.card P := fun x =>
      Set.mem_Icc.mp (hrange ▸ Set.mem_range_self x)
    let g : P → Fin (Fintype.card P) := fun x => ⟨f x - 1, by have := hbd x; omega⟩
    have hsurj : Function.Surjective g := by
      intro i
      have hi : i.val + 1 ∈ Set.range f := by
        rw [hrange, Set.mem_Icc]
        exact ⟨by omega, i.isLt⟩
      obtain ⟨x, hx⟩ := hi
      refine ⟨x, Fin.ext ?_⟩
      dsimp [g]
      omega
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp⟩
    let e : Fin (Fintype.card P) ≃ P := (Equiv.ofBijective g hbij).symm
    have he_symm : ∀ x : P, (e.symm x).val = f x - 1 := fun x => rfl
    have he : e ∈ linExt P := by
      rw [isLinExt_iff_symm_mono]
      intro a b hab
      have hfab := f.monotone hab
      have ha := hbd a
      have hb := hbd b
      exact Fin.le_iff_val_le_val.mpr (by rw [he_symm, he_symm]; omega)
    refine ⟨e, he, ?_⟩
    ext x
    change (e.symm x).val + 1 = f x
    have hx := hbd x
    rw [he_symm]
    omega
  have hF_eq : F.ncard = (linExt P).card := by
    rw [← Set.ncard_coe_finset (linExt P)]
    symm
    refine Set.ncard_congr (fun e he => φ e (Finset.mem_coe.mp he))
      (fun e he => hφ_mem e (Finset.mem_coe.mp he))
      (fun e₁ e₂ h₁ h₂ hEq => hφ_inj e₁ (Finset.mem_coe.mp h₁) e₂ (Finset.mem_coe.mp h₂) hEq) ?_
    intro f hf
    obtain ⟨e, he, rfl⟩ := hφ_surj f hf
    exact ⟨e, Finset.mem_coe.mpr he, rfl⟩
  refine ⟨hF_eq, fun x y => ?_⟩
  rw [← Set.ncard_coe_finset ((linExt P).filter fun e => e.symm x < e.symm y)]
  symm
  refine Set.ncard_congr
    (fun e he => φ e (mem_filter.mp (Finset.mem_coe.mp he)).1)
    (fun e he => ?_) (fun e₁ e₂ h₁ h₂ hEq => ?_) ?_
  · have hmem := mem_filter.mp (Finset.mem_coe.mp he)
    refine ⟨hφ_mem e hmem.1, ?_⟩
    change (e.symm x).val + 1 < (e.symm y).val + 1
    have hlt := Fin.lt_def.mp hmem.2
    omega
  · exact hφ_inj e₁ (mem_filter.mp (Finset.mem_coe.mp h₁)).1
      e₂ (mem_filter.mp (Finset.mem_coe.mp h₂)).1 hEq
  · rintro f ⟨hf, hxy⟩
    obtain ⟨e, he, rfl⟩ := hφ_surj f hf
    change (e.symm x).val + 1 < (e.symm y).val + 1 at hxy
    refine ⟨e, Finset.mem_coe.mpr (mem_filter.mpr ⟨he, Fin.lt_def.mpr (by omega)⟩), rfl⟩

private noncomputable def ltCnt {P : Type} [Fintype P] [PartialOrder P] (x y : P) : ℕ := by
  classical
  exact ((linExt P).filter fun e => e.symm x < e.symm y).card

private lemma ltCnt_add_symm {P : Type} [Fintype P] [PartialOrder P] {x y : P} (hne : x ≠ y) :
    ltCnt x y + ltCnt y x = (linExt P).card := by
  classical
  unfold ltCnt
  have hdisj : Disjoint ((linExt P).filter fun e => e.symm x < e.symm y)
      ((linExt P).filter fun e => e.symm y < e.symm x) := by
    rw [disjoint_filter]
    intro e _ h1 h2
    exact lt_asymm h1 h2
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    rcases lt_trichotomy (e.symm x) (e.symm y) with h | h | h
    · exact Or.inl ⟨he, h⟩
    · exact (hne (e.symm.injective h)).elim
    · exact Or.inr ⟨he, h⟩

private lemma ltCnt_gap {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (x y : P) :
    3 * ltCnt x y < (linExt P).card ∨ 2 * (linExt P).card < 3 * ltCnt x y := by
  have hpos : 0 < (linExt P).card := card_pos.mpr (linExt_nonempty P)
  have hposQ : (0 : ℚ) < ((linExt P).card : ℚ) := by exact_mod_cast hpos
  by_contra h
  push Not at h
  apply hno x y
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hposQ]
    have h1 : ((linExt P).card : ℚ) ≤ 3 * (ltCnt x y : ℚ) := by exact_mod_cast h.1
    linarith
  · rw [div_le_iff₀ hposQ]
    have h2 : 3 * (ltCnt x y : ℚ) ≤ 2 * ((linExt P).card : ℚ) := by exact_mod_cast h.2
    linarith

private lemma pref_trans {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    {x y z : P}
    (hxy : 2 * (linExt P).card < 3 * ltCnt x y)
    (hyz : 2 * (linExt P).card < 3 * ltCnt y z) :
    2 * (linExt P).card < 3 * ltCnt x z := by
  classical
  let A := (linExt P).filter fun e => e.symm x < e.symm y
  let B := (linExt P).filter fun e => e.symm y < e.symm z
  let C := (linExt P).filter fun e => e.symm x < e.symm z
  have hsub : A ∩ B ⊆ C := by
    intro e he
    rw [mem_inter, mem_filter, mem_filter] at he
    exact mem_filter.mpr ⟨he.1.1, lt_trans he.1.2 he.2.2⟩
  have hunion : (A ∪ B).card ≤ (linExt P).card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hinter : (A ∩ B).card ≤ C.card := card_le_card hsub
  have hui := card_union_add_card_inter A B
  have hA : A.card = ltCnt x y := rfl
  have hB : B.card = ltCnt y z := rfl
  have hC : C.card = ltCnt x z := rfl
  rcases ltCnt_gap hno x z with hlt | hgt
  · omega
  · exact hgt

private lemma sort_finset_by_pref {P : Type} [Fintype P] [PartialOrder P]
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (S : Finset P) :
    ∃ f : Fin S.card ↪ P,
      (∀ i, f i ∈ S) ∧
      (∀ i j : Fin S.card, i < j → 2 * (linExt P).card < 3 * ltCnt (f i) (f j)) := by
  classical
  let rel : P → P → Prop := fun x y => x = y ∨ 2 * (linExt P).card < 3 * ltCnt x y
  have htotal : ∀ a b : P, rel a b ∨ rel b a := by
    intro a b
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    · have hsum := ltCnt_add_symm hab
      rcases ltCnt_gap hno a b with h1 | h2
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inl (Or.inr h2)
  have htrans : ∀ a b c : P, rel a b → rel b c → rel a c := by
    rintro a b c (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (pref_trans hno h1 h2)
  have hanti : ∀ a b : P, rel a b → rel b a → a = b := by
    intro a b h1 h2
    by_contra hne
    have hsum := ltCnt_add_symm hne
    rcases h1 with rfl | h1'
    · exact hne rfl
    rcases h2 with rfl | h2'
    · exact hne rfl
    omega
  have : Std.Total rel := ⟨htotal⟩
  have : IsTrans P rel := ⟨htrans⟩
  have : Std.Antisymm rel := ⟨hanti⟩
  let l := S.sort rel
  have hl_len : l.length = S.card := S.length_sort rel
  have hl_nd : l.Nodup := S.sort_nodup rel
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ S := fun _ => S.mem_sort rel
  have hl_pw : l.Pairwise rel := S.pairwise_sort rel
  refine ⟨⟨fun i => l.get (i.cast hl_len.symm), fun i j hij => ?_⟩, ?_, ?_⟩
  · have hEq := (List.Nodup.get_inj_iff hl_nd).mp hij
    have hv : (i.cast hl_len.symm).val = (j.cast hl_len.symm).val := congrArg Fin.val hEq
    exact Fin.ext hv
  · intro i
    exact (hl_mem _).mp (List.get_mem l _)
  · intro i j hij
    have hrel := List.pairwise_iff_get.mp hl_pw (i.cast hl_len.symm) (j.cast hl_len.symm) hij
    rcases hrel with hEq | hlt
    · exfalso
      have hEq' := (List.Nodup.get_inj_iff hl_nd).mp hEq
      have hv : (i.cast hl_len.symm).val = (j.cast hl_len.symm).val := congrArg Fin.val hEq'
      exact (Fin.lt_def.mp hij).ne hv
    · exact hlt

/- ### Section 3: Uniform `r`-minimal deletion and insertion bijection -/

section Insertion

variable {P : Type} [Fintype P] [PartialOrder P]
variable {r : ℕ} (m : Fin r ↪ P) (hm : ∀ t : Fin r, ∀ y : P, ¬ y < m t)

private abbrev Rest (m : Fin r ↪ P) := {x : P // x ∉ Set.range m}

omit [PartialOrder P] in
private lemma card_rest_add : Fintype.card (Rest m) + r = Fintype.card P := by
  classical
  have h1 := Fintype.card_subtype_compl (fun x : P => x ∈ Set.range m)
  have h2 : Fintype.card {x : P // x ∈ Set.range m} = r := by
    rw [Fintype.card_of_subtype (univ.image m) (by intro x; simp [Set.mem_range])]
    rw [card_image_of_injective _ m.injective, card_fin]
  have h3 : Fintype.card {x : P // x ∈ Set.range m} ≤ Fintype.card P :=
    Fintype.card_subtype_le _
  change Fintype.card (Rest m) = Fintype.card P - Fintype.card {x : P // x ∈ Set.range m} at h1
  omega

private noncomputable def gapBound (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) : ℕ := by
  classical
  let S := ((univ.filter fun j : Fin (Fintype.card (Rest m)) => m t ≤ (g j).val).image Fin.val) ∪
    {Fintype.card (Rest m)}
  exact S.min' (by simp [S])

private lemma gapBound_le_q (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) :
    gapBound m g t ≤ Fintype.card (Rest m) := by
  classical
  unfold gapBound
  exact min'_le _ _ (by simp)

private lemma le_gapBound_iff (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) (k : ℕ) :
    k ≤ gapBound m g t ↔ k ≤ Fintype.card (Rest m) ∧
      ∀ j : Fin (Fintype.card (Rest m)), m t ≤ (g j).val → k ≤ j.val := by
  classical
  unfold gapBound
  rw [le_min'_iff]
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    exact ⟨h _ (Or.inr rfl), fun j hj => h j.val (Or.inl ⟨j, hj, rfl⟩)⟩
  · rintro ⟨hq, hall⟩ y (⟨j, hj, rfl⟩ | rfl)
    · exact hall j hj
    · exact hq

private lemma gapBound_lt_q_spec (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r)
    (hlt : gapBound m g t < Fintype.card (Rest m)) :
    m t ≤ (g ⟨gapBound m g t, hlt⟩).val := by
  classical
  have hmem := min'_mem
    (((univ.filter fun j : Fin (Fintype.card (Rest m)) => m t ≤ (g j).val).image Fin.val) ∪
      {Fintype.card (Rest m)}) (by simp)
  change gapBound m g t ∈ _ at hmem
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, mem_singleton] at hmem
  rcases hmem with ⟨j, hj, hjval⟩ | hq
  · have : j = ⟨gapBound m g t, hlt⟩ := Fin.ext hjval
    rwa [← this]
  · omega

private lemma not_le_of_lt_gapBound (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r)
    (j : Fin (Fintype.card (Rest m))) (hlt : j.val < gapBound m g t) :
    ¬ m t ≤ (g j).val := by
  intro hle
  have := ((le_gapBound_iff m g t (gapBound m g t)).mp le_rfl).2 j hle
  omega

private lemma gapBound_le_inc_card (hm : ∀ t : Fin r, ∀ y : P, ¬ y < m t)
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin r) :
    gapBound m g t + (r - 1) ≤ (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card := by
  classical
  let inc : Finset P := univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t
  let A : Finset P := (univ.filter fun j : Fin (Fintype.card (Rest m)) => j.val < gapBound m g t).image
    (fun j => (g j).val)
  let B : Finset P := (univ.erase t).image m
  have hA_sub : A ⊆ inc := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have hlt := (mem_filter.mp hj).2
    have hn1 := not_le_of_lt_gapBound m g t j hlt
    have hn2 : ¬ (g j).val ≤ m t := by
      intro hle
      rcases eq_or_lt_of_le hle with hEq | hlt'
      · exact (g j).property ⟨t, hEq.symm⟩
      · exact hm t (g j).val hlt'
    exact mem_filter.mpr ⟨mem_univ _, hn1, hn2⟩
  have hB_sub : B ⊆ inc := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    have hne := (mem_erase.mp hs).1
    have hn1 : ¬ m t ≤ m s := by
      intro hle
      rcases eq_or_lt_of_le hle with hEq | hlt'
      · exact hne (m.injective hEq).symm
      · exact hm s (m t) hlt'
    have hn2 : ¬ m s ≤ m t := by
      intro hle
      rcases eq_or_lt_of_le hle with hEq | hlt'
      · exact hne (m.injective hEq)
      · exact hm t (m s) hlt'
    exact mem_filter.mpr ⟨mem_univ _, hn1, hn2⟩
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro y hyA hyB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hyA
    obtain ⟨s, _, hs⟩ := mem_image.mp hyB
    exact (g j).property ⟨s, hs⟩
  have hA_card : A.card = gapBound m g t := by
    change ((univ.filter fun j : Fin (Fintype.card (Rest m)) => j.val < gapBound m g t).image
      (Subtype.val ∘ g)).card = gapBound m g t
    rw [card_image_of_injective _ (Subtype.val_injective.comp g.injective)]
    have hle := gapBound_le_q m g t
    have hbij : (univ.filter fun j : Fin (Fintype.card (Rest m)) => j.val < gapBound m g t).card =
        (range (gapBound m g t)).card := by
      refine card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; rw [mem_range] at hk
        exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩
    rw [hbij, card_range]
  have hB_card : B.card = r - 1 := by
    rw [card_image_of_injective _ m.injective, card_erase_of_mem (mem_univ t), card_fin]
  have hcard := card_le_card (union_subset hA_sub hB_sub)
  rw [card_union_of_disjoint hdisj, hA_card, hB_card] at hcard
  exact hcard

private def ValidIns (b : Fin r → ℕ) (x : (Fin r → ℕ) × Equiv.Perm (Fin r)) : Prop :=
  (∀ t, x.1 t ≤ b t) ∧ ∀ i j : Fin r, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j)

private noncomputable def insFinset (q : ℕ) (b : Fin r → ℕ) :
    Finset ((Fin r → Fin (q + 1)) × Equiv.Perm (Fin r)) := by
  classical
  exact univ.filter fun x =>
    (∀ t, (x.1 t).val ≤ b t) ∧ ∀ i j : Fin r, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j)

-- Build the Fin r ↪ Fin (q + r) position embedding from (gs, p)
private def insPos {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) : Fin r ↪ Fin (q + r) :=
  ⟨fun t => ⟨(gs t).val + (p.symm t).val, by have := (gs t).isLt; have := (p.symm t).isLt; omega⟩,
   by
     intro t₁ t₂ hEq
     have hv : (gs t₁).val + (p.symm t₁).val = (gs t₂).val + (p.symm t₂).val := congrArg Fin.val hEq
     rcases lt_trichotomy (p.symm t₁) (p.symm t₂) with hlt | heq | hgt
     · have hm1 := Fin.le_iff_val_le_val.mp (hmono _ _ hlt.le)
       simp only [Equiv.apply_symm_apply] at hm1
       have hltv := Fin.lt_def.mp hlt
       omega
     · exact p.symm.injective heq
     · have hm2 := Fin.le_iff_val_le_val.mp (hmono _ _ hgt.le)
       simp only [Equiv.apply_symm_apply] at hm2
       have hgtv := Fin.lt_def.mp hgt
       omega⟩

private lemma insPos_lt_iff {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t₁ t₂ : Fin r) :
    insPos gs p hmono t₁ < insPos gs p hmono t₂ ↔ p.symm t₁ < p.symm t₂ := by
  constructor
  · intro hlt
    have hv : (gs t₁).val + (p.symm t₁).val < (gs t₂).val + (p.symm t₂).val :=
      Fin.lt_def.mp hlt
    by_contra hge
    have hle : p.symm t₂ ≤ p.symm t₁ := not_lt.mp hge
    have hm := Fin.le_iff_val_le_val.mp (hmono _ _ hle)
    simp only [Equiv.apply_symm_apply] at hm
    have hlev := Fin.le_iff_val_le_val.mp hle
    omega
  · intro hlt
    have hm := Fin.le_iff_val_le_val.mp (hmono _ _ hlt.le)
    simp only [Equiv.apply_symm_apply] at hm
    have hltv := Fin.lt_def.mp hlt
    exact Fin.lt_def.mpr (by change (gs t₁).val + (p.symm t₁).val < (gs t₂).val + (p.symm t₂).val; omega)

private lemma rest_card_of_emb {q : ℕ} (φ : Fin r ↪ Fin (q + r)) :
    (univ \ univ.image φ).card = q := by
  classical
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injective _ φ.injective, card_univ, Fintype.card_fin]
  omega

private lemma rest_emb_lt_insPos_iff {q : ℕ} (gs : Fin r → Fin (q + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t : Fin r) (j : Fin q) :
    let φ := insPos gs p hmono
    let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
    emb j < φ t ↔ j.val < (gs t).val := by
  classical
  intro φ emb
  let Slt := univ.filter fun k : Fin (q + r) => k < φ t
  let Simg := Slt ∩ univ.image φ
  let Srest := Slt ∩ (univ \ univ.image φ)
  have hSlt_card : Slt.card = (φ t).val := by
    have : Slt.card = (range (φ t).val).card := by
      refine card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact mem_range.mpr (Fin.lt_def.mp (mem_filter.mp hk).2)
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro a ha; rw [mem_range] at ha
        exact ⟨⟨a, lt_trans ha (φ t).isLt⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr ha⟩, rfl⟩
    rw [this, card_range]
  have hSimg_card : Simg.card = (p.symm t).val := by
    have : Simg.card = (range (p.symm t).val).card := by
      refine card_bij (fun k hk => (p.symm (Classical.choose (mem_image.mp (mem_inter.mp hk).2))).val) ?_ ?_ ?_
      · intro k hk
        have hmem := mem_inter.mp hk
        have hch := Classical.choose_spec (mem_image.mp hmem.2)
        have hlt : φ (Classical.choose (mem_image.mp hmem.2)) < φ t := by
          rw [hch.2]; exact (mem_filter.mp hmem.1).2
        rw [insPos_lt_iff] at hlt
        exact mem_range.mpr (Fin.lt_def.mp hlt)
      · intro k₁ h₁ k₂ h₂ hEq
        have hc₁ := Classical.choose_spec (mem_image.mp (mem_inter.mp h₁).2)
        have hc₂ := Classical.choose_spec (mem_image.mp (mem_inter.mp h₂).2)
        have ht : Classical.choose (mem_image.mp (mem_inter.mp h₁).2) =
            Classical.choose (mem_image.mp (mem_inter.mp h₂).2) :=
          p.symm.injective (Fin.ext hEq)
        rw [← hc₁.2, ← hc₂.2, ht]
      · intro a ha
        rw [mem_range] at ha
        let s : Fin r := p ⟨a, lt_trans ha (p.symm t).isLt⟩
        have hs_lt : φ s < φ t := by
          rw [insPos_lt_iff]
          simp only [s, Equiv.symm_apply_apply]
          exact Fin.lt_def.mpr ha
        have hmem : φ s ∈ Simg :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs_lt⟩, mem_image_of_mem _ (mem_univ _)⟩
        refine ⟨φ s, hmem, ?_⟩
        have hch := Classical.choose_spec (mem_image.mp (mem_inter.mp hmem).2)
        have hs_eq : Classical.choose (mem_image.mp (mem_inter.mp hmem).2) = s := φ.injective hch.2
        rw [hs_eq]
        simp [s]
    rw [this, card_range]
  have hSlt_split : Slt = Simg ∪ Srest := by
    ext k
    simp only [Simg, Srest, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  have hS_disj : Disjoint Simg Srest := by
    rw [disjoint_left]
    intro k h1 h2
    exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
  have hSrest_card : Srest.card = (gs t).val := by
    have := card_union_of_disjoint hS_disj
    rw [← hSlt_split, hSlt_card, hSimg_card] at this
    change (gs t).val + (p.symm t).val = (p.symm t).val + Srest.card at this
    omega
  -- Now compare `emb j` with `Srest`!
  have hemb_mem : ∀ i : Fin q, emb i ∈ univ \ univ.image φ := fun i =>
    orderEmbOfFin_mem _ (rest_card_of_emb φ) i
  have hSrest_eq : Srest = (univ.filter fun i : Fin q => emb i < φ t).image emb := by
    ext k
    simp only [Srest, Slt, mem_inter, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hklt, hkrest⟩
      have hrange : k ∈ Set.range emb := by
        rw [range_orderEmbOfFin]
        exact hkrest
      obtain ⟨i, rfl⟩ := hrange
      exact ⟨i, hklt, rfl⟩
    · rintro ⟨i, hilt, rfl⟩
      exact ⟨hilt, hemb_mem i⟩
  have hfilt_card : (univ.filter fun i : Fin q => emb i < φ t).card = (gs t).val := by
    rw [← card_image_of_injective _ emb.injective, ← hSrest_eq, hSrest_card]
  have hfilt_eq : (univ.filter fun i : Fin q => emb i < φ t) =
      univ.filter fun i : Fin q => i.val < (gs t).val := by
    apply eq_of_subset_of_card_le
    · intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      by_contra hge
      push Not at hge
      have hsub : (univ.filter fun u : Fin q => u ≤ i) ⊆ univ.filter fun u : Fin q => emb u < φ t := by
        intro u hu
        rw [mem_filter] at hu ⊢
        exact ⟨mem_univ _, lt_of_le_of_lt (emb.monotone hu.2) hi.2⟩
      have hc1 : (univ.filter fun u : Fin q => u ≤ i).card = i.val + 1 := by
        have : (univ.filter fun u : Fin q => u ≤ i).card = (range (i.val + 1)).card := by
          refine card_bij (fun u _ => u.val) ?_ ?_ ?_
          · intro u hu; exact mem_range.mpr (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (mem_filter.mp hu).2))
          · intro u₁ _ u₂ _ h; exact Fin.ext h
          · intro a ha; rw [mem_range] at ha
            exact ⟨⟨a, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.le_iff_val_le_val.mpr (by dsimp; omega)⟩, rfl⟩
        rw [this, card_range]
      have hc2 := card_le_card hsub
      rw [hc1, hfilt_card] at hc2
      omega
    · rw [hfilt_card]
      have hgs_le : (gs t).val ≤ q := Nat.le_of_lt_succ (gs t).isLt
      have hc : (univ.filter fun i : Fin q => i.val < (gs t).val).card = (gs t).val := by
        have : (univ.filter fun i : Fin q => i.val < (gs t).val).card = (range (gs t).val).card := by
          refine card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro a ha; rw [mem_range] at ha
            exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
        rw [this, card_range]
      rw [hc]
  have := Finset.ext_iff.mp hfilt_eq j
  simpa only [mem_filter, mem_univ, true_and] using this

-- Exact extension bijection: LinExt P ≃ Σ g ∈ LinExt (Rest m), insFinset q (gapBound m g)
private noncomputable def mergeExt
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) :
    Fin (Fintype.card P) ≃ P := by
  classical
  let q := Fintype.card (Rest m)
  let φ := insPos gs p hmono
  let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
  let toPos : P → Fin (q + r) := fun x =>
    if h : x ∈ Set.range m then φ (Classical.choose h)
    else emb (g.symm ⟨x, h⟩)
  have h_inj : Function.Injective toPos := by
    intro x y hxy
    dsimp only [toPos] at hxy
    split_ifs at hxy with hx hy hy
    · have ht := φ.injective hxy
      rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, ht]
    · exfalso
      have h1 : φ (Classical.choose hx) ∈ univ.image φ := mem_image_of_mem _ (mem_univ _)
      have h2 : emb (g.symm ⟨y, hy⟩) ∈ univ \ univ.image φ :=
        orderEmbOfFin_mem _ (rest_card_of_emb φ) _
      rw [hxy] at h1
      exact (mem_sdiff.mp h2).2 h1
    · exfalso
      have h1 : φ (Classical.choose hy) ∈ univ.image φ := mem_image_of_mem _ (mem_univ _)
      have h2 : emb (g.symm ⟨x, hx⟩) ∈ univ \ univ.image φ :=
        orderEmbOfFin_mem _ (rest_card_of_emb φ) _
      rw [← hxy] at h1
      exact (mem_sdiff.mp h2).2 h1
    · have hEq := g.symm.injective (emb.injective hxy)
      exact congrArg Subtype.val hEq
  have h_bij : Function.Bijective toPos :=
    (Fintype.bijective_iff_injective_and_card toPos).mpr
      ⟨h_inj, by simp only [Fintype.card_fin]; exact (card_rest_add m).symm⟩
  exact (finCongr (card_rest_add m).symm).trans (Equiv.ofBijective toPos h_bij).symm

omit [PartialOrder P] in
private lemma mergeExt_symm_m
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t : Fin r) :
    ((mergeExt m g gs p hmono).symm (m t)).val = (insPos gs p hmono t).val := by
  classical
  unfold mergeExt
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.ofBijective_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  have hm_mem : m t ∈ Set.range m := ⟨t, rfl⟩
  rw [dif_pos hm_mem]
  have hch : Classical.choose hm_mem = t := m.injective (Classical.choose_spec hm_mem)
  rw [hch]

omit [PartialOrder P] in
private lemma mergeExt_symm_rest
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (j : Fin (Fintype.card (Rest m))) :
    ((mergeExt m g gs p hmono).symm (g j).val).val =
      ((univ \ univ.image (insPos gs p hmono)).orderEmbOfFin
        (rest_card_of_emb (insPos gs p hmono)) j).val := by
  classical
  unfold mergeExt
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.ofBijective_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  rw [dif_neg (g j).property]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply]

omit [PartialOrder P] in
private lemma mergeExt_lt_m_iff
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j)) (t₁ t₂ : Fin r) :
    (mergeExt m g gs p hmono).symm (m t₁) < (mergeExt m g gs p hmono).symm (m t₂) ↔
      p.symm t₁ < p.symm t₂ := by
  rw [Fin.lt_def, mergeExt_symm_m, mergeExt_symm_m, ← Fin.lt_def,
    insPos_lt_iff]

omit [PartialOrder P] in
private lemma mergeExt_rest_lt_m_iff
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (gs : Fin r → Fin (Fintype.card (Rest m) + 1)) (p : Equiv.Perm (Fin r))
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j))
    (j : Fin (Fintype.card (Rest m))) (t : Fin r) :
    (mergeExt m g gs p hmono).symm (g j).val < (mergeExt m g gs p hmono).symm (m t) ↔
      j.val < (gs t).val := by
  rw [Fin.lt_def, mergeExt_symm_rest, mergeExt_symm_m, ← Fin.lt_def]
  exact rest_emb_lt_insPos_iff gs p hmono t j

private lemma mergeExt_mem_linExt (hm : ∀ t : Fin r, ∀ y : P, ¬ y < m t)
    {g : Fin (Fintype.card (Rest m)) ≃ Rest m} (hg : g ∈ linExt (Rest m))
    {gs : Fin r → Fin (Fintype.card (Rest m) + 1)} {p : Equiv.Perm (Fin r)}
    (hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j))
    (hbd : ∀ t, (gs t).val ≤ gapBound m g t) :
    mergeExt m g gs p hmono ∈ linExt P := by
  classical
  rw [isLinExt_iff_symm_mono]
  intro x y hxy
  by_cases hx : x ∈ Set.range m
  · obtain ⟨t, rfl⟩ := hx
    by_cases hy : y ∈ Set.range m
    · obtain ⟨s, rfl⟩ := hy
      rcases eq_or_lt_of_le hxy with hEq | hlt
      · rw [hEq]
      · exact (hm s (m t) hlt).elim
    · let j := g.symm ⟨y, hy⟩
      have hj : (g j).val = y := by simp [j]
      rw [← hj] at hxy ⊢
      have hle := ((le_gapBound_iff m g t (gs t).val).mp (hbd t)).2 j hxy
      have hnotlt : ¬ (mergeExt m g gs p hmono).symm (g j).val <
          (mergeExt m g gs p hmono).symm (m t) := by
        rw [mergeExt_rest_lt_m_iff]
        omega
      exact le_of_not_gt hnotlt
  · by_cases hy : y ∈ Set.range m
    · obtain ⟨s, rfl⟩ := hy
      rcases eq_or_lt_of_le hxy with hEq | hlt
      · exact (hx ⟨s, hEq.symm⟩).elim
      · exact (hm s x hlt).elim
    · let jx := g.symm ⟨x, hx⟩
      let jy := g.symm ⟨y, hy⟩
      have hgx : (g jx).val = x := by simp [jx]
      have hgy : (g jy).val = y := by simp [jy]
      have hle_j : jx ≤ jy :=
        (isLinExt_iff_symm_mono g).mp hg (⟨x, hx⟩ : Rest m) (⟨y, hy⟩ : Rest m) hxy
      rw [Fin.le_iff_val_le_val, ← hgx, ← hgy, mergeExt_symm_rest, mergeExt_symm_rest,
        ← Fin.le_iff_val_le_val]
      exact ((univ \ univ.image (insPos gs p hmono)).orderEmbOfFin
        (rest_card_of_emb (insPos gs p hmono))).monotone hle_j

-- Sum identity: for any predicate W on LinExt P, summing over LinExt P equals double sum over g and insFinset
private lemma sum_linExt_eq_sigma_ins (hm : ∀ t : Fin r, ∀ y : P, ¬ y < m t)
    (W : (Fin (Fintype.card P) ≃ P) → ℕ) :
    ∑ e ∈ linExt P, W e =
      ∑ g ∈ linExt (Rest m),
        ∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
          if hx : ∀ i j : Fin r, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then
            W (mergeExt m g x.1 x.2 hx)
          else 0 := by
  classical
  rw [← Finset.sum_sigma (linExt (Rest m)) (fun g => insFinset (Fintype.card (Rest m)) (gapBound m g))
    (fun s => if hx : ∀ i j : Fin r, i ≤ j → s.2.1 (s.2.2 i) ≤ s.2.1 (s.2.2 j) then
      W (mergeExt m s.1 s.2.1 s.2.2 hx) else 0)]
  symm
  refine sum_bij (fun s hs =>
    mergeExt m s.1 s.2.1 s.2.2 (mem_filter.mp (mem_sigma.mp hs).2).2.2) ?_ ?_ ?_ ?_
  · intro s hs
    have h1 := (mem_sigma.mp hs).1
    have h2 := (mem_filter.mp (mem_sigma.mp hs).2).2
    exact mergeExt_mem_linExt m hm h1 h2.2 h2.1
  · intro s₁ h₁ s₂ h₂ hEq
    have hm₁ := (mem_filter.mp (mem_sigma.mp h₁).2).2.2
    have hm₂ := (mem_filter.mp (mem_sigma.mp h₂).2).2.2
    -- First show `p₁ = p₂` from ordering of `m t`
    have hp : s₁.2.2 = s₂.2.2 := by
      apply Equiv.symm_bijective.injective
      ext t
      -- Both `s₁.2.2.symm` and `s₂.2.2.symm` order `Fin r` identically via `e.symm ∘ m`
      have hord : ∀ t₁ t₂ : Fin r, s₁.2.2.symm t₁ < s₁.2.2.symm t₂ ↔ s₂.2.2.symm t₁ < s₂.2.2.symm t₂ := by
        intro t₁ t₂
        rw [← mergeExt_lt_m_iff m s₁.1 s₁.2.1 s₁.2.2 hm₁, hEq,
          mergeExt_lt_m_iff m s₂.1 s₂.2.1 s₂.2.2 hm₂]
      -- Equal strict orderings of Fin r imply identical bijections
      have hcard_lt : ∀ p : Equiv.Perm (Fin r), (univ.filter fun u : Fin r => p.symm u < p.symm t).card =
          (p.symm t).val := by
        intro p
        have : (univ.filter fun u : Fin r => p.symm u < p.symm t).card = (range (p.symm t).val).card := by
          refine card_bij (fun u _ => (p.symm u).val) ?_ ?_ ?_
          · intro u hu; exact mem_range.mpr (Fin.lt_def.mp (mem_filter.mp hu).2)
          · intro u₁ _ u₂ _ h; exact p.symm.injective (Fin.ext h)
          · intro a ha; rw [mem_range] at ha
            exact ⟨p ⟨a, lt_trans ha (p.symm t).isLt⟩,
              mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, ha]⟩, by simp⟩
        rw [this, card_range]
      rw [← hcard_lt s₁.2.2, ← hcard_lt s₂.2.2]
      congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hord]
    -- Next show `gs₁ = gs₂` from `mergeExt_symm_m`
    have hgs : s₁.2.1 = s₂.2.1 := by
      funext t
      have hv1 := mergeExt_symm_m m s₁.1 s₁.2.1 s₁.2.2 hm₁ t
      have hv2 := mergeExt_symm_m m s₂.1 s₂.2.1 s₂.2.2 hm₂ t
      rw [hEq] at hv1
      have : (insPos s₁.2.1 s₁.2.2 hm₁ t).val = (insPos s₂.2.1 s₂.2.2 hm₂ t).val := hv1.symm.trans hv2
      change (s₁.2.1 t).val + (s₁.2.2.symm t).val = (s₂.2.1 t).val + (s₂.2.2.symm t).val at this
      rw [hp] at this
      exact Fin.ext (by omega)
    -- Finally show `g₁ = g₂` from `mergeExt_symm_rest`
    have hg : s₁.1 = s₂.1 := by
      ext j
      -- Show `(s₁.1 j).val = (s₂.1 j).val` by showing their images under `e.symm` are equal
      have hpos : (mergeExt m s₁.1 s₁.2.1 s₁.2.2 hm₁).symm (s₁.1 j).val =
          (mergeExt m s₂.1 s₂.2.1 s₂.2.2 hm₂).symm (s₂.1 j).val := by
        apply Fin.ext
        rw [mergeExt_symm_rest, mergeExt_symm_rest]
        have hφ : insPos s₁.2.1 s₁.2.2 hm₁ = insPos s₂.2.1 s₂.2.2 hm₂ := by
          ext t
          change (s₁.2.1 t).val + (s₁.2.2.symm t).val = (s₂.2.1 t).val + (s₂.2.2.symm t).val
          rw [hgs, hp]
        simp only [hφ]
      rw [hEq] at hpos
      exact (mergeExt m s₂.1 s₂.2.1 s₂.2.2 hm₂).symm.injective hpos
    exact Sigma.ext hg (by
      apply heq_of_eq
      exact Prod.ext hgs hp)
  · -- Surjectivity: decompose any `e ∈ linExt P` into `(g, (gs, p))`
    intro e he
    let q := Fintype.card (Rest m)
    let φ : Fin r ↪ Fin (q + r) :=
      ⟨fun t => (e.symm (m t)).cast (card_rest_add m).symm,
       fun t₁ t₂ hEq => m.injective (e.symm.injective (Fin.ext (by simpa using congrArg Fin.val hEq)))⟩
    let img := univ.image φ
    have himg_card : img.card = r := by
      rw [card_image_of_injective _ φ.injective, card_fin]
    let ord := img.orderEmbOfFin himg_card
    have hord_mem : ∀ i : Fin r, ∃ t : Fin r, φ t = ord i := by
      intro i
      have := orderEmbOfFin_mem img himg_card i
      obtain ⟨t, _, ht⟩ := mem_image.mp this
      exact ⟨t, ht⟩
    let pFun : Fin r → Fin r := fun i => Classical.choose (hord_mem i)
    have hp_spec : ∀ i, φ (pFun i) = ord i := fun i => Classical.choose_spec (hord_mem i)
    have hp_inj : Function.Injective pFun := by
      intro i j hEq
      have : ord i = ord j := by rw [← hp_spec i, ← hp_spec j, hEq]
      exact ord.injective this
    let p : Equiv.Perm (Fin r) := Equiv.ofBijective pFun
      ((Fintype.bijective_iff_injective_and_card pFun).mpr ⟨hp_inj, rfl⟩)
    have hp_ord : ∀ i : Fin r, φ (p i) = ord i := hp_spec
    have hgs_bound : ∀ t : Fin r, (p.symm t).val ≤ (φ t).val ∧ (φ t).val - (p.symm t).val ≤ q := by
      intro t
      have hlt_le : (p.symm t).val ≤ (φ t).val := by
        have hsub : (range (p.symm t).val).image (fun a => if h : a < r then (ord ⟨a, h⟩).val else 0) ⊆
            range (φ t).val := by
          intro v hv
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
          rw [mem_range] at ha ⊢
          have har : a < r := lt_trans ha (p.symm t).isLt
          rw [dif_pos har]
          have hlt : ord ⟨a, har⟩ < ord (p.symm t) := ord.strictMono (Fin.lt_def.mpr ha)
          rw [← hp_ord (p.symm t), Equiv.apply_symm_apply] at hlt
          exact Fin.lt_def.mp hlt
        have hcard := card_le_card hsub
        rw [card_range, card_image_of_injOn] at hcard
        · rwa [card_range] at hcard
        · intro a ha b hb hEq
          rw [mem_coe, mem_range] at ha hb
          have har : a < r := lt_trans ha (p.symm t).isLt
          have hbr : b < r := lt_trans hb (p.symm t).isLt
          dsimp only at hEq
          rw [dif_pos har, dif_pos hbr] at hEq
          exact congrArg Fin.val (ord.injective (Fin.ext hEq))
      have hgt_le : r - 1 - (p.symm t).val ≤ q + r - 1 - (φ t).val := by
        have hsub : (Ioo (p.symm t).val r).image (fun a => if h : a < r then (ord ⟨a, h⟩).val else 0) ⊆
            Ioo (φ t).val (q + r) := by
          intro v hv
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
          rw [mem_Ioo] at ha ⊢
          rw [dif_pos ha.2]
          have hlt : ord (p.symm t) < ord ⟨a, ha.2⟩ := ord.strictMono (Fin.lt_def.mpr ha.1)
          rw [← hp_ord (p.symm t), Equiv.apply_symm_apply] at hlt
          exact ⟨Fin.lt_def.mp hlt, (ord ⟨a, ha.2⟩).isLt⟩
        have hcard := card_le_card hsub
        rw [Nat.card_Ioo, card_image_of_injOn] at hcard
        · rw [Nat.card_Ioo] at hcard; omega
        · intro a ha b hb hEq
          rw [mem_coe, mem_Ioo] at ha hb
          dsimp only at hEq
          rw [dif_pos ha.2, dif_pos hb.2] at hEq
          exact congrArg Fin.val (ord.injective (Fin.ext hEq))
      have := (φ t).isLt
      have := (p.symm t).isLt
      omega
    let gs : Fin r → Fin (q + 1) := fun t => ⟨(φ t).val - (p.symm t).val, by have := hgs_bound t; omega⟩
    have hmono : ∀ i j : Fin r, i ≤ j → gs (p i) ≤ gs (p j) := by
      intro i j hij
      apply Fin.le_iff_val_le_val.mpr
      dsimp only [gs]
      simp only [Equiv.symm_apply_apply]
      -- Since ord is strictly increasing, ord j - ord i >= j - i
      have hstep : ∀ a b : Fin r, a ≤ b → b.val - a.val ≤ (ord b).val - (ord a).val := by
        intro a b hab
        induction hn : b.val - a.val generalizing b with
        | zero => omega
        | succ d ih =>
          let b' : Fin r := ⟨b.val - 1, by omega⟩
          have hab' : a ≤ b' := Fin.le_iff_val_le_val.mpr (by dsimp [b']; omega)
          have hlt : b' < b := Fin.lt_def.mpr (by dsimp [b']; omega)
          have hordlt : (ord b').val < (ord b).val := Fin.lt_def.mp (ord.strictMono hlt)
          have hle_ab' : (ord a).val ≤ (ord b').val := Fin.le_iff_val_le_val.mp (ord.monotone hab')
          have := ih b' hab' (by dsimp [b']; omega)
          omega
      have h1 := hstep i j hij
      rw [← hp_ord i, ← hp_ord j] at h1
      have hle_φ : (φ (p i)).val ≤ (φ (p j)).val := by
        rw [hp_ord i, hp_ord j]
        exact Fin.le_iff_val_le_val.mp (ord.monotone hij)
      have hi_le : i.val ≤ (φ (p i)).val := by
        have := (hgs_bound (p i)).1; simpa using this
      have hj_le : j.val ≤ (φ (p j)).val := by
        have := (hgs_bound (p j)).1; simpa using this
      have hijv := Fin.le_iff_val_le_val.mp hij
      omega
    have hφ_eq : insPos gs p hmono = φ := by
      ext t
      change (gs t).val + (p.symm t).val = (φ t).val
      dsimp only [gs]
      have := (hgs_bound t).1
      omega
    let emb := (univ \ univ.image φ).orderEmbOfFin (rest_card_of_emb φ)
    have hg_notmem : ∀ j : Fin q, e ((emb j).cast (card_rest_add m)) ∉ Set.range m := by
      intro j ⟨t, ht⟩
      have h1 : emb j ∈ univ \ univ.image φ := orderEmbOfFin_mem _ (rest_card_of_emb φ) j
      have h2 : emb j = φ t := by
        apply Fin.ext
        change (emb j).val = ((e.symm (m t)).cast (card_rest_add m).symm).val
        rw [ht]
        simp
      exact (mem_sdiff.mp h1).2 (h2 ▸ mem_image_of_mem _ (mem_univ t))
    let gFun : Fin q → Rest m := fun j => ⟨e ((emb j).cast (card_rest_add m)), hg_notmem j⟩
    have hg_inj : Function.Injective gFun := by
      intro j₁ j₂ hEq
      have hv := congrArg Subtype.val hEq
      dsimp [gFun] at hv
      exact emb.injective (Fin.ext (by simpa using congrArg Fin.val (e.injective hv)))
    let g : Fin q ≃ Rest m := Equiv.ofBijective gFun
      ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hg_inj, by simp [q]⟩)
    have hg_lin : g ∈ linExt (Rest m) := by
      rw [mem_linExt]
      intro i j hij
      have hle := mem_linExt.mp he ((emb i).cast (card_rest_add m))
        ((emb j).cast (card_rest_add m)) hij
      exact emb.le_iff_le.mp (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hle))
    have hbd : ∀ t, (gs t).val ≤ gapBound m g t := by
      intro t
      rw [le_gapBound_iff]
      refine ⟨Nat.le_of_lt_succ (gs t).isLt, fun j hj => ?_⟩
      by_contra hlt
      push Not at hlt
      have hlt_emb : emb j < insPos gs p hmono t := by
        have h := (rest_emb_lt_insPos_iff gs p hmono t j).mpr hlt
        simpa only [hφ_eq] using h
      have hlt_e : (emb j).cast (card_rest_add m) < e.symm (m t) := by
        rw [hφ_eq] at hlt_emb
        exact Fin.lt_def.mpr (Fin.lt_def.mp hlt_emb)
      have hle_e := (isLinExt_iff_symm_mono e).mp he (m t) (g j).val hj
      have hgj : e.symm (g j).val = (emb j).cast (card_rest_add m) := by
        simp [g, gFun]
      rw [hgj] at hle_e
      exact not_lt_of_ge hle_e hlt_e
    refine ⟨⟨g, (gs, p)⟩, mem_sigma.mpr ⟨hg_lin, mem_filter.mpr ⟨mem_univ _, hbd, hmono⟩⟩, ?_⟩
    apply Equiv.symm_bijective.injective
    ext x
    by_cases hx : x ∈ Set.range m
    · obtain ⟨t, rfl⟩ := hx
      rw [mergeExt_symm_m, hφ_eq]
      rfl
    · let j := g.symm ⟨x, hx⟩
      have hgx : (g j).val = x := by simp [j]
      rw [← hgx, mergeExt_symm_rest]
      simp only [hφ_eq]
      change (emb j).val = (e.symm (e ((emb j).cast (card_rest_add m)))).val
      simp
  · intro s hs
    have hm := (mem_filter.mp (mem_sigma.mp hs).2).2.2
    rw [dif_pos hm]

-- Equate `insFinset` cardinalities to our fast computable `tot4/c12_4/c23_4/c34_4` and `tot3/c12_3/c23_3/g3ge`!

private lemma sum_mono4_eq {q : ℕ} (u0 u1 u2 u3 : ℕ) (h0 : u0 ≤ q) (h1 : u1 ≤ q)
    (h2 : u2 ≤ q) (h3 : u3 ≤ q) :
    ((univ : Finset (Fin 4 → Fin (q + 1))).filter fun x =>
      (x 0).val ≤ u0 ∧ (x 1).val ≤ u1 ∧ (x 2).val ≤ u2 ∧ (x 3).val ≤ u3 ∧
      x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3).card = mono4 u0 u1 u2 u3 := by
  classical
  unfold mono4
  simp only [sumIcc_eq_sum_Icc]
  let S := (univ : Finset (Fin 4 → Fin (q + 1))).filter fun x =>
    (x 0).val ≤ u0 ∧ (x 1).val ≤ u1 ∧ (x 2).val ≤ u2 ∧ (x 3).val ≤ u3 ∧
    x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3
  let T := (Icc 0 u0).sigma fun x0 =>
    (Icc x0 u1).sigma fun x1 =>
      (Icc x1 u2).sigma fun x2 => Icc x2 u3
  have hT_card : T.card = ∑ x0 ∈ Icc 0 u0, ∑ x1 ∈ Icc x0 u1, ∑ x2 ∈ Icc x1 u2,
      if x2 ≤ u3 then u3 + 1 - x2 else 0 := by
    simp only [T, card_sigma, Nat.card_Icc]
    refine sum_congr rfl fun x0 _ => sum_congr rfl fun x1 _ => sum_congr rfl fun x2 _ => ?_
    split_ifs with h <;> omega
  rw [← hT_card]
  refine card_bij (fun x _ => ⟨(x 0).val, ⟨(x 1).val, ⟨(x 2).val, (x 3).val⟩⟩⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, a0, a1, a2, a3, m01, m12, m23⟩ := mem_filter.mp hx
    simp only [T, mem_sigma, mem_Icc]
    exact ⟨⟨Nat.zero_le _, a0⟩, ⟨Fin.le_iff_val_le_val.mp m01, a1⟩,
      ⟨Fin.le_iff_val_le_val.mp m12, a2⟩, ⟨Fin.le_iff_val_le_val.mp m23, a3⟩⟩
  · intro x₁ _ x₂ _ hEq
    funext i
    fin_cases i
    · exact Fin.ext (congrArg Sigma.fst hEq)
    · exact Fin.ext (by
        have h1 := eq_of_heq (Sigma.ext_iff.mp hEq).2
        exact congrArg Sigma.fst h1)
    · exact Fin.ext (by
        have h1 := eq_of_heq (Sigma.ext_iff.mp hEq).2
        have h2 := eq_of_heq (Sigma.ext_iff.mp h1).2
        exact congrArg Sigma.fst h2)
    · exact Fin.ext (by
        have h1 := eq_of_heq (Sigma.ext_iff.mp hEq).2
        have h2 := eq_of_heq (Sigma.ext_iff.mp h1).2
        exact eq_of_heq (Sigma.ext_iff.mp h2).2)
  · rintro ⟨x0, ⟨x1, ⟨x2, x3⟩⟩⟩ ht
    simp only [T, mem_sigma, mem_Icc] at ht
    let x : Fin 4 → Fin (q + 1) := fun i => match i with
      | 0 => ⟨x0, by omega⟩
      | 1 => ⟨x1, by omega⟩
      | 2 => ⟨x2, by omega⟩
      | 3 => ⟨x3, by omega⟩
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ht.1.2, ht.2.1.2, ht.2.2.1.2, ht.2.2.2.2,
      Fin.le_iff_val_le_val.mpr ht.2.1.1, Fin.le_iff_val_le_val.mpr ht.2.2.1.1,
      Fin.le_iff_val_le_val.mpr ht.2.2.2.1⟩, rfl⟩

private lemma sum_mono3_eq {q : ℕ} (l0 u0 l1 u1 l2 u2 : ℕ)
    (h0 : u0 ≤ q) (h1 : u1 ≤ q) (h2 : u2 ≤ q) :
    ((univ : Finset (Fin 3 → Fin (q + 1))).filter fun x =>
      l0 ≤ (x 0).val ∧ (x 0).val ≤ u0 ∧
      l1 ≤ (x 1).val ∧ (x 1).val ≤ u1 ∧
      l2 ≤ (x 2).val ∧ (x 2).val ≤ u2 ∧
      x 0 ≤ x 1 ∧ x 1 ≤ x 2).card = mono3 l0 u0 l1 u1 l2 u2 := by
  classical
  unfold mono3
  simp only [sumIcc_eq_sum_Icc]
  let T := (Icc l0 u0).sigma fun x0 =>
    (Icc (max x0 l1) u1).sigma fun x1 => Icc (max x1 l2) u2
  have hT_card : T.card = ∑ x0 ∈ Icc l0 u0, ∑ x1 ∈ Icc (max x0 l1) u1,
      if max x1 l2 ≤ u2 then u2 + 1 - max x1 l2 else 0 := by
    simp only [T, card_sigma, Nat.card_Icc]
    refine sum_congr rfl fun x0 _ => sum_congr rfl fun x1 _ => ?_
    split_ifs with h <;> omega
  rw [← hT_card]
  refine card_bij (fun x _ => ⟨(x 0).val, ⟨(x 1).val, (x 2).val⟩⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, a0, b0, a1, b1, a2, b2, m01, m12⟩ := mem_filter.mp hx
    simp only [T, mem_sigma, mem_Icc, max_le_iff]
    exact ⟨⟨a0, b0⟩, ⟨⟨Fin.le_iff_val_le_val.mp m01, a1⟩, b1⟩,
      ⟨⟨Fin.le_iff_val_le_val.mp m12, a2⟩, b2⟩⟩
  · intro x₁ _ x₂ _ hEq
    funext i
    fin_cases i
    · exact Fin.ext (congrArg Sigma.fst hEq)
    · exact Fin.ext (congrArg Sigma.fst (eq_of_heq (Sigma.ext_iff.mp hEq).2))
    · exact Fin.ext (eq_of_heq (Sigma.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp hEq).2)).2)
  · rintro ⟨x0, ⟨x1, x2⟩⟩ ht
    simp only [T, mem_sigma, mem_Icc, max_le_iff] at ht
    let x : Fin 3 → Fin (q + 1) := fun i => match i with
      | 0 => ⟨x0, by omega⟩
      | 1 => ⟨x1, by omega⟩
      | 2 => ⟨x2, by omega⟩
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ht.1.1, ht.1.2, ht.2.1.1.2, ht.2.1.2,
      ht.2.2.1.2, ht.2.2.2, Fin.le_iff_val_le_val.mpr ht.2.1.1.1,
      Fin.le_iff_val_le_val.mpr ht.2.2.1.1⟩, rfl⟩

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma perms4_nodup : perms4.Nodup := by decide
private lemma perms3_nodup : perms3.Nodup := by decide

private lemma perm4_tuple_mem (p : Equiv.Perm (Fin 4)) :
    (p 0, p 1, p 2, p 3) ∈ perms4 := by
  revert p; decide

private lemma perm3_tuple_mem (p : Equiv.Perm (Fin 3)) :
    (p 0, p 1, p 2) ∈ perms3 := by
  revert p; decide

private lemma pos4_eq (p : Equiv.Perm (Fin 4)) (t : Fin 4) :
    pos4 (p 0, p 1, p 2, p 3) t = (p.symm t).val := by
  revert p t; decide

private lemma pos3_eq (p : Equiv.Perm (Fin 3)) (t : Fin 3) :
    pos3 (p 0, p 1, p 2) t = (p.symm t).val := by
  revert p t; decide

private lemma sum_perm4_eq_eval4 (b : Fin 4 → ℕ) (w : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℕ) :
    ∑ p : Equiv.Perm (Fin 4),
      w (p 0, p 1, p 2, p 3) * mono4 (b (p 0)) (b (p 1)) (b (p 2)) (b (p 3)) =
    eval4 b w := by
  classical
  unfold eval4
  rw [foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ perms4_nodup]
  refine sum_bij (fun p _ => (p 0, p 1, p 2, p 3))
    (fun p _ => List.mem_toFinset.mpr (perm4_tuple_mem p)) ?_ ?_ (fun _ _ => rfl)
  · intro p₁ _ p₂ _ hEq
    apply Equiv.ext; intro i
    fin_cases i
    · exact congrArg Prod.fst hEq
    · exact congrArg (fun x => x.2.1) hEq
    · exact congrArg (fun x => x.2.2.1) hEq
    · exact congrArg (fun x => x.2.2.2) hEq
  · intro q hq
    have hcard : (univ : Finset (Equiv.Perm (Fin 4))).card = perms4.toFinset.card := by
      rw [List.toFinset_card_of_nodup perms4_nodup]
      decide
    have hsub : univ.image (fun p : Equiv.Perm (Fin 4) => (p 0, p 1, p 2, p 3)) = perms4.toFinset := by
      apply eq_of_subset_of_card_le
      · intro x hx; obtain ⟨p, _, rfl⟩ := mem_image.mp hx
        exact List.mem_toFinset.mpr (perm4_tuple_mem p)
      · rw [card_image_of_injective]
        · exact hcard.ge
        · intro p₁ p₂ hEq; apply Equiv.ext; intro i; fin_cases i
          · exact congrArg Prod.fst hEq
          · exact congrArg (fun x => x.2.1) hEq
          · exact congrArg (fun x => x.2.2.1) hEq
          · exact congrArg (fun x => x.2.2.2) hEq
    rw [← hsub] at hq
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq
    exact ⟨p, mem_univ _, rfl⟩

private lemma sum_perm3_eq_eval3 (b : Fin 3 → ℕ) (k : ℕ) (w : Fin 3 × Fin 3 × Fin 3 → ℕ) :
    ∑ p : Equiv.Perm (Fin 3),
      w (p 0, p 1, p 2) *
        mono3 (if p 0 = 2 then k else 0) (b (p 0))
              (if p 1 = 2 then k else 0) (b (p 1))
              (if p 2 = 2 then k else 0) (b (p 2)) =
    eval3 b k w := by
  classical
  unfold eval3
  rw [foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ perms3_nodup]
  refine sum_bij (fun p _ => (p 0, p 1, p 2))
    (fun p _ => List.mem_toFinset.mpr (perm3_tuple_mem p)) ?_ ?_ (fun _ _ => rfl)
  · intro p₁ _ p₂ _ hEq
    apply Equiv.ext; intro i
    fin_cases i
    · exact congrArg Prod.fst hEq
    · exact congrArg (fun x => x.2.1) hEq
    · exact congrArg (fun x => x.2.2) hEq
  · intro q hq
    have hcard : (univ : Finset (Equiv.Perm (Fin 3))).card = perms3.toFinset.card := by
      rw [List.toFinset_card_of_nodup perms3_nodup]
      decide
    have hsub : univ.image (fun p : Equiv.Perm (Fin 3) => (p 0, p 1, p 2)) = perms3.toFinset := by
      apply eq_of_subset_of_card_le
      · intro x hx; obtain ⟨p, _, rfl⟩ := mem_image.mp hx
        exact List.mem_toFinset.mpr (perm3_tuple_mem p)
      · rw [card_image_of_injective]
        · exact hcard.ge
        · intro p₁ p₂ hEq; apply Equiv.ext; intro i; fin_cases i
          · exact congrArg Prod.fst hEq
          · exact congrArg (fun x => x.2.1) hEq
          · exact congrArg (fun x => x.2.2) hEq
    rw [← hsub] at hq
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq
    exact ⟨p, mem_univ _, rfl⟩

private lemma sum_insFinset4_eq {q : ℕ} (b : Fin 4 → ℕ) (hb : ∀ t, b t ≤ q)
    (w : Equiv.Perm (Fin 4) → ℕ) (w' : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℕ)
    (hw : ∀ p, w p = w' (p 0, p 1, p 2, p 3)) :
    (∑ x ∈ insFinset q b, w x.2) = eval4 b w' := by
  classical
  rw [← sum_perm4_eq_eval4]
  unfold insFinset
  rw [sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun p _ => ?_
  have hrew : (∑ gs : Fin 4 → Fin (q + 1),
      if ((∀ t, (gs t).val ≤ b t) ∧ ∀ i j : Fin 4, i ≤ j → gs (p i) ≤ gs (p j)) then w p else 0) =
    (univ.filter fun gs : Fin 4 → Fin (q + 1) =>
      (∀ t, (gs t).val ≤ b t) ∧ ∀ i j : Fin 4, i ≤ j → gs (p i) ≤ gs (p j)).card * w p := by
    rw [← smul_eq_mul, ← sum_const, sum_filter]
  rw [hrew, mul_comm, hw p]
  congr 1
  rw [← sum_mono4_eq (b (p 0)) (b (p 1)) (b (p 2)) (b (p 3)) (hb _) (hb _) (hb _) (hb _)]
  refine card_bij (fun gs _ => gs ∘ p) ?_ ?_ ?_
  · intro gs hgs
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hgs
    exact mem_filter.mpr ⟨mem_univ _, h1 _, h1 _, h1 _, h1 _,
      h2 0 1 (by decide), h2 1 2 (by decide), h2 2 3 (by decide)⟩
  · intro gs₁ _ gs₂ _ hEq
    funext t
    have := congrFun hEq (p.symm t)
    simpa using this
  · intro y hy
    obtain ⟨_, a0, a1, a2, a3, m01, m12, m23⟩ := mem_filter.mp hy
    refine ⟨y ∘ p.symm, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by ext i; simp⟩
    · intro t
      match h : p.symm t with
      | 0 => simpa [h, show t = p 0 from by rw [← h]; simp] using a0
      | 1 => simpa [h, show t = p 1 from by rw [← h]; simp] using a1
      | 2 => simpa [h, show t = p 2 from by rw [← h]; simp] using a2
      | 3 => simpa [h, show t = p 3 from by rw [← h]; simp] using a3
    · intro i j hij
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      fin_cases i <;> fin_cases j <;> simp_all
      · exact m01.trans m12
      · exact (m01.trans m12).trans m23
      · exact m12.trans m23

private lemma sum_insFinset3_eq {q : ℕ} (b : Fin 3 → ℕ) (hb : ∀ t, b t ≤ q) (k : ℕ)
    (w : Equiv.Perm (Fin 3) → ℕ) (w' : Fin 3 × Fin 3 × Fin 3 → ℕ)
    (hw : ∀ p, w p = w' (p 0, p 1, p 2)) :
    (∑ x ∈ insFinset q b, if k ≤ (x.1 2).val then w x.2 else 0) = eval3 b k w' := by
  classical
  rw [← sum_perm3_eq_eval3]
  unfold insFinset
  rw [sum_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun p _ => ?_
  have hrew : (∑ gs : Fin 3 → Fin (q + 1),
      if ((∀ t, (gs t).val ≤ b t) ∧ ∀ i j : Fin 3, i ≤ j → gs (p i) ≤ gs (p j)) then
        (if k ≤ (gs 2).val then w p else 0)
      else 0) =
    (univ.filter fun gs : Fin 3 → Fin (q + 1) =>
      (∀ t, (gs t).val ≤ b t) ∧ (∀ i j : Fin 3, i ≤ j → gs (p i) ≤ gs (p j)) ∧
      k ≤ (gs 2).val).card * w p := by
    rw [← smul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun gs _ => ?_
    split_ifs <;> tauto
  rw [hrew, mul_comm, hw p]
  congr 1
  rw [← sum_mono3_eq (if p 0 = 2 then k else 0) (b (p 0))
    (if p 1 = 2 then k else 0) (b (p 1)) (if p 2 = 2 then k else 0) (b (p 2))
    (hb _) (hb _) (hb _)]
  refine card_bij (fun gs _ => gs ∘ p) ?_ ?_ ?_
  · intro gs hgs
    obtain ⟨_, h1, h2, hk⟩ := mem_filter.mp hgs
    refine mem_filter.mpr ⟨mem_univ _, ?_, h1 _, ?_, h1 _, ?_, h1 _,
      h2 0 1 (by decide), h2 1 2 (by decide)⟩
    · split_ifs with h
      · simp only [Function.comp_apply, h]; exact hk
      · exact Nat.zero_le _
    · split_ifs with h
      · simp only [Function.comp_apply, h]; exact hk
      · exact Nat.zero_le _
    · split_ifs with h
      · simp only [Function.comp_apply, h]; exact hk
      · exact Nat.zero_le _
  · intro gs₁ _ gs₂ _ hEq
    funext t
    have := congrFun hEq (p.symm t)
    simpa using this
  · intro y hy
    obtain ⟨_, l0, u0, l1, u1, l2, u2, m01, m12⟩ := mem_filter.mp hy
    refine ⟨y ∘ p.symm, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, by ext i; simp⟩
    · intro t
      match h : p.symm t with
      | 0 => simpa [h, show t = p 0 from by rw [← h]; simp] using u0
      | 1 => simpa [h, show t = p 1 from by rw [← h]; simp] using u1
      | 2 => simpa [h, show t = p 2 from by rw [← h]; simp] using u2
    · intro i j hij
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      fin_cases i <;> fin_cases j <;> simp_all
      exact m01.trans m12
    · match h : p.symm 2 with
      | 0 =>
        have hp0 : p 0 = 2 := (Equiv.eq_symm_apply p).mp h.symm
        simpa [hp0, h] using l0
      | 1 =>
        have hp1 : p 1 = 2 := (Equiv.eq_symm_apply p).mp h.symm
        simpa [hp1, h] using l1
      | 2 =>
        have hp2 : p 2 = 2 := (Equiv.eq_symm_apply p).mp h.symm
        simpa [hp2, h] using l2

private lemma vec3_gapBound (m : Fin 3 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m) :
    gapBound m g = vec3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) := by
  funext t; fin_cases t <;> rfl

private lemma vec4_gapBound (m : Fin 4 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m) :
    gapBound m g = vec4 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) (gapBound m g 3) := by
  funext t; fin_cases t <;> rfl

private lemma linExt_card_eq_sum_tot4 (m : Fin 4 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t) :
    (linExt P).card = ∑ g ∈ linExt (Rest m), tot4 (gapBound m g) := by
  classical
  have h := sum_linExt_eq_sigma_ins m hm (fun _ => 1)
  rw [sum_const, smul_eq_mul, mul_one] at h
  rw [h]
  refine sum_congr rfl fun g _ => ?_
  have hrew : (∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if hx : ∀ i j : Fin 4, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then 1 else 0) =
    ∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g), (1 : ℕ) := by
    refine sum_congr rfl fun x hx => ?_
    rw [dif_pos (mem_filter.mp hx).2.2]
  rw [hrew]
  exact sum_insFinset4_eq (gapBound m g) (gapBound_le_q m g) (fun _ => 1) (fun _ => 1) (fun _ => rfl)

private lemma ltCnt_m4_eq (m : Fin 4 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t) (t₁ t₂ : Fin 4) :
    ltCnt (m t₁) (m t₂) =
      ∑ g ∈ linExt (Rest m),
        eval4 (gapBound m g) (fun p => if pos4 p t₁ < pos4 p t₂ then 1 else 0) := by
  unfold ltCnt
  rw [Finset.card_filter]
  have h := sum_linExt_eq_sigma_ins m hm (fun e => if e.symm (m t₁) < e.symm (m t₂) then 1 else 0)
  rw [h]
  refine sum_congr rfl fun g _ => ?_
  have hrew : (∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if hx : ∀ i j : Fin 4, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then
        if (mergeExt m g x.1 x.2 hx).symm (m t₁) < (mergeExt m g x.1 x.2 hx).symm (m t₂) then 1 else 0
      else 0) =
    ∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if x.2.symm t₁ < x.2.symm t₂ then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    have hmo := (mem_filter.mp hx).2.2
    simp [dif_pos hmo, mergeExt_lt_m_iff]
  rw [hrew]
  refine sum_insFinset4_eq (gapBound m g) (gapBound_le_q m g)
    (fun p => if p.symm t₁ < p.symm t₂ then 1 else 0)
    (fun p => if pos4 p t₁ < pos4 p t₂ then 1 else 0) fun p => ?_
  by_cases hlt : p.symm t₁ < p.symm t₂
  · rw [if_pos hlt, if_pos (by simpa only [pos4_eq, ← Fin.lt_def] using hlt)]
  · rw [if_neg hlt, if_neg (by simpa only [pos4_eq, ← Fin.lt_def] using hlt)]

private lemma linExt_card_eq_sum_tot3 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t) :
    (linExt P).card = ∑ g ∈ linExt (Rest m), tot3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) := by
  classical
  have h := sum_linExt_eq_sigma_ins m hm (fun _ => 1)
  rw [sum_const, smul_eq_mul, mul_one] at h
  rw [h]
  refine sum_congr rfl fun g _ => ?_
  have hrew : (∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if hx : ∀ i j : Fin 3, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then 1 else 0) =
    ∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if 0 ≤ (x.1 2).val then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    simp [dif_pos (mem_filter.mp hx).2.2]
  rw [hrew, tot3, ← vec3_gapBound m g]
  exact sum_insFinset3_eq (gapBound m g) (gapBound_le_q m g) 0 (fun _ => 1) (fun _ => 1) (fun _ => rfl)

private lemma ltCnt_m3_eq (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t) (t₁ t₂ : Fin 3) :
    ltCnt (m t₁) (m t₂) =
      ∑ g ∈ linExt (Rest m),
        eval3 (gapBound m g) 0 (fun p => if pos3 p t₁ < pos3 p t₂ then 1 else 0) := by
  unfold ltCnt
  rw [Finset.card_filter]
  have h := sum_linExt_eq_sigma_ins m hm (fun e => if e.symm (m t₁) < e.symm (m t₂) then 1 else 0)
  rw [h]
  refine sum_congr rfl fun g _ => ?_
  have hrew : (∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if hx : ∀ i j : Fin 3, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then
        if (mergeExt m g x.1 x.2 hx).symm (m t₁) < (mergeExt m g x.1 x.2 hx).symm (m t₂) then 1 else 0
      else 0) =
    ∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if 0 ≤ (x.1 2).val then (if x.2.symm t₁ < x.2.symm t₂ then 1 else 0) else 0 := by
    refine sum_congr rfl fun x hx => ?_
    have hmo := (mem_filter.mp hx).2.2
    simp [dif_pos hmo, mergeExt_lt_m_iff]
  rw [hrew]
  refine sum_insFinset3_eq (gapBound m g) (gapBound_le_q m g) 0
    (fun p => if p.symm t₁ < p.symm t₂ then 1 else 0)
    (fun p => if pos3 p t₁ < pos3 p t₂ then 1 else 0) fun p => ?_
  by_cases hlt : p.symm t₁ < p.symm t₂
  · rw [if_pos hlt, if_pos (by simpa only [pos3_eq, ← Fin.lt_def] using hlt)]
  · rw [if_neg hlt, if_neg (by simpa only [pos3_eq, ← Fin.lt_def] using hlt)]

private lemma ltCnt_rest_m2_eq (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t) (u : Rest m) :
    ltCnt u.val (m 2) =
      ∑ g ∈ linExt (Rest m),
        if (g.symm u).val < gapBound m g 2 then
          g3ge ((g.symm u).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)
        else 0 := by
  unfold ltCnt
  rw [Finset.card_filter]
  have h := sum_linExt_eq_sigma_ins m hm (fun e => if e.symm u.val < e.symm (m 2) then 1 else 0)
  rw [h]
  refine sum_congr rfl fun g _ => ?_
  have hrew : (∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if hx : ∀ i j : Fin 3, i ≤ j → x.1 (x.2 i) ≤ x.1 (x.2 j) then
        if (mergeExt m g x.1 x.2 hx).symm u.val < (mergeExt m g x.1 x.2 hx).symm (m 2) then 1 else 0
      else 0) =
    ∑ x ∈ insFinset (Fintype.card (Rest m)) (gapBound m g),
      if (g.symm u).val + 1 ≤ (x.1 2).val then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    have hmo := (mem_filter.mp hx).2.2
    rw [dif_pos hmo]
    have hu : (g (g.symm u)).val = u.val := by simp
    simp only [← hu, mergeExt_rest_lt_m_iff, Nat.succ_le_iff]
  rw [hrew]
  split_ifs with hlt
  · rw [g3ge, ← vec3_gapBound m g]
    exact sum_insFinset3_eq (gapBound m g) (gapBound_le_q m g) ((g.symm u).val + 1)
      (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  · apply sum_eq_zero
    intro x hx
    have hbd := (mem_filter.mp hx).2.1 2
    rw [if_neg (by omega)]

end Insertion

/- ### Section 4: Prefix-shuffle involutions for Subcases 2B-ii and 2C -/

private def movePermFin (q c : ℕ) (hc : c ≤ q) (oldIdx newIdx : Fin c) : Equiv.Perm (Fin q) :=
  let f : Fin q → Fin q := fun k =>
    if hk : k.val < c then
      if k.val = newIdx.val then ⟨oldIdx.val, lt_of_lt_of_le oldIdx.isLt hc⟩
      else if newIdx.val ≤ oldIdx.val then
        if newIdx.val < k.val ∧ k.val ≤ oldIdx.val then ⟨k.val - 1, by omega⟩ else k
      else
        if h : oldIdx.val ≤ k.val ∧ k.val < newIdx.val then ⟨k.val + 1, by have := newIdx.isLt; omega⟩ else k
    else k
  let g : Fin q → Fin q := fun k =>
    if hk : k.val < c then
      if k.val = oldIdx.val then ⟨newIdx.val, lt_of_lt_of_le newIdx.isLt hc⟩
      else if oldIdx.val ≤ newIdx.val then
        if oldIdx.val < k.val ∧ k.val ≤ newIdx.val then ⟨k.val - 1, by omega⟩ else k
      else
        if h : newIdx.val ≤ k.val ∧ k.val < oldIdx.val then ⟨k.val + 1, by have := oldIdx.isLt; omega⟩ else k
    else k
  ⟨f, g,
   by
     intro k; dsimp only [f, g]
     have := oldIdx.isLt; have := newIdx.isLt; have := k.isLt
     by_cases hk : k.val < c
     · rw [dif_pos hk]
       split_ifs <;> apply Fin.ext <;> dsimp only at * <;> omega
     · rw [dif_neg hk, dif_neg hk],
   by
     intro k; dsimp only [f, g]
     have := oldIdx.isLt; have := newIdx.isLt; have := k.isLt
     by_cases hk : k.val < c
     · rw [dif_pos hk]
       split_ifs <;> apply Fin.ext <;> dsimp only at * <;> omega
     · rw [dif_neg hk, dif_neg hk]⟩

private lemma movePermFin_apply_new (q c : ℕ) (hc : c ≤ q) (oldIdx newIdx : Fin c) :
    movePermFin q c hc oldIdx newIdx ⟨newIdx.val, lt_of_lt_of_le newIdx.isLt hc⟩ =
      ⟨oldIdx.val, lt_of_lt_of_le oldIdx.isLt hc⟩ := by
  simp [movePermFin, newIdx.isLt]

private lemma movePermFin_apply_ge (q c : ℕ) (hc : c ≤ q) (oldIdx newIdx : Fin c)
    (k : Fin q) (hk : c ≤ k.val) :
    movePermFin q c hc oldIdx newIdx k = k := by
  simp [movePermFin, show ¬ k.val < c by omega]

private lemma movePermFin_lt_c (q c : ℕ) (hc : c ≤ q) (oldIdx newIdx : Fin c)
    (k : Fin q) (hk : k.val < c) :
    (movePermFin q c hc oldIdx newIdx k).val < c := by
  have := oldIdx.isLt; have := newIdx.isLt
  dsimp [movePermFin]
  rw [dif_pos hk]
  split_ifs <;> (try dsimp at *) <;> omega

private lemma movePermFin_strictMono_ne (q c : ℕ) (hc : c ≤ q) (oldIdx newIdx : Fin c)
    (i j : Fin q) (hi : i.val ≠ newIdx.val) (hj : j.val ≠ newIdx.val) (hij : i < j) :
    movePermFin q c hc oldIdx newIdx i < movePermFin q c hc oldIdx newIdx j := by
  have hijv := Fin.lt_def.mp hij
  have := oldIdx.isLt; have := newIdx.isLt
  apply Fin.lt_def.mpr
  dsimp [movePermFin]
  by_cases hic : i.val < c <;> by_cases hjc : j.val < c
  · rw [dif_pos hic, dif_pos hjc, if_neg hi, if_neg hj]
    split_ifs <;> (try dsimp at *) <;> omega
  · rw [dif_pos hic, dif_neg hjc, if_neg hi]
    split_ifs <;> (try dsimp at *) <;> omega
  · omega
  · rw [dif_neg hic, dif_neg hjc]; exact hijv

private lemma movePermFin_symm (q c : ℕ) (hc : c ≤ q) (oldIdx newIdx : Fin c) :
    (movePermFin q c hc oldIdx newIdx).symm = movePermFin q c hc newIdx oldIdx := rfl

private lemma movePermFin_trans_self (q c : ℕ) (hc : c ≤ q) (oldIdx newIdx : Fin c) :
    (movePermFin q c hc newIdx oldIdx).trans (movePermFin q c hc oldIdx newIdx) = Equiv.refl _ := by
  apply Equiv.ext
  intro k
  change movePermFin q c hc oldIdx newIdx ((movePermFin q c hc oldIdx newIdx).symm k) = k
  simp

private lemma card_compl_finset_eq {c : ℕ} (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card) :
    (univ \ S₁).card = (univ \ S₂).card := by
  rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), hcard]

private noncomputable def shufInner {c : ℕ}
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card) (i : Fin c) : Fin c :=
  if h : i ∈ S₂ then
    S₁.orderEmbOfFin rfl (Classical.choose (show ∃ k, S₂.orderEmbOfFin hcard.symm k = i from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact h))
  else
    (univ \ S₁).orderEmbOfFin rfl (Classical.choose (show ∃ k,
      (univ \ S₂).orderEmbOfFin (card_compl_finset_eq S₁ S₂ hcard).symm k = i from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, h⟩))

private lemma shufInner_in {c : ℕ} (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card)
    (i : Fin c) (hi : i ∈ S₂) :
    shufInner S₁ S₂ hcard i =
      S₁.orderEmbOfFin rfl (Classical.choose (show ∃ k, S₂.orderEmbOfFin hcard.symm k = i from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact hi)) := by
  unfold shufInner
  exact dif_pos hi

private lemma shufInner_out {c : ℕ} (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card)
    (i : Fin c) (hi : i ∉ S₂) :
    shufInner S₁ S₂ hcard i =
      (univ \ S₁).orderEmbOfFin rfl (Classical.choose (show ∃ k,
        (univ \ S₂).orderEmbOfFin (card_compl_finset_eq S₁ S₂ hcard).symm k = i from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hi⟩)) := by
  unfold shufInner
  exact dif_neg hi

private lemma shufInner_inj {c : ℕ} (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card) :
    Function.Injective (shufInner S₁ S₂ hcard) := by
  intro i j hEq
  by_cases hi : i ∈ S₂ <;> by_cases hj : j ∈ S₂
  · rw [shufInner_in S₁ S₂ hcard i hi, shufInner_in S₁ S₂ hcard j hj] at hEq
    have hk := (S₁.orderEmbOfFin rfl).injective hEq
    have h1 := Classical.choose_spec (show ∃ k, S₂.orderEmbOfFin hcard.symm k = i from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact hi)
    have h2 := Classical.choose_spec (show ∃ k, S₂.orderEmbOfFin hcard.symm k = j from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact hj)
    rw [← h1, ← h2, hk]
  · exfalso
    rw [shufInner_in S₁ S₂ hcard i hi, shufInner_out S₁ S₂ hcard j hj] at hEq
    have h1 := orderEmbOfFin_mem S₁ rfl (Classical.choose (show ∃ k, S₂.orderEmbOfFin hcard.symm k = i from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact hi))
    have h2 := orderEmbOfFin_mem (univ \ S₁) rfl (Classical.choose (show ∃ k,
      (univ \ S₂).orderEmbOfFin (card_compl_finset_eq S₁ S₂ hcard).symm k = j from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hj⟩))
    rw [hEq] at h1
    exact (mem_sdiff.mp h2).2 h1
  · exfalso
    rw [shufInner_out S₁ S₂ hcard i hi, shufInner_in S₁ S₂ hcard j hj] at hEq
    have h1 := orderEmbOfFin_mem S₁ rfl (Classical.choose (show ∃ k, S₂.orderEmbOfFin hcard.symm k = j from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact hj))
    have h2 := orderEmbOfFin_mem (univ \ S₁) rfl (Classical.choose (show ∃ k,
      (univ \ S₂).orderEmbOfFin (card_compl_finset_eq S₁ S₂ hcard).symm k = i from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hi⟩))
    rw [← hEq] at h1
    exact (mem_sdiff.mp h2).2 h1
  · rw [shufInner_out S₁ S₂ hcard i hi, shufInner_out S₁ S₂ hcard j hj] at hEq
    have hk := ((univ \ S₁).orderEmbOfFin rfl).injective hEq
    have h1 := Classical.choose_spec (show ∃ k,
      (univ \ S₂).orderEmbOfFin (card_compl_finset_eq S₁ S₂ hcard).symm k = i from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hi⟩)
    have h2 := Classical.choose_spec (show ∃ k,
      (univ \ S₂).orderEmbOfFin (card_compl_finset_eq S₁ S₂ hcard).symm k = j from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hj⟩)
    rw [← h1, ← h2, hk]

private noncomputable def shufPermFin (q c : ℕ) (hc : c ≤ q)
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card) : Equiv.Perm (Fin q) :=
  let pC : Equiv.Perm (Fin c) := Equiv.ofBijective (shufInner S₁ S₂ hcard)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨shufInner_inj S₁ S₂ hcard, rfl⟩)
  ⟨fun k =>
     if hk : k.val < c then
       ⟨(shufInner S₁ S₂ hcard ⟨k.val, hk⟩).val,
         lt_of_lt_of_le (shufInner S₁ S₂ hcard ⟨k.val, hk⟩).isLt hc⟩
     else k,
   fun k =>
     if hk : k.val < c then
       ⟨(pC.symm ⟨k.val, hk⟩).val, lt_of_lt_of_le (pC.symm ⟨k.val, hk⟩).isLt hc⟩
     else k,
   by
     intro k
     dsimp only
     by_cases hk : k.val < c
     · rw [dif_pos hk, dif_pos (shufInner S₁ S₂ hcard ⟨k.val, hk⟩).isLt]
       apply Fin.ext
       have hEq : (⟨(shufInner S₁ S₂ hcard ⟨k.val, hk⟩).val,
           (shufInner S₁ S₂ hcard ⟨k.val, hk⟩).isLt⟩ : Fin c) = pC ⟨k.val, hk⟩ := Fin.ext rfl
       rw [hEq, Equiv.symm_apply_apply]
     · rw [dif_neg hk, dif_neg hk],
   by
     intro k
     dsimp only
     by_cases hk : k.val < c
     · rw [dif_pos hk, dif_pos (pC.symm ⟨k.val, hk⟩).isLt]
       apply Fin.ext
       change (pC (pC.symm ⟨k.val, hk⟩)).val = k.val
       rw [Equiv.apply_symm_apply]
     · rw [dif_neg hk, dif_neg hk]⟩

private lemma shufPermFin_apply (q c : ℕ) (hc : c ≤ q)
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card) (k : Fin q) :
    shufPermFin q c hc S₁ S₂ hcard k =
      if hk : k.val < c then
        ⟨(shufInner S₁ S₂ hcard ⟨k.val, hk⟩).val,
          lt_of_lt_of_le (shufInner S₁ S₂ hcard ⟨k.val, hk⟩).isLt hc⟩
      else k := rfl

private lemma shufPermFin_apply_ge (q c : ℕ) (hc : c ≤ q)
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card)
    (k : Fin q) (hk : c ≤ k.val) :
    shufPermFin q c hc S₁ S₂ hcard k = k := by
  rw [shufPermFin_apply, dif_neg (by omega)]

private lemma shufPermFin_lt_c (q c : ℕ) (hc : c ≤ q)
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card)
    (k : Fin q) (hk : k.val < c) :
    (shufPermFin q c hc S₁ S₂ hcard k).val < c := by
  rw [shufPermFin_apply, dif_pos hk]
  dsimp only
  exact Fin.isLt _

private lemma shufPermFin_mem_iff (q c : ℕ) (hc : c ≤ q)
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card) (i : Fin c) :
    ⟨(shufPermFin q c hc S₁ S₂ hcard ⟨i.val, lt_of_lt_of_le i.isLt hc⟩).val,
      shufPermFin_lt_c q c hc S₁ S₂ hcard ⟨i.val, lt_of_lt_of_le i.isLt hc⟩ i.isLt⟩ ∈ S₁ ↔
      i ∈ S₂ := by
  have hval : (⟨(shufPermFin q c hc S₁ S₂ hcard ⟨i.val, lt_of_lt_of_le i.isLt hc⟩).val,
      shufPermFin_lt_c q c hc S₁ S₂ hcard ⟨i.val, lt_of_lt_of_le i.isLt hc⟩ i.isLt⟩ : Fin c) =
      shufInner S₁ S₂ hcard i := by
    apply Fin.ext
    dsimp only
    rw [shufPermFin_apply, dif_pos i.isLt]
  rw [hval]
  by_cases hi : i ∈ S₂
  · rw [shufInner_in S₁ S₂ hcard i hi]
    exact iff_of_true (orderEmbOfFin_mem S₁ rfl _) hi
  · rw [shufInner_out S₁ S₂ hcard i hi]
    exact iff_of_false (mem_sdiff.mp (orderEmbOfFin_mem (univ \ S₁) rfl _)).2 hi

private lemma shufPermFin_mono_in (q c : ℕ) (hc : c ≤ q)
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card)
    (i j : Fin c) (hi : i ∈ S₂) (hj : j ∈ S₂) (hij : i ≤ j) :
    shufPermFin q c hc S₁ S₂ hcard ⟨i.val, lt_of_lt_of_le i.isLt hc⟩ ≤
      shufPermFin q c hc S₁ S₂ hcard ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ := by
  apply Fin.le_iff_val_le_val.mpr
  rw [shufPermFin_apply, shufPermFin_apply, dif_pos i.isLt, dif_pos j.isLt]
  dsimp only
  rw [shufInner_in S₁ S₂ hcard i hi, shufInner_in S₁ S₂ hcard j hj]
  have h1 := Classical.choose_spec (show ∃ k, S₂.orderEmbOfFin hcard.symm k = i from by
    rw [← Set.mem_range, range_orderEmbOfFin]; exact hi)
  have h2 := Classical.choose_spec (show ∃ k, S₂.orderEmbOfFin hcard.symm k = j from by
    rw [← Set.mem_range, range_orderEmbOfFin]; exact hj)
  have hk : Classical.choose (show ∃ k, S₂.orderEmbOfFin hcard.symm k = i from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact hi) ≤
    Classical.choose (show ∃ k, S₂.orderEmbOfFin hcard.symm k = j from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact hj) := by
    rw [← (S₂.orderEmbOfFin hcard.symm).le_iff_le, h1, h2]
    exact hij
  exact Fin.le_iff_val_le_val.mp ((S₁.orderEmbOfFin rfl).monotone hk)

private lemma shufPermFin_mono_out (q c : ℕ) (hc : c ≤ q)
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card)
    (i j : Fin c) (hi : i ∉ S₂) (hj : j ∉ S₂) (hij : i ≤ j) :
    shufPermFin q c hc S₁ S₂ hcard ⟨i.val, lt_of_lt_of_le i.isLt hc⟩ ≤
      shufPermFin q c hc S₁ S₂ hcard ⟨j.val, lt_of_lt_of_le j.isLt hc⟩ := by
  apply Fin.le_iff_val_le_val.mpr
  rw [shufPermFin_apply, shufPermFin_apply, dif_pos i.isLt, dif_pos j.isLt]
  dsimp only
  rw [shufInner_out S₁ S₂ hcard i hi, shufInner_out S₁ S₂ hcard j hj]
  have hcomp := card_compl_finset_eq S₁ S₂ hcard
  have h1 := Classical.choose_spec (show ∃ k, (univ \ S₂).orderEmbOfFin hcomp.symm k = i from by
    rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hi⟩)
  have h2 := Classical.choose_spec (show ∃ k, (univ \ S₂).orderEmbOfFin hcomp.symm k = j from by
    rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hj⟩)
  have hk : Classical.choose (show ∃ k, (univ \ S₂).orderEmbOfFin hcomp.symm k = i from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hi⟩) ≤
    Classical.choose (show ∃ k, (univ \ S₂).orderEmbOfFin hcomp.symm k = j from by
      rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hj⟩) := by
    rw [← ((univ \ S₂).orderEmbOfFin hcomp.symm).le_iff_le, h1, h2]
    exact hij
  exact Fin.le_iff_val_le_val.mp (((univ \ S₁).orderEmbOfFin rfl).monotone hk)

private lemma shufPermFin_trans_inv (q c : ℕ) (hc : c ≤ q)
    (S₁ S₂ : Finset (Fin c)) (hcard : S₁.card = S₂.card) :
    (shufPermFin q c hc S₂ S₁ hcard.symm).trans (shufPermFin q c hc S₁ S₂ hcard) = Equiv.refl _ := by
  have hcomp := card_compl_finset_eq S₁ S₂ hcard
  apply Equiv.ext
  intro k
  by_cases hk : k.val < c
  · let i : Fin c := ⟨k.val, hk⟩
    have hi_eq : (⟨i.val, lt_of_lt_of_le i.isLt hc⟩ : Fin q) = k := Fin.ext rfl
    apply Fin.ext
    change (shufPermFin q c hc S₁ S₂ hcard (shufPermFin q c hc S₂ S₁ hcard.symm k)).val = k.val
    rw [← hi_eq]
    by_cases hi : i ∈ S₁
    · have h1 := Classical.choose_spec (show ∃ a, S₁.orderEmbOfFin hcard a = i from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact hi)
      set a := Classical.choose (show ∃ a, S₁.orderEmbOfFin hcard a = i from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact hi)
      have hj : S₂.orderEmbOfFin rfl a ∈ S₂ := orderEmbOfFin_mem S₂ rfl a
      have hstep1 : shufPermFin q c hc S₂ S₁ hcard.symm ⟨i.val, lt_of_lt_of_le i.isLt hc⟩ =
          ⟨(S₂.orderEmbOfFin rfl a).val, lt_of_lt_of_le (S₂.orderEmbOfFin rfl a).isLt hc⟩ := by
        apply Fin.ext
        rw [shufPermFin_apply, dif_pos i.isLt]
        dsimp only
        rw [shufInner_in S₂ S₁ hcard.symm i hi]
      rw [hstep1, shufPermFin_apply, dif_pos (S₂.orderEmbOfFin rfl a).isLt]
      dsimp only
      have hmem2 : (⟨(S₂.orderEmbOfFin rfl a).val, (S₂.orderEmbOfFin rfl a).isLt⟩ : Fin c) ∈ S₂ := by
        simpa only [Fin.eta] using hj
      rw [shufInner_in S₁ S₂ hcard _ hmem2]
      have h2 := Classical.choose_spec (show ∃ b, S₂.orderEmbOfFin hcard.symm b = S₂.orderEmbOfFin rfl a from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact hj)
      set b := Classical.choose (show ∃ b, S₂.orderEmbOfFin hcard.symm b = S₂.orderEmbOfFin rfl a from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact hj)
      have hab : b.val = a.val := by
        simpa using h2
      have hb_eq : S₁.orderEmbOfFin rfl b = S₁.orderEmbOfFin hcard a := by
        have hcast : b = a.cast hcard.symm := Fin.ext hab
        rw [hcast]
        simp
      exact congrArg Fin.val (hb_eq.trans h1)
    · have h1 := Classical.choose_spec (show ∃ a, (univ \ S₁).orderEmbOfFin hcomp a = i from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hi⟩)
      set a := Classical.choose (show ∃ a, (univ \ S₁).orderEmbOfFin hcomp a = i from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hi⟩)
      have hj : (univ \ S₂).orderEmbOfFin rfl a ∉ S₂ :=
        (mem_sdiff.mp (orderEmbOfFin_mem (univ \ S₂) rfl a)).2
      have hstep1 : shufPermFin q c hc S₂ S₁ hcard.symm ⟨i.val, lt_of_lt_of_le i.isLt hc⟩ =
          ⟨((univ \ S₂).orderEmbOfFin rfl a).val,
            lt_of_lt_of_le ((univ \ S₂).orderEmbOfFin rfl a).isLt hc⟩ := by
        apply Fin.ext
        rw [shufPermFin_apply, dif_pos i.isLt]
        dsimp only
        rw [shufInner_out S₂ S₁ hcard.symm i hi]
      rw [hstep1, shufPermFin_apply, dif_pos ((univ \ S₂).orderEmbOfFin rfl a).isLt]
      dsimp only
      have hmem2 : (⟨((univ \ S₂).orderEmbOfFin rfl a).val,
          ((univ \ S₂).orderEmbOfFin rfl a).isLt⟩ : Fin c) ∉ S₂ := by
        simpa only [Fin.eta] using hj
      rw [shufInner_out S₁ S₂ hcard _ hmem2]
      have h2 := Classical.choose_spec (show ∃ b, (univ \ S₂).orderEmbOfFin hcomp.symm b =
          (univ \ S₂).orderEmbOfFin rfl a from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hj⟩)
      set b := Classical.choose (show ∃ b, (univ \ S₂).orderEmbOfFin hcomp.symm b =
          (univ \ S₂).orderEmbOfFin rfl a from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact mem_sdiff.mpr ⟨mem_univ _, hj⟩)
      have hab : b.val = a.val := by
        simpa using h2
      have hb_eq : (univ \ S₁).orderEmbOfFin rfl b = (univ \ S₁).orderEmbOfFin hcomp a := by
        have hcast : b = a.cast hcomp.symm := Fin.ext hab
        rw [hcast]
        simp
      exact congrArg Fin.val (hb_eq.trans h1)
  · simp [shufPermFin_apply_ge q c hc _ _ _ k (by omega)]

-- Encoding bitmask for a Finset (Fin c)
private def finsetToMask {c : ℕ} (S : Finset (Fin c)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

private lemma maskHas_finsetToMask {c : ℕ} (S : Finset (Fin c)) (r : ℕ) (hr : r < c) :
    maskHas (finsetToMask S) r = decide (⟨r, hr⟩ ∈ S) := by
  classical
  unfold maskHas finsetToMask
  have hsplit : ∀ T : Finset (Fin c),
      (∑ i ∈ T, 2 ^ i.val) / 2 ^ r % 2 = if ⟨r, hr⟩ ∈ T then 1 else 0 := by
    intro T
    let Tlt := T.filter fun i : Fin c => i.val < r
    let Tgt := T.filter fun i : Fin c => r < i.val
    have hlow_sum : ∑ i ∈ Tlt, 2 ^ i.val < 2 ^ r := by
      calc ∑ i ∈ Tlt, 2 ^ i.val
          ≤ ∑ i ∈ range r, 2 ^ i := by
            have h1 : (∑ i ∈ Tlt, 2 ^ i.val) = ∑ j ∈ Tlt.image Fin.val, 2 ^ j := by
              rw [sum_image (fun _ _ _ _ h => Fin.ext h)]
            rw [h1]
            exact sum_le_sum_of_subset fun j hj => by
              obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
              exact mem_range.mpr (mem_filter.mp hi).2
        _ = 2 ^ r - 1 := by
            clear Tlt Tgt T hr
            induction r with
            | zero => simp
            | succ n ih =>
              rw [sum_range_succ, ih, pow_succ]
              have := Nat.pow_pos (a := 2) (n := n) (by decide)
              omega
        _ < 2 ^ r := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
    have hhi_dvd : 2 ^ (r + 1) ∣ ∑ i ∈ Tgt, 2 ^ i.val := by
      refine dvd_sum fun i hi => Nat.pow_dvd_pow 2 (by have := (mem_filter.mp hi).2; omega)
    obtain ⟨m, hm⟩ := hhi_dvd
    have hpart : ∑ i ∈ T, 2 ^ i.val =
        (∑ i ∈ Tlt, 2 ^ i.val) + (if ⟨r, hr⟩ ∈ T then 2 ^ r else 0) + ∑ i ∈ Tgt, 2 ^ i.val := by
      have hTeq : T = Tlt ∪ (T.filter fun i : Fin c => i.val = r) ∪ Tgt := by
        ext i; simp only [Tlt, Tgt, mem_union, mem_filter]
        constructor
        · intro hi; rcases lt_trichotomy i.val r with h | h | h
          · exact Or.inl (Or.inl ⟨hi, h⟩)
          · exact Or.inl (Or.inr ⟨hi, h⟩)
          · exact Or.inr ⟨hi, h⟩
        · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      have hd1 : Disjoint Tlt (T.filter fun i : Fin c => i.val = r) := by
        rw [disjoint_filter]; intro i _ h1 h2; omega
      have hd2 : Disjoint (Tlt ∪ T.filter fun i : Fin c => i.val = r) Tgt := by
        rw [disjoint_left]; intro i h1 h2
        have hgt := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h1a | h1b
        · have := (mem_filter.mp h1a).2; omega
        · have := (mem_filter.mp h1b).2; omega
      conv_lhs => rw [hTeq]
      rw [sum_union hd2, sum_union hd1]
      congr 2
      split_ifs with hmem
      · have : T.filter (fun i : Fin c => i.val = r) = {⟨r, hr⟩} := by
          ext i; simp only [mem_filter, mem_singleton]
          exact ⟨fun h => Fin.ext h.2, fun h => ⟨h ▸ hmem, congrArg Fin.val h⟩⟩
        rw [this, sum_singleton]
      · have : T.filter (fun i : Fin c => i.val = r) = ∅ := by
          ext i; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hi hEq; exact hmem ((Fin.ext hEq : i = ⟨r, hr⟩) ▸ hi)
        rw [this, sum_empty]
    rw [hpart, hm]
    have hpow : 2 ^ (r + 1) * m = 2 ^ r * (2 * m) := by rw [pow_succ]; ring
    rw [hpow]
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    split_ifs with hmem
    · have hEq : (∑ i ∈ Tlt, 2 ^ i.val) + 2 ^ r + 2 ^ r * (2 * m) =
          (∑ i ∈ Tlt, 2 ^ i.val) + 2 ^ r * (2 * m + 1) := by ring
      rw [hEq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow_sum, zero_add]
      omega
    · rw [add_zero, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow_sum, zero_add]
      omega
  rw [hsplit S]
  split_ifs with h <;> simp [h]

private lemma finsetToMask_lt {c : ℕ} (S : Finset (Fin c)) : finsetToMask S < 2 ^ c := by
  unfold finsetToMask
  calc ∑ i ∈ S, 2 ^ i.val
      ≤ ∑ i ∈ range c, 2 ^ i := by
        rw [← sum_image (f := fun j => 2 ^ j) (g := Fin.val) (fun _ _ _ _ h => Fin.ext h)]
        exact sum_le_sum_of_subset fun j hj => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hj
          exact mem_range.mpr i.isLt
    _ = 2 ^ c - 1 := by
        clear S
        induction c with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, ih, pow_succ]
          have := Nat.pow_pos (a := 2) (n := n) (by decide)
          omega
    _ < 2 ^ c := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)

private lemma maskWCount_finsetToMask {c : ℕ} (S : Finset (Fin c)) :
    maskWCount c (finsetToMask S) = S.card := by
  classical
  unfold maskWCount
  rw [natSum_eq_sum_range]
  have : ∑ r ∈ range c, (if maskHas (finsetToMask S) r then 1 else 0) =
      ∑ i : Fin c, (if i ∈ S then 1 else 0) := by
    refine sum_bij (fun r hr => ⟨r, mem_range.mp hr⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Fin.val h) (fun i _ => ⟨i.val, mem_range.mpr i.isLt, Fin.eta i _⟩) ?_
    intro r hr
    rw [maskHas_finsetToMask S r (mem_range.mp hr)]
    simp
  rw [this, ← Finset.card_filter, filter_mem_eq_inter, univ_inter]

private lemma finsetToMask_inj {c : ℕ} : Function.Injective (@finsetToMask c) := by
  intro S₁ S₂ hEq
  ext i
  have h1 := maskHas_finsetToMask S₁ i.val i.isLt
  have h2 := maskHas_finsetToMask S₂ i.val i.isLt
  rw [hEq] at h1
  have : decide (i ∈ S₁) = decide (i ∈ S₂) := by simpa only [Fin.eta] using h1.symm.trans h2
  exact decide_eq_decide.mp this

private lemma maskToFinset_surj {c : ℕ} (mask : ℕ) (hmask : mask < 2 ^ c) :
    finsetToMask (univ.filter fun i : Fin c => maskHas mask i.val = true) = mask := by
  let S := univ.filter fun i : Fin c => maskHas mask i.val = true
  have hbits : ∀ k : ℕ, (finsetToMask S / 2 ^ k) % 2 = (mask / 2 ^ k) % 2 := by
    intro k
    by_cases hk : k < c
    · have h1 := maskHas_finsetToMask S k hk
      unfold maskHas at h1
      have hmem : (⟨k, hk⟩ : Fin c) ∈ S ↔ (mask / 2 ^ k) % 2 = 1 := by
        simp [S, maskHas]
      by_cases hbit : (mask / 2 ^ k) % 2 = 1
      · have htrue : decide (⟨k, hk⟩ ∈ S) = true := decide_eq_true (hmem.mpr hbit)
        rw [htrue] at h1
        exact (decide_eq_true_eq.mp h1).trans hbit.symm
      · have h0 : (mask / 2 ^ k) % 2 = 0 := by omega
        have hfalse : decide (⟨k, hk⟩ ∈ S) = false := decide_eq_false (by rw [hmem]; omega)
        rw [hfalse] at h1
        have hne : (finsetToMask S / 2 ^ k) % 2 ≠ 1 := by
          intro hEq; rw [hEq] at h1; exact Bool.noConfusion h1
        omega
    · have h1 : finsetToMask S < 2 ^ k :=
        lt_of_lt_of_le (finsetToMask_lt S) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : mask < 2 ^ k :=
        lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
  -- Two natural numbers with identical binary digits are equal
  have hnat : ∀ a b : ℕ, (∀ k, (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2) → a = b := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro b hb
      by_cases ha : a = 0
      · subst ha
        by_contra hbnz
        have hbnz' : b ≠ 0 := fun h => hbnz h.symm
        let k := Nat.log 2 b
        have h1 := hb k
        have h2 : b / 2 ^ k = 1 := by
          have hlo : 2 ^ k ≤ b := Nat.pow_log_le_self 2 hbnz'
          have hhi : b < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) b
          rw [pow_succ] at hhi
          have hq1 : 1 ≤ b / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
          have hq2 : b / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)
          omega
        rw [Nat.zero_div, Nat.zero_mod, h2] at h1
        omega
      · have h0 := hb 0
        simp only [pow_zero, Nat.div_one] at h0
        have hdiv : a / 2 = b / 2 := by
          apply ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (b / 2)
          intro k
          have hk := hb (k + 1)
          rw [pow_succ', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at *
          simpa only [← Nat.div_div_eq_div_mul] using hk
        omega
  exact hnat _ _ hbits

/- ### Section 5: Proof of `H1` -/

private lemma case_ge4 {P : Type} [Fintype P] [PartialOrder P]
    (m : Fin 4 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hpref : ∀ i j : Fin 4, i < j → 2 * (linExt P).card < 3 * ltCnt (m i) (m j)) :
    False := by
  classical
  have h12 := hpref 0 1 (by decide)
  have h23 := hpref 1 2 (by decide)
  have h34 := hpref 2 3 (by decide)
  have htot := linExt_card_eq_sum_tot4 m hm
  have hc12 := ltCnt_m4_eq m hm 0 1
  have hc23 := ltCnt_m4_eq m hm 1 2
  have hc34 := ltCnt_m4_eq m hm 2 3
  have hsum_le : ltCnt (m 0) (m 1) + ltCnt (m 1) (m 2) + ltCnt (m 2) (m 3) ≤ 2 * (linExt P).card := by
    rw [hc12, hc23, hc34, htot, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have hb : ∀ t : Fin 4, gapBound m g t < 4 := fun t => by
      have h1 := gapBound_le_inc_card m hm g t
      have h2 := hthin t
      omega
    have hvec := vec4_gapBound m g
    rw [hvec]
    exact cert_ge4 ⟨gapBound m g 0, hb 0⟩ ⟨gapBound m g 1, hb 1⟩
      ⟨gapBound m g 2, hb 2⟩ ⟨gapBound m g 3, hb 3⟩
  omega


-- Global mask & firstBit specification helpers (independent of P, m)

private lemma maskLastR_spec (c mask : ℕ) (hc : c ≤ 4) :
    (0 < maskLastR c mask → maskLastR c mask ≤ c ∧ maskHas mask (maskLastR c mask - 1) = false) ∧
    (∀ r < c, maskHas mask r = false → r + 1 ≤ maskLastR c mask) := by
  have hmod : ∀ r < c, maskHas mask r = maskHas (mask % 16) r := by
    intro r hr
    unfold maskHas
    have hpow : 2 ^ r ∣ 16 := by
      have : r ≤ 3 := by omega
      interval_cases r <;> decide
    obtain ⟨k, hk⟩ := hpow
    have hdiv : mask / 2 ^ r % 2 = (mask % 16) / 2 ^ r % 2 := by
      have h16 := Nat.div_add_mod mask 16
      have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
      have hmul : mask = 2 ^ r * (k * (mask / 16)) + mask % 16 := by
        have : 16 * (mask / 16) = 2 ^ r * (k * (mask / 16)) := by rw [hk]; ring
        omega
      have hkeven : 2 ∣ k := by
        have : r ≤ 3 := by omega
        interval_cases r <;> omega
      conv_lhs => rw [hmul]
      rw [Nat.mul_add_div hpos]
      obtain ⟨k', rfl⟩ := hkeven
      have : 2 * k' * (mask / 16) = 2 * (k' * (mask / 16)) := by ring
      rw [this, Nat.mul_add_mod]
    rw [hdiv]
  -- Use hdec on mask % 16, noting maskLastR only inspects bits 0..c-1!
  have hlast_eq : maskLastR c mask = maskLastR c (mask % 16) := by
    have h0 : 0 < c → maskHas mask 0 = maskHas (mask % 16) 0 := hmod 0
    have h1 : 1 < c → maskHas mask 1 = maskHas (mask % 16) 1 := hmod 1
    have h2 : 2 < c → maskHas mask 2 = maskHas (mask % 16) 2 := hmod 2
    have h3 : 3 < c → maskHas mask 3 = maskHas (mask % 16) 3 := hmod 3
    interval_cases c <;> simp only [maskLastR] <;> simp_all
  rw [hlast_eq]
  have hd := cert_maskLastR ⟨c, by omega⟩ ⟨mask % 16, Nat.mod_lt _ (by decide)⟩
  dsimp only at hd
  refine ⟨fun hpos => ?_, fun r hr hbit => ?_⟩
  · obtain ⟨hle, hf⟩ := hd.1 hpos
    refine ⟨hle, ?_⟩
    rw [hmod _ (by omega)]
    exact hf
  · exact hd.2 ⟨r, by omega⟩ hr (by rw [← hmod r hr]; exact hbit)

private lemma maskFirstLastW_spec (c mask : ℕ) (hc : c ≤ 4) :
    (maskWCount c mask > 0 → 0 < maskFirstW c mask ∧ maskFirstW c mask ≤ c ∧
      maskHas mask (maskFirstW c mask - 1) = true ∧
      ∀ r < c, maskHas mask r = true → maskFirstW c mask ≤ r + 1) ∧
    (maskWCount c mask = 0 → maskFirstW c mask = 0) ∧
    (maskWCount c mask > 0 → 0 < maskLastW c mask ∧ maskLastW c mask ≤ c ∧
      maskHas mask (maskLastW c mask - 1) = true ∧
      ∀ r < c, maskHas mask r = true → r + 1 ≤ maskLastW c mask) := by
  have hmod : ∀ r < c, maskHas mask r = maskHas (mask % 16) r := by
    intro r hr
    unfold maskHas
    have hpow : 2 ^ r ∣ 16 := by
      have : r ≤ 3 := by omega
      interval_cases r <;> decide
    obtain ⟨k, hk⟩ := hpow
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hmul : mask = 2 ^ r * (k * (mask / 16)) + mask % 16 := by
      have h16 := Nat.div_add_mod mask 16
      have : 16 * (mask / 16) = 2 ^ r * (k * (mask / 16)) := by rw [hk]; ring
      omega
    have hkeven : 2 ∣ k := by
      have : r ≤ 3 := by omega
      interval_cases r <;> omega
    conv_lhs => rw [hmul]
    rw [Nat.mul_add_div hpos]
    obtain ⟨k', rfl⟩ := hkeven
    have : 2 * k' * (mask / 16) = 2 * (k' * (mask / 16)) := by ring
    rw [this, Nat.mul_add_mod]
  have hwc_eq : maskWCount c mask = maskWCount c (mask % 16) := by
    unfold maskWCount; rw [natSum_eq_sum_range, natSum_eq_sum_range]
    exact sum_congr rfl fun r hr => by rw [hmod r (mem_range.mp hr)]
  have hfw_eq : maskFirstW c mask = maskFirstW c (mask % 16) := by
    have h0 : 0 < c → maskHas mask 0 = maskHas (mask % 16) 0 := hmod 0
    have h1 : 1 < c → maskHas mask 1 = maskHas (mask % 16) 1 := hmod 1
    have h2 : 2 < c → maskHas mask 2 = maskHas (mask % 16) 2 := hmod 2
    have h3 : 3 < c → maskHas mask 3 = maskHas (mask % 16) 3 := hmod 3
    interval_cases c <;> simp only [maskFirstW] <;> simp_all
  have hlw_eq : maskLastW c mask = maskLastW c (mask % 16) := by
    have h0 : 0 < c → maskHas mask 0 = maskHas (mask % 16) 0 := hmod 0
    have h1 : 1 < c → maskHas mask 1 = maskHas (mask % 16) 1 := hmod 1
    have h2 : 2 < c → maskHas mask 2 = maskHas (mask % 16) 2 := hmod 2
    have h3 : 3 < c → maskHas mask 3 = maskHas (mask % 16) 3 := hmod 3
    interval_cases c <;> simp only [maskLastW] <;> simp_all
  rw [hwc_eq, hfw_eq, hlw_eq]
  have hd := cert_maskFirstLastW ⟨c, by omega⟩ ⟨mask % 16, Nat.mod_lt _ (by decide)⟩
  dsimp only at hd
  refine ⟨fun hpos => ?_, hd.2.1, fun hpos => ?_⟩
  · obtain ⟨a, b, d, e⟩ := hd.1 hpos
    exact ⟨a, b, by rw [hmod _ (by omega)]; exact d,
      fun r hr hbit => e ⟨r, by omega⟩ hr (by rw [← hmod r hr]; exact hbit)⟩
  · obtain ⟨a, b, d, e⟩ := hd.2.2 hpos
    exact ⟨a, b, by rw [hmod _ (by omega)]; exact d,
      fun r hr hbit => e ⟨r, by omega⟩ hr (by rw [← hmod r hr]; exact hbit)⟩

private lemma firstBit_spec {c : ℕ} (hc4 : c ≤ 4) (f : ℕ → Bool) (fb : ℕ) :
    (∀ i < c, f i = true → firstBit c f fb ≤ i) ∧
    (∀ k < c, f k = true → (∀ i < k, f i = false) → firstBit c f fb = k) ∧
    ((∀ i < c, f i = false) → firstBit c f fb = fb) := by
  interval_cases c <;> simp only [firstBit]
  · exact ⟨fun i hi => by omega, fun k hk => by omega, fun _ => trivial⟩
  · refine ⟨fun i hi h => ?_, fun k hk h1 _ => ?_, fun hall => ?_⟩
    · have : i = 0 := by omega
      subst this; rw [if_pos h]
    · have hk0 : k = 0 := by omega
      subst hk0; rw [if_pos h1]
    · rw [if_neg (by simpa using hall 0 (by omega))]
  · refine ⟨fun i hi h => ?_, fun k hk h1 h2 => ?_, fun hall => ?_⟩
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> split_ifs <;> simp_all
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [if_pos h1]
      · rw [if_neg (by simpa using h2 0 (by omega)), if_pos h1]
    · rw [if_neg (by simpa using hall 0 (by omega)), if_neg (by simpa using hall 1 (by omega))]
  · refine ⟨fun i hi h => ?_, fun k hk h1 h2 => ?_, fun hall => ?_⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> split_ifs <;> simp_all
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [if_pos h1]
      · rw [if_neg (by simpa using h2 0 (by omega)), if_pos h1]
      · rw [if_neg (by simpa using h2 0 (by omega)), if_neg (by simpa using h2 1 (by omega)), if_pos h1]
    · rw [if_neg (by simpa using hall 0 (by omega)), if_neg (by simpa using hall 1 (by omega)),
        if_neg (by simpa using hall 2 (by omega))]
  · refine ⟨fun i hi h => ?_, fun k hk h1 h2 => ?_, fun hall => ?_⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> split_ifs <;> simp_all
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [if_pos h1]
      · rw [if_neg (by simpa using h2 0 (by omega)), if_pos h1]
      · rw [if_neg (by simpa using h2 0 (by omega)), if_neg (by simpa using h2 1 (by omega)), if_pos h1]
      · rw [if_neg (by simpa using h2 0 (by omega)), if_neg (by simpa using h2 1 (by omega)),
          if_neg (by simpa using h2 2 (by omega)), if_pos h1]
    · rw [if_neg (by simpa using hall 0 (by omega)), if_neg (by simpa using hall 1 (by omega)),
        if_neg (by simpa using hall 2 (by omega)), if_neg (by simpa using hall 3 (by omega))]

section CaseEq3

private lemma orderEmbOfFin_cast_rfl {α : Type*} [LinearOrder α] (s : Finset α)
    {n : ℕ} (hn : s.card = n) (x : Fin n) :
    s.orderEmbOfFin rfl (x.cast hn.symm) = s.orderEmbOfFin hn x := by
  subst hn; rfl

variable {P : Type} [Fintype P] [PartialOrder P]

private noncomputable def U3Set (m : Fin 3 ↪ P) : Finset (Rest m) :=
  univ.filter fun u => ¬ m 2 ≤ u.val

private noncomputable def WSet (m : Fin 3 ↪ P) : Finset (Rest m) :=
  (U3Set m).filter fun u => ¬ m 1 ≤ u.val

private noncomputable def R3Set (m : Fin 3 ↪ P) : Finset (Rest m) :=
  (U3Set m).filter fun u => m 1 ≤ u.val

private noncomputable abbrev prefWSet (m : Fin 3 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m) :
    Finset (Fin (gapBound m g 2)) :=
  univ.filter fun i => g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩ ∈ WSet m

private noncomputable abbrev prefMask (m : Fin 3 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m) : ℕ :=
  finsetToMask (prefWSet m g)

private lemma eq3_hc12 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t) :
    ltCnt (m 0) (m 1) = ∑ g ∈ linExt (Rest m), c12_3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) := by
  rw [ltCnt_m3_eq m hm 0 1]
  refine sum_congr rfl fun g _ => ?_
  rw [c12_3, ← vec3_gapBound m g]

private lemma eq3_hc23 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t) :
    ltCnt (m 1) (m 2) = ∑ g ∈ linExt (Rest m), c23_3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) := by
  rw [ltCnt_m3_eq m hm 1 2]
  refine sum_congr rfl fun g _ => ?_
  rw [c23_3, ← vec3_gapBound m g]

private lemma eq3_hb4 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (t : Fin 3) :
    gapBound m g t < 5 := by
  have h1 := gapBound_le_inc_card m hm g t
  have h2 := hthin t
  omega

private lemma eq3_hmin0 (m : Fin 3 ↪ P)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m) :
    ∀ g ∈ linExt (Rest m), gapBound m g 0 = 0 ∨ gapBound m g 1 = 0 ∨ gapBound m g 2 = 0 := by
  let q := Fintype.card (Rest m)
  intro g hg
  by_cases hq : q = 0
  · left; have := gapBound_le_q m g 0; omega
  · let x0 : Rest m := g ⟨0, Nat.pos_of_ne_zero hq⟩
    have hnotmin : ∃ y : P, y < x0.val := by
      by_contra hall; push Not at hall
      exact x0.property (hm_all x0.val hall)
    obtain ⟨y, hy⟩ := hnotmin
    -- Pick a minimal element ≤ y
    obtain ⟨z, hz, hz_min⟩ := (Set.toFinite (Set.Iic y)).exists_minimal ⟨y, le_rfl⟩
    have hz_pmin : ∀ w : P, ¬ w < z := fun w hw =>
      hw.not_ge (hz_min (hw.le.trans hz) hw.le)
    obtain ⟨t, rfl⟩ := hm_all z hz_pmin
    have hmt_le : m t ≤ x0.val := le_trans hz hy.le
    have hgb0 : gapBound m g t = 0 := by
      have := ((le_gapBound_iff m g t (gapBound m g t)).mp le_rfl).2 ⟨0, Nat.pos_of_ne_zero hq⟩ hmt_le
      dsimp only at this
      omega
    fin_cases t
    · exact Or.inl hgb0
    · exact Or.inr (Or.inl hgb0)
    · exact Or.inr (Or.inr hgb0)

private lemma eq3_hu_lt_third
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6) :
    ∀ u : Rest m, 3 * ltCnt u.val (m 2) < (linExt P).card := by
  have htot := linExt_card_eq_sum_tot3 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  intro u
  have hle : 3 * ltCnt u.val (m 2) ≤ 2 * (linExt P).card := by
    rw [ltCnt_rest_m2_eq m hm u, htot, mul_sum, mul_sum]
    refine sum_le_sum fun g hg => ?_
    split_ifs with hlt
    · have hmono_g3 : g3ge ((g.symm u).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) ≤
          g3ge 1 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) := by
        have hk1 : ∀ k ≥ 1, ∀ a b c : Fin 5, g3ge k a b c ≤ g3ge 1 a b c := by
          intro k hk a b c
          by_cases hk5 : k < 5
          · exact cert_g3_mono ⟨k, hk5⟩ hk a b c
          · -- For k ≥ 5 and a,b,c < 5, g3ge k a b c = 0
            have h0 : g3ge k a b c = 0 := by
              have hzero : ∀ l0 u0 l1 u1 l2 u2, (u0 < l0 ∨ u1 < l1 ∨ u2 < l2) →
                  mono3 l0 u0 l1 u1 l2 u2 = 0 := by
                intro l0 u0 l1 u1 l2 u2 hor
                unfold mono3
                simp only [sumIcc_eq_sum_Icc]
                apply sum_eq_zero; intro x0 hx0
                rw [mem_Icc] at hx0
                apply sum_eq_zero; intro x1 hx1
                rw [mem_Icc, max_le_iff] at hx1
                rcases hor with h | h | h
                · omega
                · omega
                · rw [if_neg (by omega)]
              unfold g3ge eval3
              rw [foldl_add_eq_sum, zero_add]
              apply List.sum_eq_zero
              intro v hv
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
              simp only [one_mul]
              apply hzero
              have hp_has2 : p.1 = 2 ∨ p.2.1 = 2 ∨ p.2.2 = 2 := cert_perms3_has2 p hp
              have := a.isLt; have := b.isLt; have := c.isLt
              rcases hp_has2 with h | h | h
              · left; rw [h, if_pos rfl]; simp [vec3]; omega
              · right; left; rw [h, if_pos rfl]; simp [vec3]; omega
              · right; right; rw [h, if_pos rfl]; simp [vec3]; omega
            omega
        exact hk1 ((g.symm u).val + 1) (by omega)
          ⟨gapBound m g 0, hb4 g 0⟩ ⟨gapBound m g 1, hb4 g 1⟩ ⟨gapBound m g 2, hb4 g 2⟩
      have hcert := cert_g3_le_two_thirds
        ⟨gapBound m g 0, hb4 g 0⟩ ⟨gapBound m g 1, hb4 g 1⟩ ⟨gapBound m g 2, hb4 g 2⟩
        (hmin0 g hg)
      dsimp only at hcert
      omega
    · exact Nat.zero_le _
  rcases ltCnt_gap hno u.val (m 2) with hlt | hgt
  · exact hlt
  · omega

private lemma eq3_WR_disj (m : Fin 3 ↪ P) : Disjoint (WSet m) (R3Set m) := by
  unfold WSet R3Set; rw [disjoint_filter]; intro u _ h1 h2; exact h1 h2

private lemma eq3_WR_union (m : Fin 3 ↪ P) : WSet m ∪ R3Set m = U3Set m := by
  ext u; simp only [WSet, R3Set, mem_union, mem_filter]; tauto

private lemma eq3_U3_card_le (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6) :
    (U3Set m).card ≤ 4 := by
  have hsub : (U3Set m).image Subtype.val ∪ ({m 0, m 1} : Finset P) ⊆
      univ.filter fun y : P => ¬ m 2 ≤ y ∧ ¬ y ≤ m 2 := by
    intro y hy
    rcases mem_union.mp hy with h1 | h2
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
      have hnot1 := (mem_filter.mp hu).2
      have hnot2 : ¬ u.val ≤ m 2 := fun hle => by
        rcases eq_or_lt_of_le hle with hEq | hlt
        · exact u.property ⟨2, hEq.symm⟩
        · exact hm 2 u.val hlt
      exact mem_filter.mpr ⟨mem_univ _, hnot1, hnot2⟩
    · simp only [mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,
          fun h => by rcases eq_or_lt_of_le h with he | hl; exact absurd (m.injective he) (by decide); exact hm 0 _ hl,
          fun h => by rcases eq_or_lt_of_le h with he | hl; exact absurd (m.injective he) (by decide); exact hm 2 _ hl⟩
      · exact mem_filter.mpr ⟨mem_univ _,
          fun h => by rcases eq_or_lt_of_le h with he | hl; exact absurd (m.injective he) (by decide); exact hm 1 _ hl,
          fun h => by rcases eq_or_lt_of_le h with he | hl; exact absurd (m.injective he) (by decide); exact hm 2 _ hl⟩
  have hd : Disjoint ((U3Set m).image Subtype.val) ({m 0, m 1} : Finset P) := by
    rw [disjoint_left]
    intro y hy1 hy2
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy1
    simp only [mem_insert, mem_singleton] at hy2
    rcases hy2 with h | h
    · exact u.property ⟨0, h.symm⟩
    · exact u.property ⟨1, h.symm⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd, card_image_of_injective _ Subtype.val_injective,
    card_pair (fun h => absurd (m.injective h) (by decide))] at hc
  have h6 := hthin 2
  omega

private lemma eq3_prefix_U3 (m : Fin 3 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (j : Fin (Fintype.card (Rest m))) (hj : j.val < gapBound m g 2) : g j ∈ U3Set m :=
  mem_filter.mpr ⟨mem_univ _, not_le_of_lt_gapBound m g 2 j hj⟩

private lemma eq3_prefix_W (m : Fin 3 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (j : Fin (Fintype.card (Rest m))) (hj : j.val < min (gapBound m g 1) (gapBound m g 2)) :
    g j ∈ WSet m :=
  mem_filter.mpr ⟨eq3_prefix_U3 m g j (lt_of_lt_of_le hj (min_le_right _ _)),
    not_le_of_lt_gapBound m g 1 j (lt_of_lt_of_le hj (min_le_left _ _))⟩

private lemma eq3_gb2_le_U3 (m : Fin 3 ↪ P) : ∀ g, gapBound m g 2 ≤ (U3Set m).card := by
  let q := Fintype.card (Rest m)
  have hprefix_U3 := eq3_prefix_U3 m
  intro g
  have h1 : ((univ.filter fun j : Fin q => j.val < gapBound m g 2).image g) ⊆ (U3Set m) := by
    intro u hu; obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    exact hprefix_U3 g j (mem_filter.mp hj).2
  have h2 := card_le_card h1
  rw [card_image_of_injective _ g.injective] at h2
  have hle := gapBound_le_q m g 2
  have hc : (univ.filter fun j : Fin q => j.val < gapBound m g 2).card = gapBound m g 2 := by
    have : (univ.filter fun j : Fin q => j.val < gapBound m g 2).card = (range (gapBound m g 2)).card := by
      refine card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro a ha; rw [mem_range] at ha
        exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
    rw [this, card_range]
  omega

private lemma eq3_min_bc_le_W (m : Fin 3 ↪ P) : ∀ g, min (gapBound m g 1) (gapBound m g 2) ≤ (WSet m).card := by
  let q := Fintype.card (Rest m)
  have hprefix_W := eq3_prefix_W m
  intro g
  let k0 := min (gapBound m g 1) (gapBound m g 2)
  have hk0_le_q : k0 ≤ q := le_trans (min_le_right _ _) (gapBound_le_q m g 2)
  have h1 : ((univ.filter fun j : Fin q => j.val < k0).image g) ⊆ (WSet m) := by
    intro u hu; obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    exact hprefix_W g j (mem_filter.mp hj).2
  have h2 := card_le_card h1
  rw [card_image_of_injective _ g.injective] at h2
  have hc : (univ.filter fun j : Fin q => j.val < k0).card = k0 := by
    have : (univ.filter fun j : Fin q => j.val < k0).card = (range k0).card := by
      refine card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro a ha; rw [mem_range] at ha
        exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
    rw [this, card_range]
  omega

private lemma eq3_U3_in_prefix4 (m : Fin 3 ↪ P) (hU3_eq4 : (U3Set m).card = 4) :
    ∀ g, gapBound m g 2 = 4 → ∀ u ∈ U3Set m, (g.symm u).val < 4 := by
  let q := Fintype.card (Rest m)
  have hprefix_U3 := eq3_prefix_U3 m
  intro g hg4 u hu
  have hq4 : 4 ≤ q := hg4 ▸ gapBound_le_q m g 2
  let pref := (univ.filter fun j : Fin q => j.val < 4).image g
  have hsub : pref ⊆ (U3Set m) := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact hprefix_U3 g j (hg4.symm ▸ (mem_filter.mp hj).2)
  have hcard_pref : pref.card = 4 := by
    rw [card_image_of_injective _ g.injective]
    have : (univ.filter fun j : Fin q => j.val < 4).card = (range 4).card := by
      refine card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro a ha; rw [mem_range] at ha
        exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
    rw [this, card_range]
  have hEq : pref = (U3Set m) := eq_of_subset_of_card_le hsub (by omega)
  rw [← hEq] at hu
  obtain ⟨j, hj, hjEq⟩ := mem_image.mp hu
  have : g.symm u = j := by rw [← hjEq, Equiv.symm_apply_apply]
  rw [this]
  exact (mem_filter.mp hj).2

private lemma eq3_case_U3_le3 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h12 : 2 * (linExt P).card < 3 * ltCnt (m 0) (m 1))
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hU3_le3 : (U3Set m).card ≤ 3) : False := by
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc12 := eq3_hc12 m hm
  have hc23 := eq3_hc23 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hsum : 3 * ltCnt (m 0) (m 1) + 3 * ltCnt (m 1) (m 2) ≤ 4 * (linExt P).card := by
    rw [hc12, hc23, htot, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g hg => ?_
    have hc3 : gapBound m g 2 < 4 := by have := eq3_gb2_le_U3 m g; omega
    exact cert_c_le3_nat (hb4 g 0) (hb4 g 1) hc3 (hmin0 g hg)
  omega

private lemma eq3_case_k0 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h12 : 2 * (linExt P).card < 3 * ltCnt (m 0) (m 1))
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hW0 : (WSet m).card = 0) : False := by
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc12 := eq3_hc12 m hm
  have hc23 := eq3_hc23 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hsum : 3 * ltCnt (m 0) (m 1) + 3 * ltCnt (m 1) (m 2) ≤ 4 * (linExt P).card := by
    rw [hc12, hc23, htot, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g hg => ?_
    have hbc0 : gapBound m g 1 = 0 ∨ gapBound m g 2 = 0 := by
      have := eq3_min_bc_le_W m g; omega
    exact cert_k0_nat (hb4 g 0) (hb4 g 1) (hb4 g 2) (hmin0 g hg) hbc0
  omega

private lemma eq3_case_k1
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h12 : 2 * (linExt P).card < 3 * ltCnt (m 0) (m 1))
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hU3_eq4 : (U3Set m).card = 4) (hW1 : (WSet m).card = 1) : False := by
  let q := Fintype.card (Rest m)
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc12 := eq3_hc12 m hm
  have hc23 := eq3_hc23 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hu_lt_third := eq3_hu_lt_third hno m hm hm_all hthin
  have hprefix_W := eq3_prefix_W m
  have hmin_bc_le_W := eq3_min_bc_le_W m
  have hU3_in_prefix4 := eq3_U3_in_prefix4 m hU3_eq4
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp hW1
  have hw_mem : w ∈ (WSet m) := hw_eq.symm ▸ mem_singleton_self w
  have hw_U3 : w ∈ (U3Set m) := (mem_filter.mp hw_mem).1
  have hw_lt : 3 * ltCnt w.val (m 2) < (linExt P).card := hu_lt_third w
  have hsum : 3 * ltCnt (m 0) (m 1) + 2 * ltCnt (m 1) (m 2) ≤
      3 * (linExt P).card + ltCnt w.val (m 2) := by
    rw [hc12, hc23, htot, ltCnt_rest_m2_eq m hm w, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun g hg => ?_
    have hmin1 : min (gapBound m g 1) (gapBound m g 2) ≤ 1 := by have := hmin_bc_le_W g; omega
    have hcert := cert_k1_nat (hb4 g 0) (hb4 g 1) (hb4 g 2) (hmin0 g hg) hmin1
    -- Show the lower bound wh ≤ actual contribution of w!
    have hwh_le : (if 1 ≤ gapBound m g 1 ∧ 1 ≤ gapBound m g 2 then
          g3ge 1 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)
        else if gapBound m g 2 = 4 then
          g3ge 4 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)
        else 0) ≤
        if (g.symm w).val < gapBound m g 2 then
          g3ge ((g.symm w).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)
        else 0 := by
      split_ifs with h1 h2 h3
      · -- 1 ≤ b ∧ 1 ≤ c: g 0 ∈ (WSet m) = {w}, so g.symm w = 0!
        have hqpos : 0 < q := lt_of_lt_of_le (by omega) (gapBound_le_q m g 2)
        have hg0W : g ⟨0, hqpos⟩ ∈ (WSet m) := hprefix_W g ⟨0, hqpos⟩ (by simp; omega)
        rw [hw_eq, mem_singleton] at hg0W
        have hsym0 : (g.symm w).val = 0 := by rw [← hg0W, Equiv.symm_apply_apply]
        rw [hsym0]
      · exfalso
        have hqpos : 0 < q := lt_of_lt_of_le (by omega) (gapBound_le_q m g 2)
        have hg0W : g ⟨0, hqpos⟩ ∈ (WSet m) := hprefix_W g ⟨0, hqpos⟩ (by simp; omega)
        rw [hw_eq, mem_singleton] at hg0W
        have hsym0 : (g.symm w).val = 0 := by rw [← hg0W, Equiv.symm_apply_apply]
        omega
      · -- c = 4, and (g.symm w).val < 4!
        exact cert_g3_le4_nat (by omega) (hb4 g 0) (hb4 g 1) (hb4 g 2)
      · exfalso
        have := hU3_in_prefix4 g h3 w hw_U3
        omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    omega
  omega

private lemma eq3_mask_lt16 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m) : prefMask m g < 16 := by
  have h1 := finsetToMask_lt (prefWSet m g)
  have h2 : 2 ^ gapBound m g 2 ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by have := eq3_hb4 m hm hthin g 2; omega)
  dsimp only [prefMask]
  omega

private lemma eq3_mask_valid (m : Fin 3 ↪ P)
    (hW2 : (WSet m).card = 2) (hR3_card : (R3Set m).card = 2) :
    ∀ g, validPrefixMask (gapBound m g 1) (gapBound m g 2) (prefMask m g) = true := by
  have hWR_union := eq3_WR_union m
  have hprefix_U3 := eq3_prefix_U3 m
  have hprefix_W := eq3_prefix_W m
  intro g
  unfold validPrefixMask
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have hWcnt : maskWCount (gapBound m g 2) (prefMask m g) = (prefWSet m g).card :=
    maskWCount_finsetToMask (prefWSet m g)
  have hW_le2 : (prefWSet m g).card ≤ 2 := by
    calc (prefWSet m g).card ≤ (WSet m).card :=
          card_le_card_of_injOn (fun i : Fin (gapBound m g 2) =>
              g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩)
            (fun i hi => (mem_filter.mp hi).2)
            (fun i _ j _ hEq => by have h' := g.injective hEq; have hv := congrArg Fin.val h'; exact Fin.ext hv)
      _ = 2 := hW2
  have hR_le2 : gapBound m g 2 - (prefWSet m g).card ≤ 2 := by
    have hcomp_card : (univ \ prefWSet m g).card = gapBound m g 2 - (prefWSet m g).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [← hcomp_card]
    calc (univ \ prefWSet m g).card ≤ (R3Set m).card := by
          refine card_le_card_of_injOn (fun i : Fin (gapBound m g 2) =>
              g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩) ?_
            (fun i _ j _ hEq => by have h' := g.injective hEq; have hv := congrArg Fin.val h'; exact Fin.ext hv)
          intro i hi
          have hnotW : g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩ ∉ (WSet m) := by
            have := (mem_sdiff.mp hi).2
            simpa [prefWSet] using this
          have hU : g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩ ∈ (U3Set m) :=
            hprefix_U3 g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩ i.isLt
          rw [← hWR_union] at hU
          exact (mem_union.mp hU).resolve_left hnotW
      _ = 2 := hR3_card
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · omega
  · unfold maskRCount; omega
  · intro r hr
    have hrc : r < gapBound m g 2 := lt_of_lt_of_le hr (min_le_right _ _)
    rw [maskHas_finsetToMask (prefWSet m g) r hrc]
    simp only [decide_eq_true_eq, prefWSet, mem_filter, mem_univ, true_and]
    exact hprefix_W g ⟨r, lt_of_lt_of_le hrc (gapBound_le_q m g 2)⟩ hr
  · split_ifs with hlt
    · rw [maskHas_finsetToMask (prefWSet m g) (gapBound m g 1) hlt]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, prefWSet, mem_filter, mem_univ, true_and]
      intro hmemW
      have hle1 := gapBound_lt_q_spec m g 1 (lt_of_lt_of_le hlt (gapBound_le_q m g 2))
      exact (mem_filter.mp hmemW).2 hle1
    · rfl

private lemma eq3_maskSW_eq (m : Fin 3 ↪ P) {w1 w2 : Rest m}
    (hw_ne : w1 ≠ w2) (hW_eq : WSet m = {w1, w2}) :
    ∀ g, maskSW (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) (prefMask m g) =
      (if (g.symm w1).val < gapBound m g 2 then
        g3ge ((g.symm w1).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) else 0) +
      (if (g.symm w2).val < gapBound m g 2 then
        g3ge ((g.symm w2).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) else 0) := by
  intro g
  unfold maskSW
  rw [natSum_eq_sum_range]
  have h1 : ∑ r ∈ range (gapBound m g 2),
      (if maskHas (prefMask m g) r then g3ge (r + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) else 0) =
    ∑ i ∈ prefWSet m g, g3ge (i.val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) := by
    rw [← sum_filter]
    refine sum_bij (fun r hr => ⟨r, mem_range.mp (mem_filter.mp hr).1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr
      obtain ⟨hrr, hbit⟩ := mem_filter.mp hr
      rw [maskHas_finsetToMask (prefWSet m g) r (mem_range.mp hrr), decide_eq_true_eq] at hbit
      exact hbit
    · intro r₁ _ r₂ _ hEq; exact congrArg Fin.val hEq
    · intro i hi
      refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, ?_⟩, Fin.eta i _⟩
      rw [maskHas_finsetToMask (prefWSet m g) i.val i.isLt, decide_eq_true_eq]
      exact hi
  rw [h1]
  have h2 : ∑ i ∈ prefWSet m g, g3ge (i.val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) =
      ∑ w ∈ (WSet m), if (g.symm w).val < gapBound m g 2 then
        g3ge ((g.symm w).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun i _ => g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩) ?_ ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨(mem_filter.mp hi).2, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact i.isLt
    · intro i _ j _ hEq
      exact (by have h' := g.injective hEq; have hv := congrArg Fin.val h'; exact Fin.ext hv)
    · intro w hw
      obtain ⟨hwW, hlt⟩ := mem_filter.mp hw
      refine ⟨⟨(g.symm w).val, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [Fin.eta, Equiv.apply_symm_apply] using hwW
      · simp only [Fin.eta, Equiv.apply_symm_apply]
    · intro i _; simp only [Equiv.symm_apply_apply]
  rw [h2, hW_eq, sum_pair hw_ne]

private lemma eq3_R2_all_in (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hR3_card : (R3Set m).card = 2) :
    ∀ g, maskRCount (gapBound m g 2) (prefMask m g) = 2 →
      ∀ r ∈ R3Set m, (g.symm r).val < gapBound m g 2 ∧
        (g.symm r).val + 1 ≤ maskLastR (gapBound m g 2) (prefMask m g) := by
  have hb4 := eq3_hb4 m hm hthin
  have hWR_union := eq3_WR_union m
  have hprefix_U3 := eq3_prefix_U3 m
  intro g hr2 r hr
  let prefR := (univ \ prefWSet m g).image fun i : Fin (gapBound m g 2) =>
    g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩
  have hsub : prefR ⊆ (R3Set m) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have hU := hprefix_U3 g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩ i.isLt
    have hnotW : g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩ ∉ (WSet m) := by
      have := (mem_sdiff.mp hi).2; simpa [prefWSet] using this
    rw [← hWR_union] at hU
    exact (mem_union.mp hU).resolve_left hnotW
  have hcard_prefR : prefR.card = 2 := by
    rw [card_image_of_injective _ (fun i j hEq => (by have h' := g.injective hEq; have hv := congrArg Fin.val h'; exact Fin.ext hv))]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    unfold maskRCount at hr2
    rw [maskWCount_finsetToMask] at hr2
    exact hr2
  have hEq : prefR = (R3Set m) := eq_of_subset_of_card_le hsub (by omega)
  rw [← hEq] at hr
  obtain ⟨i, hi, hiEq⟩ := mem_image.mp hr
  have hsym : (g.symm r).val = i.val := by
    rw [← hiEq, Equiv.symm_apply_apply]
  refine ⟨hsym ▸ i.isLt, ?_⟩
  rw [hsym]
  have hspec := (maskLastR_spec (gapBound m g 2) (prefMask m g) (by have := hb4 g 2; omega)).2
  apply hspec i.val i.isLt
  rw [maskHas_finsetToMask (prefWSet m g) i.val i.isLt, decide_eq_false_iff_not]
  exact (mem_sdiff.mp hi).2

private lemma eq3_w_lt_lastR (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hR3_card : (R3Set m).card = 2) :
    ∀ g ∈ linExt (Rest m), ∀ w ∈ WSet m, (∃ r ∈ R3Set m, w ≤ r) →
      maskRCount (gapBound m g 2) (prefMask m g) = 2 →
      (g.symm w).val < gapBound m g 2 ∧
        (g.symm w).val + 1 < maskLastR (gapBound m g 2) (prefMask m g) := by
  have hWR_disj := eq3_WR_disj m
  have hR2_all_in := eq3_R2_all_in m hm hthin hR3_card
  intro g hg w hw ⟨r, hr, hwr⟩ hr2
  have hne_wr : w ≠ r := fun hEq => (disjoint_left.mp hWR_disj hw) (hEq ▸ hr)
  have hlt_sym : g.symm w < g.symm r :=
    lt_of_le_of_ne ((isLinExt_iff_symm_mono g).mp hg w r hwr)
      (fun hEq => hne_wr (g.symm.injective hEq))
  have hr_in := hR2_all_in g hr2 r hr
  have hltv := Fin.lt_def.mp hlt_sym
  exact ⟨lt_trans hltv hr_in.1, by have := hr_in.2; omega⟩

private lemma eq3_case_k2_2A
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h12 : 2 * (linExt P).card < 3 * ltCnt (m 0) (m 1))
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hW2 : (WSet m).card = 2) (hR3_card : (R3Set m).card = 2)
    {w1 w2 : Rest m} (hw_ne : w1 ≠ w2) (hW_eq : WSet m = {w1, w2})
    (h2A : (∃ r ∈ R3Set m, w1 ≤ r) ∧ (∃ r ∈ R3Set m, w2 ≤ r)) : False := by
  have hw1_W : w1 ∈ (WSet m) := by simp [hW_eq]
  have hw2_W : w2 ∈ (WSet m) := by simp [hW_eq]
  have hw1_lt := eq3_hu_lt_third hno m hm hm_all hthin w1
  have hw2_lt := eq3_hu_lt_third hno m hm hm_all hthin w2
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc12 := eq3_hc12 m hm
  have hc23 := eq3_hc23 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hmin_bc_le_W := eq3_min_bc_le_W m
  have hmask_lt16 := eq3_mask_lt16 m hm hthin
  have hmask_valid := eq3_mask_valid m hW2 hR3_card
  have hmaskSW_eq := eq3_maskSW_eq m hw_ne hW_eq
  have hw_lt_lastR := eq3_w_lt_lastR m hm hthin hR3_card
  have hsum : 4 * ltCnt (m 0) (m 1) + 3 * ltCnt (m 1) (m 2) ≤
      4 * (linExt P).card + (ltCnt w1.val (m 2) + ltCnt w2.val (m 2)) := by
    rw [hc12, hc23, htot, ltCnt_rest_m2_eq m hm w1, ltCnt_rest_m2_eq m hm w2,
      mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun g hg => ?_
    rw [← hmaskSW_eq g]
    exact cert_k2_2A_nat (hb4 g 0) (hb4 g 1) (hb4 g 2) (hmask_lt16 g)
      (hmin0 g hg) (by have := hmin_bc_le_W g; omega) (hmask_valid g) (by
        intro hr2
        have h1 := hw_lt_lastR g hg w1 hw1_W h2A.1 hr2
        have h2 := hw_lt_lastR g hg w2 hw2_W h2A.2 hr2
        have hWcnt : maskWCount (gapBound m g 2) (prefMask m g) = 2 := by
          rw [maskWCount_finsetToMask]
          have hsub : ({⟨(g.symm w1).val, h1.1⟩, ⟨(g.symm w2).val, h2.1⟩} :
              Finset (Fin (gapBound m g 2))) ⊆ prefWSet m g := by
            intro i hi
            simp only [mem_insert, mem_singleton] at hi
            rcases hi with rfl | rfl
            · exact mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hw1_W⟩
            · exact mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hw2_W⟩
          have hne_idx : (⟨(g.symm w1).val, h1.1⟩ : Fin (gapBound m g 2)) ≠ ⟨(g.symm w2).val, h2.1⟩ := by
            intro hEq; have hv := congrArg Fin.val hEq; exact hw_ne (g.symm.injective (Fin.ext hv))
          have hge2 := card_le_card hsub
          rw [card_pair hne_idx] at hge2
          have hle2 : (prefWSet m g).card ≤ 2 := by
            have hv := hmask_valid g
            unfold validPrefixMask at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
            have h1 := hv.1.1.1
            rwa [maskWCount_finsetToMask] at h1
          omega
        refine ⟨hWcnt, ?_⟩
        have hlw := (maskFirstLastW_spec (gapBound m g 2) (prefMask m g) (by have := hb4 g 2; omega)).2.2
          (by omega)
        obtain ⟨hlw_pos, hlw_le, hlw_bit, _⟩ := hlw
        -- The element at index (maskLastW - 1) is in (WSet m) = {w1, w2}!
        rw [maskHas_finsetToMask (prefWSet m g) _ (by omega), decide_eq_true_eq] at hlw_bit
        have hmemW := (mem_filter.mp hlw_bit).2
        rw [hW_eq, mem_insert, mem_singleton] at hmemW
        rcases hmemW with hEq | hEq
        · have : (g.symm w1).val = maskLastW (gapBound m g 2) (prefMask m g) - 1 := by
            rw [← hEq, Equiv.symm_apply_apply]
          omega
        · have : (g.symm w2).val = maskLastW (gapBound m g 2) (prefMask m g) - 1 := by
            rw [← hEq, Equiv.symm_apply_apply]
          omega)
  omega

private lemma eq3_case_k2_2Bi
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h12 : 2 * (linExt P).card < 3 * ltCnt (m 0) (m 1))
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hW2 : (WSet m).card = 2) (hR3_card : (R3Set m).card = 2)
    {u1 u2 : Rest m} (hu_ne : u1 ≠ u2) (hW_u : WSet m = {u1, u2})
    (hu1_r : ∃ r ∈ R3Set m, u1 ≤ r) (hu1_le_u2 : u1 ≤ u2) : False := by
  have hu1_W : u1 ∈ (WSet m) := by simp [hW_u]
  have hu1_lt := eq3_hu_lt_third hno m hm hm_all hthin u1
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc12 := eq3_hc12 m hm
  have hc23 := eq3_hc23 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hmin_bc_le_W := eq3_min_bc_le_W m
  have hmask_lt16 := eq3_mask_lt16 m hm hthin
  have hmask_valid := eq3_mask_valid m hW2 hR3_card
  have hw_lt_lastR := eq3_w_lt_lastR m hm hthin hR3_card
  have hsum : 6 * ltCnt (m 0) (m 1) + 6 * ltCnt (m 1) (m 2) ≤
      7 * (linExt P).card + 3 * ltCnt u1.val (m 2) := by
    rw [hc12, hc23, htot, ltCnt_rest_m2_eq m hm u1, mul_sum, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun g hg => ?_
    have hcert := cert_k2_2Bi_nat (hb4 g 0) (hb4 g 1) (hb4 g 2) (hmask_lt16 g)
      (hmin0 g hg) (by have := hmin_bc_le_W g; omega) (hmask_valid g) ?_
    ·
      -- Show h1 ≤ actual contribution of u1!
      have hh1_eq : (if maskFirstW (gapBound m g 2) (prefMask m g) = 0 then 0
          else g3ge (maskFirstW (gapBound m g 2) (prefMask m g)) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)) =
        if (g.symm u1).val < gapBound m g 2 then
          g3ge ((g.symm u1).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)
        else 0 := by
        have hfl := maskFirstLastW_spec (gapBound m g 2) (prefMask m g) (by have := hb4 g 2; omega)
        by_cases hwc0 : maskWCount (gapBound m g 2) (prefMask m g) = 0
        · rw [if_pos (hfl.2.1 hwc0)]
          have hnot : ¬ (g.symm u1).val < gapBound m g 2 := by
            intro hlt
            rw [maskWCount_finsetToMask] at hwc0
            have hmem : (⟨(g.symm u1).val, hlt⟩ : Fin (gapBound m g 2)) ∈ prefWSet m g :=
              mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hu1_W⟩
            exact absurd (card_pos.mpr ⟨_, hmem⟩) (by omega)
          rw [if_neg hnot]
        · obtain ⟨hfp, hfle, hfbit, hfmin⟩ := hfl.1 (Nat.pos_of_ne_zero hwc0)
          rw [if_neg (by omega)]
          -- The first (WSet m)-element MUST be u1 (since u1 ≤ u2)!
          rw [maskHas_finsetToMask (prefWSet m g) _ (by omega), decide_eq_true_eq] at hfbit
          have hmemW := (mem_filter.mp hfbit).2
          have hfirst_is_u1 : g ⟨maskFirstW (gapBound m g 2) (prefMask m g) - 1,
              lt_of_lt_of_le (by omega) (gapBound_le_q m g 2)⟩ = u1 := by
            rw [hW_u, mem_insert, mem_singleton] at hmemW
            rcases hmemW with hEq | hEq
            · exact hEq
            · exfalso
              have hlt12 : g.symm u1 < g.symm u2 :=
                lt_of_le_of_ne ((isLinExt_iff_symm_mono g).mp hg u1 u2 hu1_le_u2)
                  (fun h => hu_ne (g.symm.injective h))
              have hsym2 : (g.symm u2).val = maskFirstW (gapBound m g 2) (prefMask m g) - 1 := by
                rw [← hEq, Equiv.symm_apply_apply]
              have hlt1 : (g.symm u1).val < gapBound m g 2 :=
                lt_trans (Fin.lt_def.mp hlt12) (by omega)
              have hbit1 : maskHas (prefMask m g) (g.symm u1).val = true := by
                rw [maskHas_finsetToMask (prefWSet m g) _ hlt1, decide_eq_true_eq]
                exact mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hu1_W⟩
              have hle_min := hfmin (g.symm u1).val hlt1 hbit1
              have hltv := Fin.lt_def.mp hlt12
              omega
          have hsym1 : (g.symm u1).val = maskFirstW (gapBound m g 2) (prefMask m g) - 1 := by
            rw [← hfirst_is_u1, Equiv.symm_apply_apply]
          rw [if_pos (by omega)]
          congr 1; omega
      rw [← hh1_eq]; exact hcert
    · intro hr2
      have h1 := hw_lt_lastR g hg u1 hu1_W hu1_r hr2
      have hbit1 : maskHas (prefMask m g) (g.symm u1).val = true := by
        rw [maskHas_finsetToMask (prefWSet m g) _ h1.1, decide_eq_true_eq]
        exact mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hu1_W⟩
      have hwc_pos : maskWCount (gapBound m g 2) (prefMask m g) > 0 := by
        rw [maskWCount_finsetToMask]
        exact card_pos.mpr ⟨⟨(g.symm u1).val, h1.1⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hu1_W⟩⟩
      obtain ⟨hfp, _, _, hfmin⟩ :=
        (maskFirstLastW_spec (gapBound m g 2) (prefMask m g) (by have := hb4 g 2; omega)).1 hwc_pos
      have hle1 := hfmin (g.symm u1).val h1.1 hbit1
      exact ⟨hfp, by omega⟩
  omega

private noncomputable def Fval2Bii (m : Fin 3 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m) : ℕ :=
  12 * c12_3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) +
  9 * c23_3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)

private noncomputable def Gval2Bii (m : Fin 3 ↪ P) (u1 : Rest m)
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m) : ℕ :=
  13 * tot3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) +
  3 * (if (g.symm u1).val < gapBound m g 2 then
    g3ge ((g.symm u1).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) else 0)

private lemma eq3_2Bii_out (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hW2 : (WSet m).card = 2) (hR3_card : (R3Set m).card = 2)
    {u1 u2 : Rest m} (hW_u : WSet m = {u1, u2})
    (hu1_r : ∃ r ∈ R3Set m, u1 ≤ r) :
    ∑ g ∈ (linExt (Rest m)).filter (fun g => gapBound m g 2 ≤ (g.symm u2).val), Fval2Bii m g ≤
      ∑ g ∈ (linExt (Rest m)).filter (fun g => gapBound m g 2 ≤ (g.symm u2).val), Gval2Bii m u1 g := by
  set Fval := Fval2Bii m
  set Gval := Gval2Bii m u1
  have hu1_W : u1 ∈ (WSet m) := by simp [hW_u]
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hmin_bc_le_W := eq3_min_bc_le_W m
  have hmask_lt16 := eq3_mask_lt16 m hm hthin
  have hmask_valid := eq3_mask_valid m hW2 hR3_card
  have hw_lt_lastR := eq3_w_lt_lastR m hm hthin hR3_card
  change ∑ g ∈ (linExt (Rest m)).filter (fun g => gapBound m g 2 ≤ (g.symm u2).val), Fval g ≤
    ∑ g ∈ (linExt (Rest m)).filter (fun g => gapBound m g 2 ≤ (g.symm u2).val), Gval g
  refine sum_le_sum fun g hg => ?_
  obtain ⟨hg_lin, hu2_out⟩ := mem_filter.mp hg
  have hW_le1 : maskWCount (gapBound m g 2) (prefMask m g) ≤ 1 := by
    rw [maskWCount_finsetToMask]
    have hsub : (prefWSet m g).image (fun i : Fin (gapBound m g 2) =>
        g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩) ⊆ {u1} := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      have hvW := (mem_filter.mp hi).2
      rw [hW_u, mem_insert, mem_singleton] at hvW
      rcases hvW with h1 | h2
      · exact mem_singleton.mpr h1
      · exfalso
        have : (g.symm u2).val = i.val := by rw [← h2, Equiv.symm_apply_apply]
        omega
    have hc := card_le_card hsub
    rw [card_image_of_injective _ (fun i j hEq => (by have h' := g.injective hEq; have hv := congrArg Fin.val h'; exact Fin.ext hv)),
      card_singleton] at hc
    exact hc
  have hcert := cert_k2_2Bii_out_nat (hb4 g 0) (hb4 g 1) (hb4 g 2) (hmask_lt16 g)
    (hmin0 g hg_lin) (by have := hmin_bc_le_W g; omega) (hmask_valid g) hW_le1 ?_
  ·
    have hh1_eq : (if maskFirstW (gapBound m g 2) (prefMask m g) = 0 then 0
        else g3ge (maskFirstW (gapBound m g 2) (prefMask m g)) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)) =
      if (g.symm u1).val < gapBound m g 2 then
        g3ge ((g.symm u1).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)
      else 0 := by
      have hfl := maskFirstLastW_spec (gapBound m g 2) (prefMask m g) (by have := hb4 g 2; omega)
      by_cases hwc0 : maskWCount (gapBound m g 2) (prefMask m g) = 0
      · rw [if_pos (hfl.2.1 hwc0)]
        have hnot : ¬ (g.symm u1).val < gapBound m g 2 := by
          intro hlt
          rw [maskWCount_finsetToMask] at hwc0
          exact absurd ((card_pos (s := prefWSet m g)).mpr ⟨⟨(g.symm u1).val, hlt⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hu1_W⟩⟩) (by omega)
        rw [if_neg hnot]
      · obtain ⟨hfp, hfle, hfbit, _⟩ := hfl.1 (Nat.pos_of_ne_zero hwc0)
        rw [if_neg (by omega)]
        rw [maskHas_finsetToMask (prefWSet m g) _ (by omega), decide_eq_true_eq] at hfbit
        have hmemW := (mem_filter.mp hfbit).2
        rw [hW_u, mem_insert, mem_singleton] at hmemW
        rcases hmemW with h1 | h2
        · have hsym1 : (g.symm u1).val = maskFirstW (gapBound m g 2) (prefMask m g) - 1 := by
            rw [← h1, Equiv.symm_apply_apply]
          rw [if_pos (by omega)]; congr 1; omega
        · exfalso
          have hsym2 : (g.symm u2).val = maskFirstW (gapBound m g 2) (prefMask m g) - 1 := by
            rw [← h2, Equiv.symm_apply_apply]
          omega
    dsimp only [Fval, Gval, Fval2Bii, Gval2Bii]
    rw [← hh1_eq]; exact hcert
  · intro hr2
    have h1 := hw_lt_lastR g hg_lin u1 hu1_W hu1_r hr2
    have hbit1 : maskHas (prefMask m g) (g.symm u1).val = true := by
      rw [maskHas_finsetToMask (prefWSet m g) _ h1.1, decide_eq_true_eq]
      exact mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hu1_W⟩
    have hwc_pos : maskWCount (gapBound m g 2) (prefMask m g) > 0 := by
      rw [maskWCount_finsetToMask]
      exact (card_pos (s := prefWSet m g)).mpr ⟨⟨(g.symm u1).val, h1.1⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa [Fin.eta] using hu1_W⟩⟩
    obtain ⟨hfp, _, _, hfmin⟩ :=
      (maskFirstLastW_spec (gapBound m g 2) (prefMask m g) (by have := hb4 g 2; omega)).1 hwc_pos
    exact ⟨hfp, by have := hfmin (g.symm u1).val h1.1 hbit1; omega⟩

private lemma eq3_2Bii_mv_mem (m : Fin 3 ↪ P)
    {u2 : Rest m} (hu2_incomp : ∀ v ∈ U3Set m, v ≠ u2 → ¬ u2 ≤ v ∧ ¬ v ≤ u2)
    (c : ℕ) (hc_le_q : c ≤ Fintype.card (Rest m)) :
    let Gc := (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (g.symm u2).val < c
    ∀ g (h : g ∈ Gc) (idx : Fin c),
      (movePermFin (Fintype.card (Rest m)) c hc_le_q ⟨(g.symm u2).val, (mem_filter.mp h).2.2⟩ idx).trans g ∈ Gc := by
  let q := Fintype.card (Rest m)
  have hprefix_U3 := eq3_prefix_U3 m
  intro Gc
  let mv (g : Fin q ≃ Rest m) (h : g ∈ Gc) (idx : Fin c) : Fin q ≃ Rest m :=
    (movePermFin q c hc_le_q ⟨(g.symm u2).val, (mem_filter.mp h).2.2⟩ idx).trans g
  change ∀ g (h : g ∈ Gc) (idx : Fin c), mv g h idx ∈ Gc
  intro g h idx
  obtain ⟨hg_lin, hg_c, hg_u2⟩ := mem_filter.mp h
  let oldIdx : Fin c := ⟨(g.symm u2).val, hg_u2⟩
  have hmv_at_idx : mv g h idx ⟨idx.val, lt_of_lt_of_le idx.isLt hc_le_q⟩ = u2 := by
    simp only [mv, Equiv.trans_apply, movePermFin_apply_new]
    simp
  have hmv_ge : ∀ k : Fin q, c ≤ k.val → mv g h idx k = g k := fun k hk => by
    simp only [mv, Equiv.trans_apply, movePermFin_apply_ge q c hc_le_q _ idx k hk]
  have hmv_lt : ∀ k : Fin q, k.val < c → (mv g h idx k) ∈ (U3Set m) := fun k hk => by
    simp only [mv, Equiv.trans_apply]
    exact hprefix_U3 g _ (hg_c.symm ▸ movePermFin_lt_c q c hc_le_q oldIdx idx k hk)
  have hmv_lin : mv g h idx ∈ linExt (Rest m) := by
    rw [mem_linExt]
    intro i j hij
    by_contra hlt_ji
    have hji : j < i := not_le.mp hlt_ji
    by_cases hi : i.val = idx.val
    · have hgi : mv g h idx i = u2 := by
        have : i = ⟨idx.val, lt_of_lt_of_le idx.isLt hc_le_q⟩ := Fin.ext hi
        rw [this, hmv_at_idx]
      rw [hgi] at hij
      -- j < i so j.val < idx.val < c, hence mv g h idx j ∈ (U3Set m) and ≠ u2
      have hj_lt : j.val < c := lt_trans (Fin.lt_def.mp hji) (hi ▸ idx.isLt)
      have hjU3 : mv g h idx j ∈ (U3Set m) := hmv_lt j hj_lt
      have hjne : mv g h idx j ≠ u2 := fun hEq =>
        (Fin.lt_def.mp hji).ne (congrArg Fin.val ((mv g h idx).injective (hEq.trans hgi.symm)))
      exact (hu2_incomp _ hjU3 hjne).1 hij
    · by_cases hj : j.val = idx.val
      · have hgj : mv g h idx j = u2 := by
          have : j = ⟨idx.val, lt_of_lt_of_le idx.isLt hc_le_q⟩ := Fin.ext hj
          rw [this, hmv_at_idx]
        rw [hgj] at hij
        by_cases hic : i.val < c
        · have hiU3 : mv g h idx i ∈ (U3Set m) := hmv_lt i hic
          have hine : mv g h idx i ≠ u2 := fun hEq =>
            (Fin.lt_def.mp hji).ne' (congrArg Fin.val ((mv g h idx).injective (hEq.trans hgj.symm)))
          exact (hu2_incomp _ hiU3 hine).2 hij
        · -- c ≤ i.val, so mv g h idx i = g i ≤ u2 = g oldIdx, contradicting oldIdx < c ≤ i!
          rw [hmv_ge i (not_lt.mp hic)] at hij
          have hle := mem_linExt.mp hg_lin i ⟨oldIdx.val, lt_of_lt_of_le oldIdx.isLt hc_le_q⟩
            (by simpa [oldIdx] using hij)
          have := Fin.le_iff_val_le_val.mp hle
          dsimp only at this
          have := oldIdx.isLt
          omega
      · have hlt_m := movePermFin_strictMono_ne q c hc_le_q oldIdx idx j i hj hi hji
        have hle := mem_linExt.mp hg_lin _ _ hij
        exact not_lt_of_ge hle hlt_m
  have hmv_gb2 : gapBound m (mv g h idx) 2 = c := by
    apply le_antisymm
    · by_cases hcq : c < q
      · have hle_c : m 2 ≤ (g ⟨c, hcq⟩).val := by simpa [hg_c] using gapBound_lt_q_spec m g 2 (hg_c.symm ▸ hcq)
        rw [← hmv_ge ⟨c, hcq⟩ le_rfl] at hle_c
        have := ((le_gapBound_iff m (mv g h idx) 2 (gapBound m (mv g h idx) 2)).mp le_rfl).2 ⟨c, hcq⟩ hle_c
        exact this
      · have := gapBound_le_q m (mv g h idx) 2; omega
    · rw [le_gapBound_iff]
      refine ⟨hc_le_q, fun j hj => ?_⟩
      by_contra hlt_c
      exact (mem_filter.mp (hmv_lt j (not_le.mp hlt_c))).2 hj
  have hmv_u2 : ((mv g h idx).symm u2).val = idx.val := by
    have := congrArg (mv g h idx).symm hmv_at_idx
    simp only [Equiv.symm_apply_apply] at this
    exact congrArg Fin.val this.symm
  exact mem_filter.mpr ⟨hmv_lin, hmv_gb2, hmv_u2 ▸ idx.isLt⟩

private lemma eq3_2Bii_ha_hb_hu1 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    {u1 u2 : Rest m} (hu_ne : u1 ≠ u2) (hW_u : WSet m = {u1, u2})
    (c : ℕ) (hc4 : c ≤ 4) (hc_le_q : c ≤ Fintype.card (Rest m))
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (hg : g ∈ (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (g.symm u2).val < c) :
    let q := Fintype.card (Rest m)
    let oldIdx : Fin c := ⟨(g.symm u2).val, (mem_filter.mp hg).2.2⟩
    let other (r : Fin (c - 1)) : Rest m :=
      g ⟨if r.val < oldIdx.val then r.val else r.val + 1, by have := r.isLt; split_ifs <;> omega⟩
    let hasW1 : Bool := decide ((g.symm u1).val < c)
    let w1IdxVal : ℕ :=
      if (g.symm u1).val < c then
        if (g.symm u1).val < oldIdx.val then (g.symm u1).val else (g.symm u1).val - 1
      else 0
    let w2M1 : Bool := decide (m 0 ≤ u2.val)
    let restM1 : ℕ := finsetToMask (univ.filter fun r : Fin (c - 1) => m 0 ≤ (other r).val)
    let tailA : ℕ :=
      if ∃ i : Fin c, m 0 ≤ (g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val then c
      else gapBound m g 0
    let qR := c - 1 - (if hasW1 then 1 else 0)
    let tailB : ℕ := if qR = 0 then gapBound m g 1 else 0
    ∀ pos : Fin c,
      let g' := (movePermFin q c hc_le_q oldIdx pos).trans g
      gapBound m g' 0 = b2iiA c w2M1 restM1 tailA pos.val ∧
      gapBound m g' 1 = b2iiB c hasW1 w1IdxVal tailB pos.val ∧
      ((if (g'.symm u1).val < c then
          g3ge ((g'.symm u1).val + 1) (gapBound m g' 0) (gapBound m g' 1) c else 0) =
        let p1 := b2iiW1Pos1 hasW1 w1IdxVal pos.val
        if p1 = 0 then 0 else g3ge p1 (gapBound m g' 0) (gapBound m g' 1) c) := by
  let q := Fintype.card (Rest m)
  let Gc := (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (g.symm u2).val < c
  let mv (g : Fin q ≃ Rest m) (h : g ∈ Gc) (idx : Fin c) : Fin q ≃ Rest m :=
    (movePermFin q c hc_le_q ⟨(g.symm u2).val, (mem_filter.mp h).2.2⟩ idx).trans g
  have hu1_W : u1 ∈ WSet m := by simp [hW_u]
  have hu2_W : u2 ∈ WSet m := by simp [hW_u]
  have hb4 := eq3_hb4 m hm hthin
  have hprefix_U3 := eq3_prefix_U3 m
  obtain ⟨_, hg_c, hg_u2⟩ := mem_filter.mp hg
  let oldIdx : Fin c := ⟨(g.symm u2).val, hg_u2⟩
  -- The other c-1 elements of g[0..c-1] in order: for r < c - 1, pick `if r < oldIdx then r else r + 1`
  let other (r : Fin (c - 1)) : Rest m :=
    g ⟨if r.val < oldIdx.val then r.val else r.val + 1, by have := r.isLt; split_ifs <;> omega⟩
  have hmv_other : ∀ (pos : Fin c) (i : Fin c) (hne : i ≠ pos),
      mv g hg pos ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ =
        other ⟨if i.val < pos.val then i.val else i.val - 1, by
          have := i.isLt; have := pos.isLt; have : i.val ≠ pos.val := fun h => hne (Fin.ext h); split_ifs <;> omega⟩ := by
    intro pos i hne
    have hnev : i.val ≠ pos.val := fun h => hne (Fin.ext h)
    dsimp only [mv, other, Equiv.trans_apply]
    congr 1
    apply Fin.ext
    dsimp only [movePermFin, Equiv.coe_fn_mk]
    rw [dif_pos i.isLt, if_neg hnev]
    split_ifs <;> (try dsimp only [oldIdx] at *) <;> omega
  let hasW1 : Bool := decide ((g.symm u1).val < c)
  let w1IdxVal : ℕ :=
    if (g.symm u1).val < c then
      if (g.symm u1).val < oldIdx.val then (g.symm u1).val else (g.symm u1).val - 1
    else 0
  have hw1Idx_lt3 : w1IdxVal < 3 := by
    dsimp only [w1IdxVal]
    split_ifs with h1 h2
    · have := oldIdx.isLt; omega
    · have : (g.symm u1).val ≠ oldIdx.val := fun h =>
        hu_ne (g.symm.injective (Fin.ext h))
      omega
    · omega
  let w2M1 : Bool := decide (m 0 ≤ u2.val)
  let restM1Set : Finset (Fin (c - 1)) := univ.filter fun r => m 0 ≤ (other r).val
  let restM1 : ℕ := finsetToMask restM1Set
  have hrestM1_lt8 : restM1 < 8 := by
    have h1 := finsetToMask_lt restM1Set
    have h2 : 2 ^ (c - 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Tail gap bounds for m 0 and m 1 starting at index c!
  let tailA : ℕ :=
    if ∃ i : Fin c, m 0 ≤ (g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val then c
    else gapBound m g 0
  let qR := c - 1 - (if hasW1 then 1 else 0)
  let tailB : ℕ := if qR = 0 then gapBound m g 1 else 0
  have htailA_bd : c ≤ tailA ∧ tailA ≤ 4 := by
    dsimp only [tailA]
    split_ifs with h
    · exact ⟨le_rfl, hc4⟩
    · push Not at h
      refine ⟨(le_gapBound_iff m g 0 c).mpr ⟨hc_le_q, fun j hj => ?_⟩, by have := hb4 g 0; omega⟩
      by_contra hlt; exact h ⟨j.val, not_le.mp hlt⟩ (by simpa using hj)
  have htailB_bd : (qR = 0 → c ≤ tailB ∧ tailB ≤ 4) ∧ (qR > 0 → tailB = 0) := by
    dsimp only [tailB]
    constructor
    · intro hq0
      rw [if_pos hq0]
      refine ⟨(le_gapBound_iff m g 1 c).mpr ⟨hc_le_q, fun j hj => ?_⟩, by have := hb4 g 1; omega⟩
      by_contra hlt
      -- Every other r is in (U3Set m); if qR = 0, then every other r is u1 ∈ (WSet m), so ¬ m 1 ≤ g j!
      have hltc : j.val < c := not_le.mp hlt
      have hjU3 : g j ∈ (U3Set m) := hprefix_U3 g j (hg_c.symm ▸ hltc)
      have hjW : g j ∈ (WSet m) := by
        by_cases hju2 : g j = u2
        · exact hju2.symm ▸ hu2_W
        · have hne_old : j.val ≠ oldIdx.val := fun hEq =>
            hju2 (by have : j = ⟨oldIdx.val, lt_of_lt_of_le oldIdx.isLt hc_le_q⟩ := Fin.ext hEq
                     rw [this]; simp [oldIdx])
          -- Since qR = 0, c - 1 ≤ (if hasW1 then 1 else 0), so hasW1 = true and c = 2!
          have hhasW1 : hasW1 = true := by
            dsimp [qR] at hq0
            have := oldIdx.isLt
            cases h : hasW1
            · simp [h] at hq0; omega
            · rfl
          have hc2 : c = 2 := by dsimp [qR] at hq0; rw [hhasW1] at hq0; simp at hq0; omega
          have hu1_lt_c : (g.symm u1).val < c := decide_eq_true_eq.mp hhasW1
          have hne12 : (g.symm u1).val ≠ oldIdx.val := fun h => hu_ne (g.symm.injective (Fin.ext h))
          have hj_eq_u1 : j.val = (g.symm u1).val := by have := oldIdx.isLt; omega
          have : g j = u1 := by
            have : j = g.symm u1 := Fin.ext hj_eq_u1
            rw [this, Equiv.apply_symm_apply]
          exact this.symm ▸ hu1_W
      exact (mem_filter.mp hjW).2 hj
    · intro hqpos; rw [if_neg (by omega)]

  have ha_eq : ∀ pos : Fin c,
      gapBound m (mv g hg pos) 0 = b2iiA c w2M1 restM1 tailA pos.val := by
    intro pos
    let fA : ℕ → Bool := fun i =>
      if i = pos.val then w2M1
      else if i < pos.val then maskHas restM1 i
      else maskHas restM1 (i - 1)
    have hfA_eq : ∀ i : Fin c, fA i.val = decide (m 0 ≤ (mv g hg pos ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val) := by
      intro i
      dsimp only [fA]
      by_cases hip : i = pos
      · subst hip
        rw [if_pos rfl]
        have hAt : mv g hg i ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ = u2 := by
          simp only [mv, Equiv.trans_apply, movePermFin_apply_new]; simp
        rw [hAt]
      · have hnev : i.val ≠ pos.val := fun h => hip (Fin.ext h)
        rw [if_neg hnev, hmv_other pos i hip]
        split_ifs with hlt
        · rw [maskHas_finsetToMask restM1Set i.val (by have := pos.isLt; omega)]
          simp [restM1Set]
        · rw [maskHas_finsetToMask restM1Set (i.val - 1) (by have := i.isLt; omega)]
          simp [restM1Set]
    have hfb := firstBit_spec hc4 fA tailA
    change gapBound m (mv g hg pos) 0 = firstBit c fA tailA
    by_cases hexA : ∃ i : Fin c, fA i.val = true
    · -- Find least i < c with fA i = true
      let S := (univ : Finset (Fin c)).filter fun i => fA i.val = true
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hexA; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      let i0 := S.min' hSne
      have hi0_true : fA i0.val = true := (mem_filter.mp (min'_mem S hSne)).2
      have hi0_min : ∀ j < i0.val, fA j = false := by
        intro j hj
        have hjc : j < c := lt_trans hj i0.isLt
        by_contra hnt
        have htrue : fA j = true := by cases h : fA j <;> simp_all
        have hle := min'_le S ⟨j, hjc⟩ (mem_filter.mpr ⟨mem_univ _, htrue⟩)
        exact not_lt_of_ge (Fin.le_iff_val_le_val.mp hle) hj
      rw [hfb.2.1 i0.val i0.isLt hi0_true hi0_min]
      apply le_antisymm
      · have hle0 : m 0 ≤ (mv g hg pos ⟨i0.val, lt_of_lt_of_le i0.isLt hc_le_q⟩).val := by
          rw [hfA_eq i0, decide_eq_true_eq] at hi0_true; exact hi0_true
        exact ((le_gapBound_iff m (mv g hg pos) 0 _).mp le_rfl).2 _ hle0
      · rw [le_gapBound_iff]
        refine ⟨le_trans i0.isLt.le hc_le_q, fun j hj => ?_⟩
        by_contra hlt
        have hjc : j.val < c := lt_trans (not_le.mp hlt) i0.isLt
        have htr : fA j.val = true := by
          have := hfA_eq ⟨j.val, hjc⟩; simpa [hj] using this
        have hfls := hi0_min j.val (not_le.mp hlt)
        rw [htr] at hfls; exact Bool.noConfusion hfls
    · push Not at hexA
      have hallF : ∀ i < c, fA i = false := fun i hi =>
        Bool.eq_false_iff.mpr (hexA ⟨i, hi⟩)
      rw [hfb.2.2 hallF]
      -- Also none of g[0..c-1] is ≥ m 0!
      have hnone_g : ¬ ∃ i : Fin c, m 0 ≤ (g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val := by
        rintro ⟨i, hi⟩
        let j := (movePermFin q c hc_le_q oldIdx pos).symm ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩
        have hjc : j.val < c := by
          dsimp only [j]; rw [movePermFin_symm]
          exact movePermFin_lt_c q c hc_le_q pos oldIdx _ i.isLt
        have hmvj : mv g hg pos j = g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ := by
          simp [mv, j, oldIdx]
        have htr : fA j.val = true := by
          have := hfA_eq ⟨j.val, hjc⟩
          simp only [Fin.eta] at this
          rw [this, decide_eq_true_eq, hmvj]; exact hi
        exact Bool.noConfusion ((hallF j.val hjc).symm.trans htr)
      have htail_eq : tailA = gapBound m g 0 := if_neg hnone_g
      rw [htail_eq]
      apply le_antisymm
      · rw [le_gapBound_iff]
        refine ⟨gapBound_le_q m (mv g hg pos) 0, fun j hj => ?_⟩
        have hj_ge_c : c ≤ j.val := by
          by_contra hlt; exact hnone_g ⟨⟨j.val, not_le.mp hlt⟩, by simpa using hj⟩
        have hmvj : mv g hg pos j = g j := by
          simp only [mv, Equiv.trans_apply, movePermFin_apply_ge q c hc_le_q _ pos j hj_ge_c]
        exact ((le_gapBound_iff m (mv g hg pos) 0 _).mp le_rfl).2 j (hmvj.symm ▸ hj)
      · rw [le_gapBound_iff]
        refine ⟨gapBound_le_q m g 0, fun j hj => ?_⟩
        have hj_ge_c : c ≤ j.val := by
          by_contra hlt
          have htr : fA j.val = true := by
            have := hfA_eq ⟨j.val, not_le.mp hlt⟩; simpa [hj] using this
          exact Bool.noConfusion ((hallF j.val (not_le.mp hlt)).symm.trans htr)
        have hmvj : mv g hg pos j = g j := by
          simp only [mv, Equiv.trans_apply, movePermFin_apply_ge q c hc_le_q _ pos j hj_ge_c]
        exact ((le_gapBound_iff m g 0 _).mp le_rfl).2 j (hmvj ▸ hj)

  have hb_eq : ∀ pos : Fin c,
      gapBound m (mv g hg pos) 1 = b2iiB c hasW1 w1IdxVal tailB pos.val := by
    intro pos
    let fB : ℕ → Bool := fun i =>
      if i = pos.val then false
      else
        let ri := if i < pos.val then i else i - 1
        !(hasW1 && decide (ri = w1IdxVal))
    have hfB_eq : ∀ i : Fin c, fB i.val = decide (m 1 ≤ (mv g hg pos ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val) := by
      intro i
      dsimp only [fB]
      by_cases hip : i = pos
      · subst hip
        rw [if_pos rfl]
        have hAt : mv g hg i ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ = u2 := by
          simp only [mv, Equiv.trans_apply, movePermFin_apply_new]; simp
        rw [hAt, decide_eq_false (mem_filter.mp hu2_W).2]
      · have hnev : i.val ≠ pos.val := fun h => hip (Fin.ext h)
        rw [if_neg hnev, hmv_other pos i hip]
        set ri := if i.val < pos.val then i.val else i.val - 1
        have hri_lt : ri < c - 1 := by have := i.isLt; have := pos.isLt; dsimp only [ri]; split_ifs <;> omega
        -- other ⟨ri, _⟩ is in (U3Set m) \ {u2}, so it is NOT ≥ m 1 iff it equals u1!
        have hoth_U3 : other ⟨ri, hri_lt⟩ ∈ (U3Set m) := by
          dsimp only [other]
          exact hprefix_U3 g _ (by rw [hg_c]; dsimp only; split_ifs <;> omega)
        have hoth_ne_u2 : other ⟨ri, hri_lt⟩ ≠ u2 := by
          intro hEq
          have hidx := congrArg Fin.val (g.injective (hEq.trans (Equiv.apply_symm_apply g u2).symm))
          dsimp [other] at hidx
          split_ifs at hidx with hlt <;> dsimp [oldIdx] at * <;> omega
        have hiff : m 1 ≤ (other ⟨ri, hri_lt⟩).val ↔ other ⟨ri, hri_lt⟩ ≠ u1 := by
          constructor
          · intro hle hEq; rw [hEq] at hle; exact (mem_filter.mp hu1_W).2 hle
          · intro hne
            by_contra hnot
            have hmemW : other ⟨ri, hri_lt⟩ ∈ (WSet m) := mem_filter.mpr ⟨hoth_U3, hnot⟩
            rw [hW_u, mem_insert, mem_singleton] at hmemW
            rcases hmemW with h1 | h2
            · exact hne h1
            · exact hoth_ne_u2 h2
        have hiff2 : other ⟨ri, hri_lt⟩ = u1 ↔ hasW1 = true ∧ ri = w1IdxVal := by
          dsimp only [hasW1, w1IdxVal, other]
          rw [decide_eq_true_eq]
          constructor
          · intro hEq
            have hidx : (if ri < oldIdx.val then ri else ri + 1) = (g.symm u1).val := by
              rw [← hEq, Equiv.symm_apply_apply]
            have hltc : (g.symm u1).val < c := by rw [← hidx]; split_ifs <;> omega
            refine ⟨hltc, ?_⟩
            rw [if_pos hltc]
            split_ifs at hidx ⊢ <;> omega
          · rintro ⟨hltc, hri_eq⟩
            rw [if_pos hltc] at hri_eq
            have hne12 : (g.symm u1).val ≠ oldIdx.val := fun h =>
              hu_ne (g.symm.injective (Fin.ext h))
            have hidx : (if ri < oldIdx.val then ri else ri + 1) = (g.symm u1).val := by
              rw [hri_eq]; split_ifs <;> omega
            have : (⟨if ri < oldIdx.val then ri else ri + 1, by omega⟩ : Fin q) = g.symm u1 :=
              Fin.ext hidx
            rw [this, Equiv.apply_symm_apply]
        by_cases h1 : hasW1 = true ∧ ri = w1IdxVal
        · have hEq := hiff2.mpr h1
          have hnot : ¬ m 1 ≤ (other ⟨ri, hri_lt⟩).val := fun h => hiff.mp h hEq
          rw [h1.1, decide_eq_true h1.2, decide_eq_false hnot]
          rfl
        · have hne : other ⟨ri, hri_lt⟩ ≠ u1 := fun h => h1 (hiff2.mp h)
          have hle := hiff.mpr hne
          rw [decide_eq_true hle]
          cases hh : hasW1
          · rfl
          · simp only [Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
            intro hEq; exact h1 ⟨hh, hEq⟩
    have hfb := firstBit_spec hc4 fB tailB
    change gapBound m (mv g hg pos) 1 = firstBit c fB tailB
    by_cases hq0 : qR = 0
    · -- Every element of g[0..c-1] is in (WSet m), so fB is all false!
      have htb : tailB = gapBound m g 1 := if_pos hq0
      have hc_le_b : c ≤ gapBound m g 1 := htb ▸ (htailB_bd.1 hq0).1
      have hallF : ∀ i < c, fB i = false := by
        intro i hi
        rw [hfB_eq ⟨i, hi⟩, decide_eq_false_iff_not]
        intro hle
        have hmv_ge := ((le_gapBound_iff m g 1 c).mp hc_le_b).2
        let j := movePermFin q c hc_le_q oldIdx pos ⟨i, lt_of_lt_of_le hi hc_le_q⟩
        have hjc : j.val < c := movePermFin_lt_c q c hc_le_q oldIdx pos _ hi
        have := hmv_ge j hle
        omega
      rw [hfb.2.2 hallF, htb]
      apply le_antisymm
      · rw [le_gapBound_iff]
        refine ⟨gapBound_le_q m (mv g hg pos) 1, fun j hj => ?_⟩
        have hjc : c ≤ j.val := ((le_gapBound_iff m g 1 c).mp hc_le_b).2 j hj
        have hmvj : mv g hg pos j = g j := by
          simp only [mv, Equiv.trans_apply, movePermFin_apply_ge q c hc_le_q _ pos j hjc]
        exact ((le_gapBound_iff m (mv g hg pos) 1 _).mp le_rfl).2 j (hmvj.symm ▸ hj)
      · rw [le_gapBound_iff]
        refine ⟨gapBound_le_q m g 1, fun j hj => ?_⟩
        have hjc : c ≤ j.val := by
          by_contra hlt
          have htr : fB j.val = true := by
            have := hfB_eq ⟨j.val, not_le.mp hlt⟩; simpa [hj] using this
          exact Bool.noConfusion ((hallF j.val (not_le.mp hlt)).symm.trans htr)
        have hmvj : mv g hg pos j = g j := by
          simp only [mv, Equiv.trans_apply, movePermFin_apply_ge q c hc_le_q _ pos j hjc]
        exact ((le_gapBound_iff m g 1 _).mp le_rfl).2 j (hmvj ▸ hj)
    · -- qR > 0: there exists some i < c with fB i = true!
      have hexB : ∃ i : Fin c, fB i.val = true := by
        -- Some r < c - 1 is not w1IdxVal (when hasW1)
        have hexr : ∃ r : ℕ, r < c - 1 ∧ !(hasW1 && decide (r = w1IdxVal)) = true := by
          dsimp only [qR] at hq0
          cases hh : hasW1
          · exact ⟨0, by simp [hh] at hq0; omega, rfl⟩
          · simp only [hh, ite_true] at hq0
            by_cases hw0 : w1IdxVal = 0
            · exact ⟨1, by omega, by simp [hw0]⟩
            · exact ⟨0, by omega, by simp [Ne.symm hw0]⟩
        obtain ⟨r, hrc, hrb⟩ := hexr
        let i : Fin c := ⟨if r < pos.val then r else r + 1, by split_ifs <;> omega⟩
        refine ⟨i, ?_⟩
        dsimp only [fB]
        have hi_ne : i.val ≠ pos.val := by dsimp only [i]; split_ifs <;> omega
        rw [if_neg hi_ne]
        have hri : (if i.val < pos.val then i.val else i.val - 1) = r := by dsimp only [i]; split_ifs <;> omega
        rw [hri]; simpa using hrb
      let S := (univ : Finset (Fin c)).filter fun i => fB i.val = true
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hexB; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      let i0 := S.min' hSne
      have hi0_true : fB i0.val = true := (mem_filter.mp (min'_mem S hSne)).2
      have hi0_min : ∀ j < i0.val, fB j = false := by
        intro j hj
        by_contra hnt
        have htrue : fB j = true := by cases h : fB j <;> simp_all
        have hle := min'_le S ⟨j, lt_trans hj i0.isLt⟩ (mem_filter.mpr ⟨mem_univ _, htrue⟩)
        exact not_lt_of_ge (Fin.le_iff_val_le_val.mp hle) hj
      rw [hfb.2.1 i0.val i0.isLt hi0_true hi0_min]
      apply le_antisymm
      · have hle1 : m 1 ≤ (mv g hg pos ⟨i0.val, lt_of_lt_of_le i0.isLt hc_le_q⟩).val := by
          rw [hfB_eq i0, decide_eq_true_eq] at hi0_true; exact hi0_true
        exact ((le_gapBound_iff m (mv g hg pos) 1 _).mp le_rfl).2 _ hle1
      · rw [le_gapBound_iff]
        refine ⟨le_trans i0.isLt.le hc_le_q, fun j hj => ?_⟩
        by_contra hlt
        have hjc : j.val < c := lt_trans (not_le.mp hlt) i0.isLt
        have htr : fB j.val = true := by
          have := hfB_eq ⟨j.val, hjc⟩; simpa [hj] using this
        have hfls := hi0_min j.val (not_le.mp hlt)
        rw [htr] at hfls; exact Bool.noConfusion hfls

  have hu1_pos_eq : ∀ pos : Fin c,
      (if ((mv g hg pos).symm u1).val < c then
        g3ge (((mv g hg pos).symm u1).val + 1) (gapBound m (mv g hg pos) 0)
          (gapBound m (mv g hg pos) 1) c else 0) =
      let p1 := b2iiW1Pos1 hasW1 w1IdxVal pos.val
      if p1 = 0 then 0 else g3ge p1 (gapBound m (mv g hg pos) 0) (gapBound m (mv g hg pos) 1) c := by
    intro pos
    dsimp only [b2iiW1Pos1]
    by_cases hh1 : (g.symm u1).val < c
    · have hhas : hasW1 = true := decide_eq_true hh1
      rw [hhas]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hne12 : (g.symm u1).val ≠ oldIdx.val := fun h => hu_ne (g.symm.injective (Fin.ext h))
      have hw1_eq : w1IdxVal = if (g.symm u1).val < oldIdx.val then (g.symm u1).val else (g.symm u1).val - 1 := if_pos hh1
      let target : Fin c := ⟨if w1IdxVal < pos.val then w1IdxVal else w1IdxVal + 1, by
        rw [hw1_eq]; have := pos.isLt; have := oldIdx.isLt; split_ifs <;> omega⟩
      have hmv_u1 : mv g hg pos ⟨target.val, lt_of_lt_of_le target.isLt hc_le_q⟩ = u1 := by
        have hne_tp : target ≠ pos := by
          intro hEq; have := congrArg Fin.val hEq; dsimp [target] at this; split_ifs at this <;> omega
        rw [hmv_other pos target hne_tp]
        have hback : (if target.val < pos.val then target.val else target.val - 1) = w1IdxVal := by
          dsimp only [target]; split_ifs <;> omega
        have hval : (if w1IdxVal < oldIdx.val then w1IdxVal else w1IdxVal + 1) = (g.symm u1).val := by
          rw [hw1_eq]; split_ifs <;> omega
        dsimp only [other]
        have hfin : (⟨if (if target.val < pos.val then target.val else target.val - 1) < oldIdx.val
            then (if target.val < pos.val then target.val else target.val - 1)
            else (if target.val < pos.val then target.val else target.val - 1) + 1, by
              have := target.isLt; have := pos.isLt; have := oldIdx.isLt; split_ifs <;> omega⟩ : Fin q) = g.symm u1 := by
          apply Fin.ext; dsimp only; rw [hback]; exact hval
        rw [hfin, Equiv.apply_symm_apply]
      have hsym_u1 : ((mv g hg pos).symm u1).val = target.val := by
        have := congrArg (mv g hg pos).symm hmv_u1
        simp only [Equiv.symm_apply_apply] at this
        exact congrArg Fin.val this.symm
      rw [hsym_u1, if_pos target.isLt]
      dsimp only [target]
      by_cases hlt : w1IdxVal < pos.val
      · rw [if_pos hlt, if_pos hlt, if_neg (by omega)]
      · rw [if_neg hlt, if_neg hlt, if_neg (by omega)]
    · have hhas : hasW1 = false := decide_eq_false hh1
      rw [hhas]
      simp only [Bool.not_false, ite_true]
      have hge_c : c ≤ ((mv g hg pos).symm u1).val := by
        have hmv_ge_u1 : mv g hg pos (g.symm u1) = u1 := by
          simp only [mv, Equiv.trans_apply,
            movePermFin_apply_ge q c hc_le_q _ pos (g.symm u1) (not_lt.mp hh1),
            Equiv.apply_symm_apply]
        have := congrArg (mv g hg pos).symm hmv_ge_u1
        simp only [Equiv.symm_apply_apply] at this
        rw [← this]; exact not_lt.mp hh1
      rw [if_neg (by omega)]

  dsimp only
  intro pos
  exact ⟨ha_eq pos, hb_eq pos, hu1_pos_eq pos⟩

private lemma eq3_2Bii_c_orbit (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hW2 : (WSet m).card = 2) (hR3_card : (R3Set m).card = 2)
    {u1 u2 : Rest m} (hu_ne : u1 ≠ u2) (hW_u : WSet m = {u1, u2})
    (hu1_r : ∃ r ∈ R3Set m, u1 ≤ r)
    (hu2_incomp : ∀ v ∈ U3Set m, v ≠ u2 → ¬ u2 ≤ v ∧ ¬ v ≤ u2)
    (c : ℕ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (hc_le_q : c ≤ Fintype.card (Rest m))
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (hg : g ∈ (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (g.symm u2).val < c) :
    ∑ idx : Fin c,
      Fval2Bii m ((movePermFin (Fintype.card (Rest m)) c hc_le_q ⟨(g.symm u2).val, (mem_filter.mp hg).2.2⟩ idx).trans g) ≤
    ∑ idx : Fin c,
      Gval2Bii m u1 ((movePermFin (Fintype.card (Rest m)) c hc_le_q ⟨(g.symm u2).val, (mem_filter.mp hg).2.2⟩ idx).trans g) := by
  let q := Fintype.card (Rest m)
  set Fval := Fval2Bii m
  set Gval := Gval2Bii m u1
  let Gc := (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (g.symm u2).val < c
  let mv (g : Fin q ≃ Rest m) (h : g ∈ Gc) (idx : Fin c) : Fin q ≃ Rest m :=
    (movePermFin q c hc_le_q ⟨(g.symm u2).val, (mem_filter.mp h).2.2⟩ idx).trans g
  have hmv_mem := eq3_2Bii_mv_mem m hu2_incomp c hc_le_q
  have hu1_W : u1 ∈ WSet m := by simp [hW_u]
  have hu2_W : u2 ∈ WSet m := by simp [hW_u]
  have hWR_disj := eq3_WR_disj m
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hprefix_U3 := eq3_prefix_U3 m
  have hmask_valid := eq3_mask_valid m hW2 hR3_card
  have hR2_all_in := eq3_R2_all_in m hm hthin hR3_card
  have hw_lt_lastR := eq3_w_lt_lastR m hm hthin hR3_card
  change ∑ idx : Fin c, Fval (mv g hg idx) ≤ ∑ idx : Fin c, Gval (mv g hg idx)
  obtain ⟨hg_lin, hg_c, hg_u2⟩ := mem_filter.mp hg
  let oldIdx : Fin c := ⟨(g.symm u2).val, hg_u2⟩
  -- The other c-1 elements of g[0..c-1] in order: for r < c - 1, pick `if r < oldIdx then r else r + 1`
  let other (r : Fin (c - 1)) : Rest m :=
    g ⟨if r.val < oldIdx.val then r.val else r.val + 1, by have := r.isLt; split_ifs <;> omega⟩
  have hmv_other : ∀ (pos : Fin c) (i : Fin c) (hne : i ≠ pos),
      mv g hg pos ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ =
        other ⟨if i.val < pos.val then i.val else i.val - 1, by
          have := i.isLt; have := pos.isLt; have : i.val ≠ pos.val := fun h => hne (Fin.ext h); split_ifs <;> omega⟩ := by
    intro pos i hne
    have hnev : i.val ≠ pos.val := fun h => hne (Fin.ext h)
    dsimp only [mv, other, Equiv.trans_apply]
    congr 1
    apply Fin.ext
    dsimp only [movePermFin, Equiv.coe_fn_mk]
    rw [dif_pos i.isLt, if_neg hnev]
    split_ifs <;> (try dsimp only [oldIdx] at *) <;> omega
  let hasW1 : Bool := decide ((g.symm u1).val < c)
  let w1IdxVal : ℕ :=
    if (g.symm u1).val < c then
      if (g.symm u1).val < oldIdx.val then (g.symm u1).val else (g.symm u1).val - 1
    else 0
  have hw1Idx_lt3 : w1IdxVal < 3 := by
    dsimp only [w1IdxVal]
    split_ifs with h1 h2
    · have := oldIdx.isLt; omega
    · have : (g.symm u1).val ≠ oldIdx.val := fun h =>
        hu_ne (g.symm.injective (Fin.ext h))
      omega
    · omega
  let w2M1 : Bool := decide (m 0 ≤ u2.val)
  let restM1Set : Finset (Fin (c - 1)) := univ.filter fun r => m 0 ≤ (other r).val
  let restM1 : ℕ := finsetToMask restM1Set
  have hrestM1_lt8 : restM1 < 8 := by
    have h1 := finsetToMask_lt restM1Set
    have h2 : 2 ^ (c - 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Tail gap bounds for m 0 and m 1 starting at index c!
  let tailA : ℕ :=
    if ∃ i : Fin c, m 0 ≤ (g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val then c
    else gapBound m g 0
  let qR := c - 1 - (if hasW1 then 1 else 0)
  let tailB : ℕ := if qR = 0 then gapBound m g 1 else 0
  have htailA_bd : c ≤ tailA ∧ tailA ≤ 4 := by
    dsimp only [tailA]
    split_ifs with h
    · exact ⟨le_rfl, hc4⟩
    · push Not at h
      refine ⟨(le_gapBound_iff m g 0 c).mpr ⟨hc_le_q, fun j hj => ?_⟩, by have := hb4 g 0; omega⟩
      by_contra hlt; exact h ⟨j.val, not_le.mp hlt⟩ (by simpa using hj)
  have htailB_bd : (qR = 0 → c ≤ tailB ∧ tailB ≤ 4) ∧ (qR > 0 → tailB = 0) := by
    dsimp only [tailB]
    constructor
    · intro hq0
      rw [if_pos hq0]
      refine ⟨(le_gapBound_iff m g 1 c).mpr ⟨hc_le_q, fun j hj => ?_⟩, by have := hb4 g 1; omega⟩
      by_contra hlt
      -- Every other r is in (U3Set m); if qR = 0, then every other r is u1 ∈ (WSet m), so ¬ m 1 ≤ g j!
      have hltc : j.val < c := not_le.mp hlt
      have hjU3 : g j ∈ (U3Set m) := hprefix_U3 g j (hg_c.symm ▸ hltc)
      have hjW : g j ∈ (WSet m) := by
        by_cases hju2 : g j = u2
        · exact hju2.symm ▸ hu2_W
        · have hne_old : j.val ≠ oldIdx.val := fun hEq =>
            hju2 (by have : j = ⟨oldIdx.val, lt_of_lt_of_le oldIdx.isLt hc_le_q⟩ := Fin.ext hEq
                     rw [this]; simp [oldIdx])
          -- Since qR = 0, c - 1 ≤ (if hasW1 then 1 else 0), so hasW1 = true and c = 2!
          have hhasW1 : hasW1 = true := by
            dsimp [qR] at hq0
            have := oldIdx.isLt
            cases h : hasW1
            · simp [h] at hq0; omega
            · rfl
          have hc2 : c = 2 := by dsimp [qR] at hq0; rw [hhasW1] at hq0; simp at hq0; omega
          have hu1_lt_c : (g.symm u1).val < c := decide_eq_true_eq.mp hhasW1
          have hne12 : (g.symm u1).val ≠ oldIdx.val := fun h => hu_ne (g.symm.injective (Fin.ext h))
          have hj_eq_u1 : j.val = (g.symm u1).val := by have := oldIdx.isLt; omega
          have : g j = u1 := by
            have : j = g.symm u1 := Fin.ext hj_eq_u1
            rw [this, Equiv.apply_symm_apply]
          exact this.symm ▸ hu1_W
      exact (mem_filter.mp hjW).2 hj
    · intro hqpos; rw [if_neg (by omega)]

  have hall := eq3_2Bii_ha_hb_hu1 m hm hthin hu_ne hW_u c hc4 hc_le_q g hg
  have ha_eq : ∀ pos : Fin c, gapBound m (mv g hg pos) 0 = b2iiA c w2M1 restM1 tailA pos.val :=
    fun pos => (hall pos).1
  have hb_eq : ∀ pos : Fin c, gapBound m (mv g hg pos) 1 = b2iiB c hasW1 w1IdxVal tailB pos.val :=
    fun pos => (hall pos).2.1
  have hu1_pos_eq : ∀ pos : Fin c,
      (if ((mv g hg pos).symm u1).val < c then
        g3ge (((mv g hg pos).symm u1).val + 1) (gapBound m (mv g hg pos) 0)
          (gapBound m (mv g hg pos) 1) c else 0) =
      let p1 := b2iiW1Pos1 hasW1 w1IdxVal pos.val
      if p1 = 0 then 0 else g3ge p1 (gapBound m (mv g hg pos) 0) (gapBound m (mv g hg pos) 1) c :=
    fun pos => (hall pos).2.2
  -- Prepare hypotheses for cert_k2_2Bii_in_nat!
  have hqR_le2 : qR ≤ 2 := by
    -- prefWSet m g has cardinality (if hasW1 then 2 else 1), so c - (prefWSet m g).card = qR ≤ 2!
    have hW_card : (prefWSet m g).card = 1 + (if hasW1 then 1 else 0) := by
      have hsub1 : (prefWSet m g).image (fun i : Fin (gapBound m g 2) =>
          g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩) =
          if hasW1 then {u1, u2} else {u2} := by
        ext v
        simp only [mem_image, prefWSet, mem_filter, mem_univ, true_and]
        split_ifs with hh1
        · have hlt1 : (g.symm u1).val < c := decide_eq_true_eq.mp hh1
          rw [← hW_u]
          constructor
          · rintro ⟨i, hiW, rfl⟩; exact hiW
          · intro hvW
            rw [hW_u, mem_insert, mem_singleton] at hvW
            rcases hvW with hv | hv
            · rw [hv]; exact ⟨⟨(g.symm u1).val, hg_c.symm ▸ hlt1⟩, by dsimp only; simpa [Fin.eta] using hu1_W, (congrArg g (Fin.ext rfl)).trans (Equiv.apply_symm_apply g u1)⟩
            · rw [hv]; exact ⟨⟨(g.symm u2).val, hg_c.symm ▸ hg_u2⟩, by dsimp only; simpa [Fin.eta] using hu2_W, (congrArg g (Fin.ext rfl)).trans (Equiv.apply_symm_apply g u2)⟩
        · have hge1 : ¬ (g.symm u1).val < c := by
            intro h; exact hh1 (decide_eq_true h)
          constructor
          · rintro ⟨i, hiW, rfl⟩
            rw [hW_u, mem_insert, mem_singleton] at hiW
            rcases hiW with h1 | h2
            · exfalso
              have : (g.symm u1).val = i.val := by rw [← h1, Equiv.symm_apply_apply]
              have := i.isLt; omega
            · exact mem_singleton.mpr h2
          · intro hv; rw [mem_singleton] at hv; rw [hv]
            exact ⟨⟨(g.symm u2).val, hg_c.symm ▸ hg_u2⟩, by dsimp only; simpa [Fin.eta] using hu2_W, (congrArg g (Fin.ext rfl)).trans (Equiv.apply_symm_apply g u2)⟩
      have hc_img := congrArg Finset.card hsub1
      rw [card_image_of_injective _ (fun i j hEq => (by have h' := g.injective hEq; have hv := congrArg Fin.val h'; exact Fin.ext hv))] at hc_img
      rw [hc_img]
      split_ifs <;> simp [card_pair hu_ne]
    have hv := hmask_valid g
    unfold validPrefixMask maskRCount at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hR2 := hv.1.1.2
    rw [maskWCount_finsetToMask, hW_card, hg_c] at hR2
    dsimp only [qR]
    split_ifs at hR2 ⊢ <;> omega
  have hcond_q2 : qR = 2 → hasW1 = true ∧ w1IdxVal < 2 := by
    intro hq2
    have hW_card : (prefWSet m g).card = 1 + (if hasW1 then 1 else 0) := by
      have h1 : (prefWSet m g).image (fun i : Fin (gapBound m g 2) =>
          g ⟨i.val, lt_of_lt_of_le i.isLt (gapBound_le_q m g 2)⟩) =
          if hasW1 then {u1, u2} else {u2} := by
        ext v; simp only [mem_image, prefWSet, mem_filter, mem_univ, true_and]
        split_ifs with hh1
        · have hlt1 : (g.symm u1).val < c := decide_eq_true_eq.mp hh1
          rw [← hW_u]
          constructor
          · rintro ⟨i, hiW, rfl⟩; exact hiW
          · intro hvW; rw [hW_u, mem_insert, mem_singleton] at hvW
            rcases hvW with hv | hv
            · rw [hv]; exact ⟨⟨(g.symm u1).val, hg_c.symm ▸ hlt1⟩, by dsimp only; simpa [Fin.eta] using hu1_W, (congrArg g (Fin.ext rfl)).trans (Equiv.apply_symm_apply g u1)⟩
            · rw [hv]; exact ⟨⟨(g.symm u2).val, hg_c.symm ▸ hg_u2⟩, by dsimp only; simpa [Fin.eta] using hu2_W, (congrArg g (Fin.ext rfl)).trans (Equiv.apply_symm_apply g u2)⟩
        · have hge1 : ¬ (g.symm u1).val < c := fun h => hh1 (decide_eq_true h)
          constructor
          · rintro ⟨i, hiW, rfl⟩; rw [hW_u, mem_insert, mem_singleton] at hiW
            rcases hiW with h1 | h2
            · exfalso; have : (g.symm u1).val = i.val := by rw [← h1, Equiv.symm_apply_apply]
              have := i.isLt; omega
            · exact mem_singleton.mpr h2
          · intro hv; rw [mem_singleton] at hv; rw [hv]
            exact ⟨⟨(g.symm u2).val, hg_c.symm ▸ hg_u2⟩, by dsimp only; simpa [Fin.eta] using hu2_W, (congrArg g (Fin.ext rfl)).trans (Equiv.apply_symm_apply g u2)⟩
      have hc_img := congrArg Finset.card h1
      rw [card_image_of_injective _ (fun i j hEq => (by have h' := g.injective hEq; have hv := congrArg Fin.val h'; exact Fin.ext hv))] at hc_img
      rw [hc_img]; split_ifs <;> simp [card_pair hu_ne]
    have hr2 : maskRCount (gapBound m g 2) (prefMask m g) = 2 := by
      unfold maskRCount; rw [maskWCount_finsetToMask, hW_card, hg_c]
      dsimp only [qR] at hq2; split_ifs at hq2 ⊢ <;> omega
    have h1 := hw_lt_lastR g hg_lin u1 hu1_W hu1_r hr2
    have hh1 : hasW1 = true := decide_eq_true (hg_c ▸ h1.1)
    refine ⟨hh1, ?_⟩
    -- Both elements of (R3Set m) appear in g[0..c-1] = {u2, u1, r1, r2}, and u1 < some r* in (R3Set m)!
    -- Thus in `other` (which has length 3 = {u1, r1, r2}), u1 cannot be at index 2 (last)!
    obtain ⟨r, hr, h1r⟩ := hu1_r
    have hr_in := hR2_all_in g hr2 r hr
    have hlt1r : (g.symm u1).val < (g.symm r).val :=
      Fin.lt_def.mp (lt_of_le_of_ne
        ((isLinExt_iff_symm_mono g).mp hg_lin u1 r h1r)
        (fun hEq => (disjoint_left.mp hWR_disj hu1_W) (g.symm.injective hEq ▸ hr)))
    have hr_ne_u2 : (g.symm r).val ≠ oldIdx.val := fun h =>
      (disjoint_left.mp hWR_disj hu2_W) (g.symm.injective (Fin.ext h) ▸ hr)
    have hc4' : c = 4 := by dsimp [qR] at hq2; rw [hh1] at hq2; simp at hq2; omega
    dsimp only [w1IdxVal]
    rw [if_pos (hg_c ▸ h1.1)]
    have := hr_in.1
    split_ifs <;> omega
  have hcond_allMin0 : (List.range c).all (fun pos =>
      b2iiA c w2M1 restM1 tailA pos = 0 || b2iiB c hasW1 w1IdxVal tailB pos = 0) = true := by
    rw [List.all_eq_true]
    intro pos hpos
    rw [List.mem_range] at hpos
    have hm0 := hmin0 (mv g hg ⟨pos, hpos⟩) (mem_filter.mp (hmv_mem g hg ⟨pos, hpos⟩)).1
    have hgb2 : gapBound m (mv g hg ⟨pos, hpos⟩) 2 = c := (mem_filter.mp (hmv_mem g hg ⟨pos, hpos⟩)).2.1
    rw [ha_eq ⟨pos, hpos⟩, hb_eq ⟨pos, hpos⟩, hgb2] at hm0
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hm0 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
  have htb_lt5 : tailB < 5 := by
    by_cases hq0 : qR = 0
    · have := (htailB_bd.1 hq0).2; omega
    · rw [htailB_bd.2 (Nat.pos_of_ne_zero hq0)]; omega
  have hg2 : hasW1 = true → w1IdxVal < c - 1 := by
    intro hh
    have hlt1 : (g.symm u1).val < c := decide_eq_true_eq.mp hh
    have hne12 : (g.symm u1).val ≠ oldIdx.val := fun h => hu_ne (g.symm.injective (Fin.ext h))
    dsimp only [w1IdxVal]; rw [if_pos hlt1]; split_ifs <;> omega
  have hg3 : hasW1 = false → w1IdxVal = 0 := by
    intro hh
    have hge1 : ¬ (g.symm u1).val < c := fun h => by
      dsimp only [hasW1] at hh; rw [decide_eq_true h] at hh; exact Bool.noConfusion hh
    dsimp only [w1IdxVal]; rw [if_neg hge1]
  have hcert := cert_k2_2Bii_in_nat hc1 hc4 hw1Idx_lt3 hrestM1_lt8 (by omega) htb_lt5
    hqR_le2 hg2 hg3 hcond_q2 htailA_bd htailB_bd.1 htailB_bd.2 hcond_allMin0
  -- Now equate the Fin c sums to the natSum c sums in hcert!
  have hsum_fin_nat : ∀ F : ℕ → ℕ, (∑ idx : Fin c, F idx.val) = natSum c F := by
    intro F
    rw [natSum_eq_sum_range]
    refine sum_bij (fun idx _ => idx.val) (fun idx _ => mem_range.mpr idx.isLt)
      (fun _ _ _ _ h => Fin.ext h) (fun a ha => ⟨⟨a, mem_range.mp ha⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hL : (∑ idx : Fin c, Fval (mv g hg idx)) =
      natSum c fun pos =>
        12 * c12_3 (b2iiA c w2M1 restM1 tailA pos) (b2iiB c hasW1 w1IdxVal tailB pos) c +
        9 * c23_3 (b2iiA c w2M1 restM1 tailA pos) (b2iiB c hasW1 w1IdxVal tailB pos) c := by
    rw [← hsum_fin_nat]
    refine sum_congr rfl fun idx _ => ?_
    have hgb2 : gapBound m (mv g hg idx) 2 = c := (mem_filter.mp (hmv_mem g hg idx)).2.1
    dsimp only [Fval, Fval2Bii]
    rw [ha_eq idx, hb_eq idx, hgb2]
  have hR : (∑ idx : Fin c, Gval (mv g hg idx)) =
      natSum c fun pos =>
        let p1 := b2iiW1Pos1 hasW1 w1IdxVal pos
        13 * tot3 (b2iiA c w2M1 restM1 tailA pos) (b2iiB c hasW1 w1IdxVal tailB pos) c +
        3 * (if p1 = 0 then 0 else g3ge p1 (b2iiA c w2M1 restM1 tailA pos) (b2iiB c hasW1 w1IdxVal tailB pos) c) := by
    rw [← hsum_fin_nat]
    refine sum_congr rfl fun idx _ => ?_
    have hgb2 : gapBound m (mv g hg idx) 2 = c := (mem_filter.mp (hmv_mem g hg idx)).2.1
    dsimp only [Gval, Gval2Bii]
    rw [hgb2, hu1_pos_eq idx, ha_eq idx, hb_eq idx]
  rw [hL, hR]
  exact hcert

private lemma eq3_2Bii_c (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hW2 : (WSet m).card = 2) (hR3_card : (R3Set m).card = 2)
    {u1 u2 : Rest m} (hu_ne : u1 ≠ u2) (hW_u : WSet m = {u1, u2})
    (hu1_r : ∃ r ∈ R3Set m, u1 ≤ r)
    (hu2_incomp : ∀ v ∈ U3Set m, v ≠ u2 → ¬ u2 ≤ v ∧ ¬ v ≤ u2)
    (c : ℕ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) :
    let Gc := (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (g.symm u2).val < c
    ∑ g ∈ Gc, Fval2Bii m g ≤ ∑ g ∈ Gc, Gval2Bii m u1 g := by
  let q := Fintype.card (Rest m)
  set Fval := Fval2Bii m
  set Gval := Gval2Bii m u1
  intro Gc
  by_cases hGc_empty : Gc = ∅
  · simp [hGc_empty]
  obtain ⟨g0, hg0⟩ := nonempty_iff_ne_empty.mpr hGc_empty
  have hc_le_q : c ≤ q := (mem_filter.mp hg0).2.1 ▸ gapBound_le_q m g0 2
  let mv (g : Fin q ≃ Rest m) (h : g ∈ Gc) (idx : Fin c) : Fin q ≃ Rest m :=
    (movePermFin q c hc_le_q ⟨(g.symm u2).val, (mem_filter.mp h).2.2⟩ idx).trans g
  have hmv_mem := eq3_2Bii_mv_mem m hu2_incomp c hc_le_q
  have hcard_mul : ∀ H : (Fin q ≃ Rest m) → ℕ,
      c * ∑ g ∈ Gc, H g =
        ∑ g ∈ Gc.attach, ∑ idx : Fin c, H (mv g.val g.property idx) := by
    intro H
    have h1 : c * ∑ g ∈ Gc, H g = ∑ x ∈ Gc.attach ×ˢ (univ : Finset (Fin c)), H x.1.val := by
      rw [sum_product]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
      rw [sum_attach Gc H]
    rw [h1, ← sum_product (s := Gc.attach) (t := (univ : Finset (Fin c))) (f := fun x => H (mv x.1.val x.1.property x.2))]
    symm
    refine sum_bij'
      (fun x _ => (⟨mv x.1.val x.1.property x.2, hmv_mem x.1.val x.1.property x.2⟩,
        ⟨(x.1.val.symm u2).val, (mem_filter.mp x.1.property).2.2⟩))
      (fun x _ => (⟨mv x.1.val x.1.property x.2, hmv_mem x.1.val x.1.property x.2⟩,
        ⟨(x.1.val.symm u2).val, (mem_filter.mp x.1.property).2.2⟩))
      (fun _ _ => mem_product.mpr ⟨mem_attach _ _, mem_univ _⟩)
      (fun _ _ => mem_product.mpr ⟨mem_attach _ _, mem_univ _⟩) ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro ⟨⟨g, hg⟩, idx⟩ _
      have hpos_mv : ((mv g hg idx).symm u2).val = idx.val := by
        have hAt : mv g hg idx ⟨idx.val, lt_of_lt_of_le idx.isLt hc_le_q⟩ = u2 := by
          simp only [mv, Equiv.trans_apply, movePermFin_apply_new]; simp
        have := congrArg (mv g hg idx).symm hAt
        simp only [Equiv.symm_apply_apply] at this
        exact congrArg Fin.val this.symm
      apply Prod.ext
      · apply Subtype.ext
        dsimp only [mv]
        have hfin_eq : (⟨((mv g hg idx).symm u2).val, (mem_filter.mp (hmv_mem g hg idx)).2.2⟩ : Fin c) = idx :=
          Fin.ext hpos_mv
        rw [hfin_eq, ← Equiv.trans_assoc, movePermFin_trans_self, Equiv.refl_trans]
      · exact Fin.ext hpos_mv
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < c)
  rw [hcard_mul Fval, hcard_mul Gval]
  refine sum_le_sum fun ⟨g, hg⟩ _ => ?_
  exact eq3_2Bii_c_orbit m hm hm_all hthin hW2 hR3_card hu_ne hW_u hu1_r hu2_incomp c hc1 hc4 hc_le_q g hg

private lemma eq3_case_k2_2Bii
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h12 : 2 * (linExt P).card < 3 * ltCnt (m 0) (m 1))
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hW2 : (WSet m).card = 2) (hR3_card : (R3Set m).card = 2)
    {u1 u2 : Rest m} (hu_ne : u1 ≠ u2) (hW_u : WSet m = {u1, u2})
    (hu1_r : ∃ r ∈ R3Set m, u1 ≤ r)
    (hu2_incomp : ∀ v ∈ U3Set m, v ≠ u2 → ¬ u2 ≤ v ∧ ¬ v ≤ u2) : False := by
  let q := Fintype.card (Rest m)
  set Fval := Fval2Bii m
  set Gval := Gval2Bii m u1
  have hu1_lt := eq3_hu_lt_third hno m hm hm_all hthin u1
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc12 := eq3_hc12 m hm
  have hc23 := eq3_hc23 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hsum_out := eq3_2Bii_out m hm hm_all hthin hW2 hR3_card hW_u hu1_r
  have hsum_c := eq3_2Bii_c m hm hm_all hthin hW2 hR3_card hu_ne hW_u hu1_r hu2_incomp
  have htot_sum : 12 * ltCnt (m 0) (m 1) + 9 * ltCnt (m 1) (m 2) ≤
      13 * (linExt P).card + 3 * ltCnt u1.val (m 2) := by
    rw [hc12, hc23, htot, ltCnt_rest_m2_eq m hm u1, mul_sum, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    change ∑ g ∈ linExt (Rest m), Fval g ≤ ∑ g ∈ linExt (Rest m), Gval g
    rw [← sum_filter_add_sum_filter_not (linExt (Rest m)) (fun g => gapBound m g 2 ≤ (g.symm u2).val),
      ← sum_filter_add_sum_filter_not (linExt (Rest m)) (fun g => gapBound m g 2 ≤ (g.symm u2).val)]
    refine Nat.add_le_add hsum_out ?_
    -- Partition `not (gapBound ≤ g.symm u2)` by c ∈ Icc 1 4!
    let Gin := (linExt (Rest m)).filter fun g => ¬ gapBound m g 2 ≤ (g.symm u2).val
    have hpart : ∀ H : (Fin q ≃ Rest m) → ℕ,
        ∑ g ∈ Gin, H g = ∑ c ∈ Icc 1 4,
          ∑ g ∈ (linExt (Rest m)).filter (fun g => gapBound m g 2 = c ∧ (g.symm u2).val < c), H g := by
      intro H
      rw [← sum_biUnion]
      · congr 1; ext g
        simp only [Gin, mem_biUnion, mem_Icc, mem_filter]
        constructor
        · rintro ⟨hg, hlt⟩
          have hlt' : (g.symm u2).val < gapBound m g 2 := not_le.mp hlt
          exact ⟨gapBound m g 2, ⟨by omega, by have := hb4 g 2; omega⟩, hg, rfl, hlt'⟩
        · rintro ⟨c, _, hg, rfl, hlt⟩
          exact ⟨hg, by omega⟩
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro g h1 h2
        exact hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    rw [hpart Fval, hpart Gval]
    refine sum_le_sum fun c hc => ?_
    exact hsum_c c (mem_Icc.mp hc).1 (mem_Icc.mp hc).2
  omega

private noncomputable def Fval2C (m : Fin 3 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m) : ℕ :=
  2 * c12_3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) +
  c23_3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)

private noncomputable def Gval2C (m : Fin 3 ↪ P) (g : Fin (Fintype.card (Rest m)) ≃ Rest m) : ℕ :=
  2 * tot3 (gapBound m g 0) (gapBound m g 1) (gapBound m g 2)

private noncomputable abbrev wSetC (m : Fin 3 ↪ P) (c : ℕ) (hc_le_q : c ≤ Fintype.card (Rest m))
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m) : Finset (Fin c) :=
  univ.filter fun i => g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ ∈ WSet m

private lemma eq3_wSetC_card (m : Fin 3 ↪ P) (c : ℕ) (hc_le_q : c ≤ Fintype.card (Rest m))
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m) (hg_c : gapBound m g 2 = c) :
    (wSetC m c hc_le_q g).card = (prefWSet m g).card := by
  refine card_bij (fun i _ => ⟨i.val, hg_c.symm ▸ i.isLt⟩) ?_ ?_ ?_
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro _ _ _ _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
  · intro i hi; exact ⟨⟨i.val, hg_c ▸ i.isLt⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, Fin.ext rfl⟩

private lemma eq3_2C_shuf_mem (m : Fin 3 ↪ P)
    (hWR_incomp : ∀ w ∈ WSet m, ∀ r ∈ R3Set m, ¬ w ≤ r ∧ ¬ r ≤ w)
    (p qR : ℕ) (hc_le_q : p + qR ≤ Fintype.card (Rest m)) :
    let c := p + qR
    let Gpq := (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (prefWSet m g).card = p
    let Shuf : Finset (Finset (Fin c)) := (univ : Finset (Finset (Fin c))).filter fun S => S.card = p
    ∀ g (hg : g ∈ Gpq) S (hS : S ∈ Shuf),
      (shufPermFin (Fintype.card (Rest m)) c hc_le_q (wSetC m c hc_le_q g) S
        (((eq3_wSetC_card m c hc_le_q g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans
          (mem_filter.mp hS).2.symm)).trans g ∈ Gpq := by
  let q := Fintype.card (Rest m)
  have hWR_union := eq3_WR_union m
  have hprefix_U3 := eq3_prefix_U3 m
  intro c Gpq Shuf
  have hwSet_card := eq3_wSetC_card m c hc_le_q
  let shuf (g : Fin q ≃ Rest m) (hg : g ∈ Gpq) (S : Finset (Fin c)) (hS : S ∈ Shuf) : Fin q ≃ Rest m :=
    (shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S
      (((hwSet_card g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans (mem_filter.mp hS).2.symm)).trans g
  change ∀ g (hg : g ∈ Gpq) S (hS : S ∈ Shuf), shuf g hg S hS ∈ Gpq
  intro g hg S hS
  obtain ⟨hg_lin, hg_c, hg_p⟩ := mem_filter.mp hg
  have hcard : (wSetC m c hc_le_q g).card = S.card := ((hwSet_card g hg_c).trans hg_p).trans (mem_filter.mp hS).2.symm
  have hge : ∀ k : Fin q, c ≤ k.val → shuf g hg S hS k = g k := fun k hk => by
    simp only [shuf, Equiv.trans_apply, shufPermFin_apply_ge q c hc_le_q _ _ hcard k hk]
  have hlt_U3 : ∀ k : Fin q, k.val < c → shuf g hg S hS k ∈ (U3Set m) := fun k hk => by
    simp only [shuf, Equiv.trans_apply]
    exact hprefix_U3 g _ (lt_of_lt_of_eq (shufPermFin_lt_c q c hc_le_q _ _ hcard k hk) hg_c.symm)
  have hmemW_iff : ∀ i : Fin c,
      shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ ∈ (WSet m) ↔ i ∈ S := by
    intro i
    have h1 := shufPermFin_mem_iff q c hc_le_q (wSetC m c hc_le_q g) S hcard i
    simp only [wSetC, mem_filter, mem_univ, true_and] at h1
    simpa only [shuf, Equiv.trans_apply, Fin.eta] using h1
  have hlin : shuf g hg S hS ∈ linExt (Rest m) := by
    rw [mem_linExt]
    intro i j hij
    by_contra hlt_ji
    have hji : j < i := not_le.mp hlt_ji
    have hjiv := Fin.lt_def.mp hji
    by_cases hic : i.val < c
    · have hjc : j.val < c := lt_trans hjiv hic
      let i' : Fin c := ⟨i.val, hic⟩
      let j' : Fin c := ⟨j.val, hjc⟩
      have hi_eq : (⟨i'.val, lt_of_lt_of_le i'.isLt hc_le_q⟩ : Fin q) = i := Fin.ext rfl
      have hj_eq : (⟨j'.val, lt_of_lt_of_le j'.isLt hc_le_q⟩ : Fin q) = j := Fin.ext rfl
      by_cases hiS : i' ∈ S <;> by_cases hjS : j' ∈ S
      · have hle_p := shufPermFin_mono_in q c hc_le_q (wSetC m c hc_le_q g) S hcard j' i' hjS hiS
          (Fin.le_iff_val_le_val.mpr hjiv.le)
        have hle_g := mem_linExt.mp hg_lin _ _ hij
        have hEq_p : shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S hcard j =
            shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S hcard i :=
          le_antisymm (by simpa only [hi_eq, hj_eq] using hle_p) hle_g
        exact hjiv.ne ((shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S hcard).injective hEq_p |> congrArg Fin.val)
      · -- i' ∈ S ((WSet m)), j' ∉ S ((R3Set m)): impossible since (WSet m) and (R3Set m) are incomparable!
        have hiW : shuf g hg S hS i ∈ (WSet m) := hi_eq ▸ (hmemW_iff i').mpr hiS
        have hjR : shuf g hg S hS j ∈ (R3Set m) := by
          have hU := hlt_U3 j hjc
          rw [← hWR_union] at hU
          exact (mem_union.mp hU).resolve_left (fun h => hjS ((hmemW_iff j').mp (hj_eq.symm ▸ h)))
        exact (hWR_incomp _ hiW _ hjR).1 hij
      · -- i' ∉ S ((R3Set m)), j' ∈ S ((WSet m)): impossible!
        have hjW : shuf g hg S hS j ∈ (WSet m) := hj_eq ▸ (hmemW_iff j').mpr hjS
        have hiR : shuf g hg S hS i ∈ (R3Set m) := by
          have hU := hlt_U3 i hic
          rw [← hWR_union] at hU
          exact (mem_union.mp hU).resolve_left (fun h => hiS ((hmemW_iff i').mp (hi_eq.symm ▸ h)))
        exact (hWR_incomp _ hjW _ hiR).2 hij
      · have hle_p := shufPermFin_mono_out q c hc_le_q (wSetC m c hc_le_q g) S hcard j' i' hjS hiS
          (Fin.le_iff_val_le_val.mpr hjiv.le)
        have hle_g := mem_linExt.mp hg_lin _ _ hij
        have hEq_p : shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S hcard j =
            shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S hcard i :=
          le_antisymm (by simpa only [hi_eq, hj_eq] using hle_p) hle_g
        exact hjiv.ne ((shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S hcard).injective hEq_p |> congrArg Fin.val)
    · -- c ≤ i.val
      rw [hge i (not_lt.mp hic)] at hij
      by_cases hjc : j.val < c
      · have hle_g := mem_linExt.mp hg_lin i (shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S hcard j) hij
        have hlt_j := shufPermFin_lt_c q c hc_le_q (wSetC m c hc_le_q g) S hcard j hjc
        have := Fin.le_iff_val_le_val.mp hle_g
        omega
      · rw [hge j (not_lt.mp hjc)] at hij
        have := Fin.le_iff_val_le_val.mp (mem_linExt.mp hg_lin i j hij)
        omega
  have hgb2 : gapBound m (shuf g hg S hS) 2 = c := by
    apply le_antisymm
    · by_cases hcq : c < q
      · have hle_c : m 2 ≤ (g ⟨c, hcq⟩).val := by simpa [hg_c] using gapBound_lt_q_spec m g 2 (hg_c.symm ▸ hcq)
        rw [← hge ⟨c, hcq⟩ le_rfl] at hle_c
        exact ((le_gapBound_iff m (shuf g hg S hS) 2 _).mp le_rfl).2 ⟨c, hcq⟩ hle_c
      · have := gapBound_le_q m (shuf g hg S hS) 2; omega
    · rw [le_gapBound_iff]
      refine ⟨hc_le_q, fun j hj => ?_⟩
      by_contra hlt_c
      exact (mem_filter.mp (hlt_U3 j (not_le.mp hlt_c))).2 hj
  have hwset_eq : wSetC m c hc_le_q (shuf g hg S hS) = S := by
    ext i; simp only [wSetC, mem_filter, mem_univ, true_and, hmemW_iff]
  refine mem_filter.mpr ⟨hlin, hgb2, ?_⟩
  rw [← hwSet_card _ hgb2, hwset_eq]
  exact (mem_filter.mp hS).2

private lemma eq3_2C_ha_hb (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (p qR : ℕ) (hp2 : p ≤ 2) (hq2 : qR ≤ 2) (hc_le_q : p + qR ≤ Fintype.card (Rest m))
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (hg : g ∈ (linExt (Rest m)).filter fun g => gapBound m g 2 = p + qR ∧ (prefWSet m g).card = p) :
    let c := p + qR
    let Shuf : Finset (Finset (Fin c)) := (univ : Finset (Finset (Fin c))).filter fun S => S.card = p
    let hcard_W : (wSetC m c hc_le_q g).card = p :=
      (eq3_wSetC_card m c hc_le_q g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2
    let hcard_R : (univ \ wSetC m c hc_le_q g).card = qR := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_W]; omega
    let embW := (wSetC m c hc_le_q g).orderEmbOfFin hcard_W
    let embR := (univ \ wSetC m c hc_le_q g).orderEmbOfFin hcard_R
    let wM1 : ℕ := finsetToMask (univ.filter fun k : Fin p =>
      m 0 ≤ (g ⟨(embW k).val, lt_of_lt_of_le (embW k).isLt hc_le_q⟩).val)
    let rM1 : ℕ := finsetToMask (univ.filter fun k : Fin qR =>
      m 0 ≤ (g ⟨(embR k).val, lt_of_lt_of_le (embR k).isLt hc_le_q⟩).val)
    let tailA : ℕ :=
      if ∃ i : Fin c, m 0 ≤ (g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val then c
      else gapBound m g 0
    let tailB : ℕ := if qR = 0 then gapBound m g 1 else 0
    ∀ (S : Finset (Fin c)) (hS : S ∈ Shuf),
      let g' := (shufPermFin (Fintype.card (Rest m)) c hc_le_q (wSetC m c hc_le_q g) S
        (hcard_W.trans (mem_filter.mp hS).2.symm)).trans g
      gapBound m g' 0 = c2A c wM1 rM1 tailA (finsetToMask S) ∧
      gapBound m g' 1 = c2B c tailB (finsetToMask S) := by
  let q := Fintype.card (Rest m)
  let c := p + qR
  have hc_le4 : c ≤ 4 := by omega
  let Shuf : Finset (Finset (Fin c)) := (univ : Finset (Finset (Fin c))).filter fun S => S.card = p
  let Gpq := (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (prefWSet m g).card = p
  have hwSet_card := eq3_wSetC_card m c hc_le_q
  let shuf (g : Fin q ≃ Rest m) (hg : g ∈ Gpq) (S : Finset (Fin c)) (hS : S ∈ Shuf) : Fin q ≃ Rest m :=
    (shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S
      (((hwSet_card g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans (mem_filter.mp hS).2.symm)).trans g
  have hb4 := eq3_hb4 m hm hthin
  have hprefix_U3 := eq3_prefix_U3 m
  -- Connect orbit sum over `S ∈ Shuf` to `cert_k2_2C`!
  obtain ⟨_, hg_c, hg_p⟩ := mem_filter.mp hg
  have hcard_W : (wSetC m c hc_le_q g).card = p := (hwSet_card g hg_c).trans hg_p
  have hcard_R : (univ \ wSetC m c hc_le_q g).card = qR := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_W]; omega
  let embW := (wSetC m c hc_le_q g).orderEmbOfFin hcard_W
  let embR := (univ \ wSetC m c hc_le_q g).orderEmbOfFin hcard_R
  let wM1Set : Finset (Fin p) := univ.filter fun k => m 0 ≤ (g ⟨(embW k).val, lt_of_lt_of_le (embW k).isLt hc_le_q⟩).val
  let rM1Set : Finset (Fin qR) := univ.filter fun k => m 0 ≤ (g ⟨(embR k).val, lt_of_lt_of_le (embR k).isLt hc_le_q⟩).val
  let wM1 : ℕ := finsetToMask wM1Set
  let rM1 : ℕ := finsetToMask rM1Set
  have hwM1_lt4 : wM1 < 4 := lt_of_lt_of_le (finsetToMask_lt wM1Set) (Nat.pow_le_pow_right (by decide) hp2)
  have hrM1_lt4 : rM1 < 4 := lt_of_lt_of_le (finsetToMask_lt rM1Set) (Nat.pow_le_pow_right (by decide) hq2)
  let tailA : ℕ :=
    if ∃ i : Fin c, m 0 ≤ (g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val then c
    else gapBound m g 0
  let tailB : ℕ := if qR = 0 then gapBound m g 1 else 0
  have htailA_bd : c ≤ tailA ∧ tailA ≤ 4 := by
    dsimp only [tailA]
    split_ifs with h
    · exact ⟨le_rfl, hc_le4⟩
    · push Not at h
      refine ⟨(le_gapBound_iff m g 0 c).mpr ⟨hc_le_q, fun j hj => ?_⟩, by have := hb4 g 0; omega⟩
      by_contra hlt; exact h ⟨j.val, not_le.mp hlt⟩ (by simpa using hj)
  have htailB_bd : (qR = 0 → c ≤ tailB ∧ tailB ≤ 4) ∧ (qR > 0 → tailB = 0) := by
    dsimp only [tailB]
    constructor
    · intro hq0
      rw [if_pos hq0]
      refine ⟨(le_gapBound_iff m g 1 c).mpr ⟨hc_le_q, fun j hj => ?_⟩, by have := hb4 g 1; omega⟩
      by_contra hlt
      have hjc : j.val < c := not_le.mp hlt
      have hcomp0 : (univ \ wSetC m c hc_le_q g).card = 0 := hcard_R.trans hq0
      have hjW : ⟨j.val, hjc⟩ ∈ wSetC m c hc_le_q g := by
        by_contra hnot
        have hmem : (⟨j.val, hjc⟩ : Fin c) ∈ univ \ wSetC m c hc_le_q g := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
        exact absurd (card_pos.mpr ⟨_, hmem⟩) (by omega)
      have hjW' : g j ∈ (WSet m) := by simpa [wSetC] using (mem_filter.mp hjW).2
      exact (mem_filter.mp hjW').2 hj
    · intro hqpos; rw [if_neg (by omega)]

  have hshuf_idx : ∀ (S : Finset (Fin c)) (hS : S ∈ Shuf) (i : Fin c),
      let hcard : (wSetC m c hc_le_q g).card = S.card := hcard_W.trans (mem_filter.mp hS).2.symm
      ((hiS : i ∈ S) → shufWIndex (finsetToMask S) i.val < p ∧
        shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ =
          g ⟨(embW ⟨shufWIndex (finsetToMask S) i.val, by
            have hlt : shufWIndex (finsetToMask S) i.val < S.card := by
              unfold shufWIndex; rw [natSum_eq_sum_range]
              have hsub : ((range i.val).filter (fun r => maskHas (finsetToMask S) r = true)).image
                  (fun r => if h : r < c then ⟨r, h⟩ else i) ⊆ S.erase i := by
                intro x hx; obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
                obtain ⟨hri, hbit⟩ := mem_filter.mp hr
                have hrc : r < c := lt_trans (mem_range.mp hri) i.isLt
                rw [dif_pos hrc]
                rw [maskHas_finsetToMask S r hrc, decide_eq_true_eq] at hbit
                exact mem_erase.mpr ⟨fun h => (mem_range.mp hri).ne (congrArg Fin.val h), hbit⟩
              have hc1 := card_le_card hsub
              have hSpos : 0 < S.card := card_pos.mpr ⟨i, hiS⟩
              rw [card_erase_of_mem hiS, card_image_of_injOn] at hc1
              · have hsum_eq : ∑ r ∈ range i.val, (if maskHas (finsetToMask S) r then 1 else 0) =
                    ((range i.val).filter fun r => maskHas (finsetToMask S) r = true).card := by
                  rw [Finset.card_filter]
                omega
              · intro r₁ hr₁ r₂ hr₂ hEq
                rw [mem_coe, mem_filter, mem_range] at hr₁ hr₂
                dsimp only at hEq
                rw [dif_pos (lt_trans hr₁.1 i.isLt), dif_pos (lt_trans hr₂.1 i.isLt)] at hEq
                exact congrArg Fin.val hEq
            exact (mem_filter.mp hS).2 ▸ hlt⟩).val, lt_of_lt_of_le (Fin.isLt _) hc_le_q⟩) ∧
      ((hniS : i ∉ S) → shufRIndex (finsetToMask S) i.val < qR ∧
        shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ =
          g ⟨(embR ⟨shufRIndex (finsetToMask S) i.val, by
            have hlt : shufRIndex (finsetToMask S) i.val < (univ \ S).card := by
              unfold shufRIndex; rw [natSum_eq_sum_range]
              have hmem : i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hniS⟩
              have hsub : ((range i.val).filter (fun r => (!maskHas (finsetToMask S) r) = true)).image
                  (fun r => if h : r < c then ⟨r, h⟩ else i) ⊆ (univ \ S).erase i := by
                intro x hx; obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
                obtain ⟨hri, hbit⟩ := mem_filter.mp hr
                have hrc : r < c := lt_trans (mem_range.mp hri) i.isLt
                rw [dif_pos hrc]
                rw [maskHas_finsetToMask S r hrc, Bool.not_eq_true', decide_eq_false_iff_not] at hbit
                exact mem_erase.mpr ⟨fun h => (mem_range.mp hri).ne (congrArg Fin.val h),
                  mem_sdiff.mpr ⟨mem_univ _, hbit⟩⟩
              have hc1 := card_le_card hsub
              have hUpos : 0 < (univ \ S).card := card_pos.mpr ⟨i, hmem⟩
              rw [card_erase_of_mem hmem, card_image_of_injOn] at hc1
              · have hsum_eq : ∑ r ∈ range i.val, (if !maskHas (finsetToMask S) r then 1 else 0) =
                    ((range i.val).filter fun r => (!maskHas (finsetToMask S) r) = true).card := by
                  rw [Finset.card_filter]
                omega
              · intro r₁ hr₁ r₂ hr₂ hEq
                rw [mem_coe, mem_filter, mem_range] at hr₁ hr₂
                dsimp only at hEq
                rw [dif_pos (lt_trans hr₁.1 i.isLt), dif_pos (lt_trans hr₂.1 i.isLt)] at hEq
                exact congrArg Fin.val hEq
            have huc : (univ \ S).card = qR := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (mem_filter.mp hS).2]; omega
            exact huc ▸ hlt⟩).val, lt_of_lt_of_le (Fin.isLt _) hc_le_q⟩) := by
    intro S hS i hcard
    have hrank : ∀ (T : Finset (Fin c)) (mT : ℕ) (hmT : T.card = mT) (a : Fin c) (ha : a ∈ T),
        let k := Classical.choose (show ∃ k : Fin mT, T.orderEmbOfFin hmT k = a from by
          rw [← Set.mem_range, range_orderEmbOfFin]; exact ha)
        k.val = (T.filter fun x => x < a).card := by
      intro T mT hmT a ha k
      have hk : T.orderEmbOfFin hmT k = a := Classical.choose_spec (show ∃ k : Fin mT,
        T.orderEmbOfFin hmT k = a from by rw [← Set.mem_range, range_orderEmbOfFin]; exact ha)
      have hbij : (T.filter fun x => x < a).card = (range k.val).card := by
        refine card_bij (fun x hx => (Classical.choose (show ∃ j, T.orderEmbOfFin hmT j = x from by
          rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp hx).1)).val) ?_ ?_ ?_
        · intro x hx
          let hex : ∃ j, T.orderEmbOfFin hmT j = x := by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp hx).1
          have hj : T.orderEmbOfFin hmT (Classical.choose hex) = x := Classical.choose_spec hex
          have hlt : T.orderEmbOfFin hmT (Classical.choose hex) < T.orderEmbOfFin hmT k := by
            rw [hj, hk]; exact (mem_filter.mp hx).2
          exact mem_range.mpr (Fin.lt_def.mp ((T.orderEmbOfFin hmT).lt_iff_lt.mp hlt))
        · intro x₁ hx₁ x₂ hx₂ hEq
          have hj₁ := Classical.choose_spec (show ∃ j, T.orderEmbOfFin hmT j = x₁ from by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp hx₁).1)
          have hj₂ := Classical.choose_spec (show ∃ j, T.orderEmbOfFin hmT j = x₂ from by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp hx₂).1)
          rw [← hj₁, ← hj₂, Fin.ext hEq]
        · intro r hr
          rw [mem_range] at hr
          let j : Fin mT := ⟨r, lt_trans hr k.isLt⟩
          have hj_mem : T.orderEmbOfFin hmT j ∈ T.filter fun x => x < a := by
            refine mem_filter.mpr ⟨orderEmbOfFin_mem T hmT j, ?_⟩
            rw [← hk]; exact (T.orderEmbOfFin hmT).strictMono (Fin.lt_def.mpr hr)
          refine ⟨T.orderEmbOfFin hmT j, hj_mem, ?_⟩
          have hj_ch := Classical.choose_spec (show ∃ j', T.orderEmbOfFin hmT j' = T.orderEmbOfFin hmT j from by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp hj_mem).1)
          exact congrArg Fin.val ((T.orderEmbOfFin hmT).injective hj_ch)
      rw [hbij, card_range]
    constructor
    · intro hiS
      have hidx_eq : shufWIndex (finsetToMask S) i.val = (S.filter fun x => x < i).card := by
        unfold shufWIndex; rw [natSum_eq_sum_range, ← Finset.card_filter]
        refine card_bij (fun r hr => ⟨r, lt_trans (mem_range.mp (mem_filter.mp hr).1) i.isLt⟩) ?_ ?_ ?_
        · intro r hr
          obtain ⟨hri, hbit⟩ := mem_filter.mp hr
          have hrc : r < c := lt_trans (mem_range.mp hri) i.isLt
          rw [maskHas_finsetToMask S r hrc, decide_eq_true_eq] at hbit
          exact mem_filter.mpr ⟨hbit, Fin.lt_def.mpr (mem_range.mp hri)⟩
        · intro _ _ _ _ h; exact congrArg Fin.val h
        · intro x hx
          obtain ⟨hxS, hxi⟩ := mem_filter.mp hx
          refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr (Fin.lt_def.mp hxi), ?_⟩, Fin.eta x _⟩
          rw [maskHas_finsetToMask S x.val x.isLt, decide_eq_true_eq]; exact hxS
      have hlt : shufWIndex (finsetToMask S) i.val < p := by
        rw [hidx_eq, ← (mem_filter.mp hS).2]
        exact card_lt_card ⟨filter_subset _ _, fun hsub =>
          lt_irrefl i (mem_filter.mp (hsub hiS)).2⟩
      refine ⟨hlt, ?_⟩
      dsimp only [shuf, Equiv.trans_apply]
      congr 1; apply Fin.ext
      rw [shufPermFin_apply, dif_pos i.isLt]
      dsimp only
      rw [shufInner_in (wSetC m c hc_le_q g) S hcard i hiS]
      have hk := hrank S (wSetC m c hc_le_q g).card hcard.symm i hiS
      dsimp only at hk
      set k := Classical.choose (show ∃ k, S.orderEmbOfFin hcard.symm k = i from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact hiS)
      have hk_val : k.val = shufWIndex (finsetToMask S) i.val := hk.trans hidx_eq.symm
      change ((wSetC m c hc_le_q g).orderEmbOfFin rfl k).val = ((wSetC m c hc_le_q g).orderEmbOfFin hcard_W ⟨shufWIndex (finsetToMask S) i.val, hlt⟩).val
      have hcast : k = (⟨shufWIndex (finsetToMask S) i.val, hlt⟩ : Fin p).cast hcard_W.symm := Fin.ext hk_val
      rw [hcast, orderEmbOfFin_cast_rfl]
    · intro hniS
      have hi_comp : i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hniS⟩
      have hidx_eq : shufRIndex (finsetToMask S) i.val = ((univ \ S).filter fun x => x < i).card := by
        unfold shufRIndex; rw [natSum_eq_sum_range, ← Finset.card_filter]
        refine card_bij (fun r hr => ⟨r, lt_trans (mem_range.mp (mem_filter.mp hr).1) i.isLt⟩) ?_ ?_ ?_
        · intro r hr
          obtain ⟨hri, hbit⟩ := mem_filter.mp hr
          have hrc : r < c := lt_trans (mem_range.mp hri) i.isLt
          rw [maskHas_finsetToMask S r hrc, Bool.not_eq_true', decide_eq_false_iff_not] at hbit
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hbit⟩, Fin.lt_def.mpr (mem_range.mp hri)⟩
        · intro _ _ _ _ h; exact congrArg Fin.val h
        · intro x hx
          obtain ⟨hxS, hxi⟩ := mem_filter.mp hx
          refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr (Fin.lt_def.mp hxi), ?_⟩, Fin.eta x _⟩
          rw [maskHas_finsetToMask S x.val x.isLt, Bool.not_eq_true', decide_eq_false_iff_not]
          exact (mem_sdiff.mp hxS).2
      have huc : (univ \ S).card = qR := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (mem_filter.mp hS).2]; omega
      have hlt : shufRIndex (finsetToMask S) i.val < qR := by
        rw [hidx_eq, ← huc]
        exact card_lt_card ⟨filter_subset _ _, fun hsub =>
          lt_irrefl i (mem_filter.mp (hsub hi_comp)).2⟩
      refine ⟨hlt, ?_⟩
      dsimp only [shuf, Equiv.trans_apply]
      congr 1; apply Fin.ext
      rw [shufPermFin_apply, dif_pos i.isLt]
      dsimp only
      rw [shufInner_out (wSetC m c hc_le_q g) S hcard i hniS]
      have hcomp := card_compl_finset_eq (wSetC m c hc_le_q g) S hcard
      have hk := hrank (univ \ S) (univ \ wSetC m c hc_le_q g).card hcomp.symm i hi_comp
      dsimp only at hk
      set k := Classical.choose (show ∃ k, (univ \ S).orderEmbOfFin hcomp.symm k = i from by
        rw [← Set.mem_range, range_orderEmbOfFin]; exact hi_comp)
      have hk_val : k.val = shufRIndex (finsetToMask S) i.val := hk.trans hidx_eq.symm
      change ((univ \ wSetC m c hc_le_q g).orderEmbOfFin rfl k).val =
        ((univ \ wSetC m c hc_le_q g).orderEmbOfFin hcard_R ⟨shufRIndex (finsetToMask S) i.val, hlt⟩).val
      have hcast : k = (⟨shufRIndex (finsetToMask S) i.val, hlt⟩ : Fin qR).cast hcard_R.symm := Fin.ext hk_val
      rw [hcast, orderEmbOfFin_cast_rfl]

  have ha2C_eq : ∀ (S : Finset (Fin c)) (hS : S ∈ Shuf),
      gapBound m (shuf g hg S hS) 0 = c2A c wM1 rM1 tailA (finsetToMask S) := by
    intro S hS
    let fA : ℕ → Bool := fun i =>
      if maskHas (finsetToMask S) i then maskHas wM1 (shufWIndex (finsetToMask S) i)
      else maskHas rM1 (shufRIndex (finsetToMask S) i)
    have hfA_eq : ∀ i : Fin c,
        fA i.val = decide (m 0 ≤ (shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val) := by
      intro i
      dsimp only [fA]
      rw [maskHas_finsetToMask S i.val i.isLt]
      by_cases hiS : i ∈ S
      · rw [decide_eq_true hiS, if_pos rfl]
        obtain ⟨hlt, hEq⟩ := (hshuf_idx S hS i).1 hiS
        rw [maskHas_finsetToMask wM1Set _ hlt, hEq]
        simp [wM1Set]
      · rw [decide_eq_false hiS, if_neg (by decide)]
        obtain ⟨hlt, hEq⟩ := (hshuf_idx S hS i).2 hiS
        rw [maskHas_finsetToMask rM1Set _ hlt, hEq]
        simp [rM1Set]
    change gapBound m (shuf g hg S hS) 0 = firstBit c fA tailA
    by_cases hexA : ∃ i : Fin c, fA i.val = true
    · let T := (univ : Finset (Fin c)).filter fun i => fA i.val = true
      have hTne : T.Nonempty := by obtain ⟨i, hi⟩ := hexA; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      let i0 := T.min' hTne
      have hi0_true : fA i0.val = true := (mem_filter.mp (min'_mem T hTne)).2
      have hi0_min : ∀ j < i0.val, fA j = false := by
        intro j hj
        by_contra hnt
        have htr : fA j = true := by cases h : fA j <;> simp_all
        have hle := min'_le T ⟨j, lt_trans hj i0.isLt⟩ (mem_filter.mpr ⟨mem_univ _, htr⟩)
        exact not_lt_of_ge (Fin.le_iff_val_le_val.mp hle) hj
      rw [(firstBit_spec hc_le4 fA tailA).2.1 i0.val i0.isLt hi0_true hi0_min]
      apply le_antisymm
      · have hle0 : m 0 ≤ (shuf g hg S hS ⟨i0.val, lt_of_lt_of_le i0.isLt hc_le_q⟩).val := by
          rw [hfA_eq i0, decide_eq_true_eq] at hi0_true; exact hi0_true
        exact ((le_gapBound_iff m (shuf g hg S hS) 0 _).mp le_rfl).2 _ hle0
      · rw [le_gapBound_iff]
        refine ⟨le_trans i0.isLt.le hc_le_q, fun j hj => ?_⟩
        by_contra hlt
        have hjc : j.val < c := lt_trans (not_le.mp hlt) i0.isLt
        have htr : fA j.val = true := by have := hfA_eq ⟨j.val, hjc⟩; simpa [hj] using this
        have hfls := hi0_min j.val (not_le.mp hlt)
        rw [htr] at hfls; exact Bool.noConfusion hfls
    · push Not at hexA
      have hallF : ∀ i < c, fA i = false := fun i hi =>
        Bool.eq_false_iff.mpr (hexA ⟨i, hi⟩)
      rw [(firstBit_spec hc_le4 fA tailA).2.2 hallF]
      have hcard := hcard_W.trans (mem_filter.mp hS).2.symm
      have hnone_g : ¬ ∃ i : Fin c, m 0 ≤ (g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val := by
        rintro ⟨i, hi⟩
        let j := (shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S hcard).symm ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩
        have hjc : j.val < c := by
          by_contra hge
          have heq : (⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ : Fin q) = j :=
            (Equiv.apply_symm_apply _ _).symm.trans (shufPermFin_apply_ge q c hc_le_q (wSetC m c hc_le_q g) S hcard j (not_lt.mp hge))
          have := i.isLt; have := congrArg Fin.val heq; dsimp only at this; omega
        have hshj : shuf g hg S hS j = g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ := by
          simp [shuf, j]
        have htr : fA j.val = true := by
          have := hfA_eq ⟨j.val, hjc⟩
          rw [this, decide_eq_true_eq]
          have : (⟨j.val, lt_of_lt_of_le hjc hc_le_q⟩ : Fin q) = j := Fin.ext rfl
          rw [this, hshj]; exact hi
        exact Bool.noConfusion ((hallF j.val hjc).symm.trans htr)
      have hta : tailA = gapBound m g 0 := if_neg hnone_g
      rw [hta]
      apply le_antisymm
      · rw [le_gapBound_iff]
        refine ⟨gapBound_le_q m (shuf g hg S hS) 0, fun j hj => ?_⟩
        have hjc : c ≤ j.val := by
          by_contra hlt; exact hnone_g ⟨⟨j.val, not_le.mp hlt⟩, by simpa using hj⟩
        have hshj : shuf g hg S hS j = g j := by
          simp only [shuf, Equiv.trans_apply, shufPermFin_apply_ge q c hc_le_q _ _ hcard j hjc]
        exact ((le_gapBound_iff m (shuf g hg S hS) 0 _).mp le_rfl).2 j (hshj.symm ▸ hj)
      · rw [le_gapBound_iff]
        refine ⟨gapBound_le_q m g 0, fun j hj => ?_⟩
        have hjc : c ≤ j.val := by
          by_contra hlt
          have htr : fA j.val = true := by have := hfA_eq ⟨j.val, not_le.mp hlt⟩; simpa [hj] using this
          exact Bool.noConfusion ((hallF j.val (not_le.mp hlt)).symm.trans htr)
        have hshj : shuf g hg S hS j = g j := by
          simp only [shuf, Equiv.trans_apply, shufPermFin_apply_ge q c hc_le_q _ _ hcard j hjc]
        exact ((le_gapBound_iff m g 0 _).mp le_rfl).2 j (hshj ▸ hj)
  have hb2C_eq : ∀ (S : Finset (Fin c)) (hS : S ∈ Shuf),
      gapBound m (shuf g hg S hS) 1 = c2B c tailB (finsetToMask S) := by
    intro S hS
    let fB : ℕ → Bool := fun i => !maskHas (finsetToMask S) i
    have hcard := hcard_W.trans (mem_filter.mp hS).2.symm
    have hfB_eq : ∀ i : Fin c,
        fB i.val = decide (m 1 ≤ (shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val) := by
      intro i
      dsimp only [fB]
      rw [maskHas_finsetToMask S i.val i.isLt]
      have hmemW_iff : shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ ∈ (WSet m) ↔ i ∈ S := by
        have h1 := shufPermFin_mem_iff q c hc_le_q (wSetC m c hc_le_q g) S hcard i
        simp only [wSetC, mem_filter, mem_univ, true_and] at h1
        simpa only [shuf, Equiv.trans_apply, Fin.eta] using h1
      have hU3 : shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ ∈ (U3Set m) := by
        simp only [shuf, Equiv.trans_apply]
        exact hprefix_U3 g _ (lt_of_lt_of_eq (shufPermFin_lt_c q c hc_le_q _ _ hcard _ i.isLt) hg_c.symm)
      by_cases hiS : i ∈ S
      · rw [decide_eq_true hiS, Bool.not_true,
          decide_eq_false (mem_filter.mp (hmemW_iff.mpr hiS)).2]
      · rw [decide_eq_false hiS, Bool.not_false]
        have hnotW : shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩ ∉ (WSet m) := fun h =>
          hiS (hmemW_iff.mp h)
        have hle1 : m 1 ≤ (shuf g hg S hS ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val := by
          by_contra hnot; exact hnotW (mem_filter.mpr ⟨hU3, hnot⟩)
        rw [decide_eq_true hle1]
    change gapBound m (shuf g hg S hS) 1 = firstBit c fB tailB
    by_cases hq0 : qR = 0
    · have hallF : ∀ i < c, fB i = false := by
        intro i hi
        have hcomp0 : (univ \ S).card = 0 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (mem_filter.mp hS).2]; omega
        have hiS : (⟨i, hi⟩ : Fin c) ∈ S := by
          by_contra hnot
          exact absurd ((card_pos (s := univ \ S)).mpr ⟨⟨i, hi⟩, mem_sdiff.mpr ⟨mem_univ _, hnot⟩⟩) (by omega)
        dsimp only [fB]; rw [maskHas_finsetToMask S i hi, decide_eq_true hiS]; rfl
      rw [(firstBit_spec hc_le4 fB tailB).2.2 hallF]
      have htb : tailB = gapBound m g 1 := if_pos hq0
      have hc_le_b : c ≤ gapBound m g 1 := htb ▸ (htailB_bd.1 hq0).1
      rw [htb]
      apply le_antisymm
      · rw [le_gapBound_iff]
        refine ⟨gapBound_le_q m (shuf g hg S hS) 1, fun j hj => ?_⟩
        have hjc : c ≤ j.val := ((le_gapBound_iff m g 1 c).mp hc_le_b).2 j hj
        have hshj : shuf g hg S hS j = g j := by
          simp only [shuf, Equiv.trans_apply, shufPermFin_apply_ge q c hc_le_q _ _ hcard j hjc]
        exact ((le_gapBound_iff m (shuf g hg S hS) 1 _).mp le_rfl).2 j (hshj.symm ▸ hj)
      · rw [le_gapBound_iff]
        refine ⟨gapBound_le_q m g 1, fun j hj => ?_⟩
        have hjc : c ≤ j.val := by
          by_contra hlt
          have htr : fB j.val = true := by have := hfB_eq ⟨j.val, not_le.mp hlt⟩; simpa [hj] using this
          exact Bool.noConfusion ((hallF j.val (not_le.mp hlt)).symm.trans htr)
        have hshj : shuf g hg S hS j = g j := by
          simp only [shuf, Equiv.trans_apply, shufPermFin_apply_ge q c hc_le_q _ _ hcard j hjc]
        exact ((le_gapBound_iff m g 1 _).mp le_rfl).2 j (hshj ▸ hj)
    · have hcomp_pos : 0 < (univ \ S).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, (mem_filter.mp hS).2]; omega
      obtain ⟨i1, hi1⟩ := card_pos.mp hcomp_pos
      have hi1_true : fB i1.val = true := by
        dsimp only [fB]; rw [maskHas_finsetToMask S i1.val i1.isLt,
          decide_eq_false (mem_sdiff.mp hi1).2]; rfl
      let T := (univ : Finset (Fin c)).filter fun i => fB i.val = true
      have hTne : T.Nonempty := ⟨i1, mem_filter.mpr ⟨mem_univ _, hi1_true⟩⟩
      let i0 := T.min' hTne
      have hi0_true : fB i0.val = true := (mem_filter.mp (min'_mem T hTne)).2
      have hi0_min : ∀ j < i0.val, fB j = false := by
        intro j hj
        by_contra hnt
        have htr : fB j = true := by cases h : fB j <;> simp_all
        have hle := min'_le T ⟨j, lt_trans hj i0.isLt⟩ (mem_filter.mpr ⟨mem_univ _, htr⟩)
        exact not_lt_of_ge (Fin.le_iff_val_le_val.mp hle) hj
      rw [(firstBit_spec hc_le4 fB tailB).2.1 i0.val i0.isLt hi0_true hi0_min]
      apply le_antisymm
      · have hle1 : m 1 ≤ (shuf g hg S hS ⟨i0.val, lt_of_lt_of_le i0.isLt hc_le_q⟩).val := by
          rw [hfB_eq i0, decide_eq_true_eq] at hi0_true; exact hi0_true
        exact ((le_gapBound_iff m (shuf g hg S hS) 1 _).mp le_rfl).2 _ hle1
      · rw [le_gapBound_iff]
        refine ⟨le_trans i0.isLt.le hc_le_q, fun j hj => ?_⟩
        by_contra hlt
        have hjc : j.val < c := lt_trans (not_le.mp hlt) i0.isLt
        have htr : fB j.val = true := by have := hfB_eq ⟨j.val, hjc⟩; simpa [hj] using this
        have hfls := hi0_min j.val (not_le.mp hlt)
        rw [htr] at hfls; exact Bool.noConfusion hfls

  dsimp only
  intro S hS
  exact ⟨ha2C_eq S hS, hb2C_eq S hS⟩

private lemma eq3_2C_pq_orbit (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hWR_incomp : ∀ w ∈ WSet m, ∀ r ∈ R3Set m, ¬ w ≤ r ∧ ¬ r ≤ w)
    (p qR : ℕ) (hp2 : p ≤ 2) (hq2 : qR ≤ 2) (hc_le_q : p + qR ≤ Fintype.card (Rest m))
    (g : Fin (Fintype.card (Rest m)) ≃ Rest m)
    (hg : g ∈ (linExt (Rest m)).filter fun g => gapBound m g 2 = p + qR ∧ (prefWSet m g).card = p) :
    let c := p + qR
    let Shuf : Finset (Finset (Fin c)) := (univ : Finset (Finset (Fin c))).filter fun S => S.card = p
    ∑ S ∈ Shuf.attach,
      Fval2C m ((shufPermFin (Fintype.card (Rest m)) c hc_le_q (wSetC m c hc_le_q g) S.val
        (((eq3_wSetC_card m c hc_le_q g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans
          (mem_filter.mp S.property).2.symm)).trans g) ≤
    ∑ S ∈ Shuf.attach,
      Gval2C m ((shufPermFin (Fintype.card (Rest m)) c hc_le_q (wSetC m c hc_le_q g) S.val
        (((eq3_wSetC_card m c hc_le_q g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans
          (mem_filter.mp S.property).2.symm)).trans g) := by
  let q := Fintype.card (Rest m)
  set Fval := Fval2C m
  set Gval := Gval2C m
  intro c Shuf
  have hc_le4 : c ≤ 4 := by omega
  let Gpq := (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (prefWSet m g).card = p
  have hwSet_card := eq3_wSetC_card m c hc_le_q
  let shuf (g : Fin q ≃ Rest m) (hg : g ∈ Gpq) (S : Finset (Fin c)) (hS : S ∈ Shuf) : Fin q ≃ Rest m :=
    (shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S
      (((hwSet_card g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans (mem_filter.mp hS).2.symm)).trans g
  have hshuf_mem := eq3_2C_shuf_mem m hWR_incomp p qR hc_le_q
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  change ∑ S ∈ Shuf.attach, Fval (shuf g hg S.val S.property) ≤
    ∑ S ∈ Shuf.attach, Gval (shuf g hg S.val S.property)
  -- Connect orbit sum over `S ∈ Shuf` to `cert_k2_2C`!
  obtain ⟨_, hg_c, hg_p⟩ := mem_filter.mp hg
  have hcard_W : (wSetC m c hc_le_q g).card = p := (hwSet_card g hg_c).trans hg_p
  have hcard_R : (univ \ wSetC m c hc_le_q g).card = qR := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_W]; omega
  let embW := (wSetC m c hc_le_q g).orderEmbOfFin hcard_W
  let embR := (univ \ wSetC m c hc_le_q g).orderEmbOfFin hcard_R
  let wM1Set : Finset (Fin p) := univ.filter fun k => m 0 ≤ (g ⟨(embW k).val, lt_of_lt_of_le (embW k).isLt hc_le_q⟩).val
  let rM1Set : Finset (Fin qR) := univ.filter fun k => m 0 ≤ (g ⟨(embR k).val, lt_of_lt_of_le (embR k).isLt hc_le_q⟩).val
  let wM1 : ℕ := finsetToMask wM1Set
  let rM1 : ℕ := finsetToMask rM1Set
  have hwM1_lt4 : wM1 < 4 := lt_of_lt_of_le (finsetToMask_lt wM1Set) (Nat.pow_le_pow_right (by decide) hp2)
  have hrM1_lt4 : rM1 < 4 := lt_of_lt_of_le (finsetToMask_lt rM1Set) (Nat.pow_le_pow_right (by decide) hq2)
  let tailA : ℕ :=
    if ∃ i : Fin c, m 0 ≤ (g ⟨i.val, lt_of_lt_of_le i.isLt hc_le_q⟩).val then c
    else gapBound m g 0
  let tailB : ℕ := if qR = 0 then gapBound m g 1 else 0
  have htailA_bd : c ≤ tailA ∧ tailA ≤ 4 := by
    dsimp only [tailA]
    split_ifs with h
    · exact ⟨le_rfl, hc_le4⟩
    · push Not at h
      refine ⟨(le_gapBound_iff m g 0 c).mpr ⟨hc_le_q, fun j hj => ?_⟩, by have := hb4 g 0; omega⟩
      by_contra hlt; exact h ⟨j.val, not_le.mp hlt⟩ (by simpa using hj)
  have htailB_bd : (qR = 0 → c ≤ tailB ∧ tailB ≤ 4) ∧ (qR > 0 → tailB = 0) := by
    dsimp only [tailB]
    constructor
    · intro hq0
      rw [if_pos hq0]
      refine ⟨(le_gapBound_iff m g 1 c).mpr ⟨hc_le_q, fun j hj => ?_⟩, by have := hb4 g 1; omega⟩
      by_contra hlt
      have hjc : j.val < c := not_le.mp hlt
      have hcomp0 : (univ \ wSetC m c hc_le_q g).card = 0 := hcard_R.trans hq0
      have hjW : ⟨j.val, hjc⟩ ∈ wSetC m c hc_le_q g := by
        by_contra hnot
        have hmem : (⟨j.val, hjc⟩ : Fin c) ∈ univ \ wSetC m c hc_le_q g := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
        exact absurd (card_pos.mpr ⟨_, hmem⟩) (by omega)
      have hjW' : g j ∈ (WSet m) := by simpa [wSetC] using (mem_filter.mp hjW).2
      exact (mem_filter.mp hjW').2 hj
    · intro hqpos; rw [if_neg (by omega)]

  have hall := eq3_2C_ha_hb m hm hthin p qR hp2 hq2 hc_le_q g hg
  have ha2C_eq : ∀ (S : Finset (Fin c)) (hS : S ∈ Shuf),
      gapBound m (shuf g hg S hS) 0 = c2A c wM1 rM1 tailA (finsetToMask S) :=
    fun S hS => (hall S hS).1
  have hb2C_eq : ∀ (S : Finset (Fin c)) (hS : S ∈ Shuf),
      gapBound m (shuf g hg S hS) 1 = c2B c tailB (finsetToMask S) :=
    fun S hS => (hall S hS).2
  -- Relate shufMasks c p to Shuf and apply cert_k2_2C_nat!
  -- Relate shufMasks c p to Shuf via finsetToMask!
  have hmasks_nodup : (shufMasks c p).Nodup := (List.nodup_range).filter _
  have hmasks_bij : ∀ (F : ℕ → ℕ),
      (shufMasks c p).foldl (fun acc mask => acc + F mask) 0 =
        ∑ S ∈ Shuf, F (finsetToMask S) := by
    intro F
    rw [foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ hmasks_nodup]
    symm
    refine sum_bij (fun S _ => finsetToMask S) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS
      rw [List.mem_toFinset]
      unfold shufMasks
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq, maskWCount_finsetToMask]
      exact ⟨finsetToMask_lt S, (mem_filter.mp hS).2⟩
    · intro S₁ _ S₂ _ hEq; exact finsetToMask_inj hEq
    · intro mask hmask
      rw [List.mem_toFinset] at hmask
      unfold shufMasks at hmask
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmask
      let S : Finset (Fin c) := univ.filter fun i => maskHas mask i.val = true
      have hS_eq : finsetToMask S = mask := maskToFinset_surj mask hmask.1
      have hS_card : S.card = p := by
        rw [← maskWCount_finsetToMask S, hS_eq]; exact hmask.2
      exact ⟨S, mem_filter.mpr ⟨mem_univ _, hS_card⟩, hS_eq⟩
  have hallMin0 : ((shufMasks c p).all fun mask =>
      c2A c wM1 rM1 tailA mask = 0 || c2B c tailB mask = 0 || c = 0) = true := by
    rw [List.all_eq_true]
    intro mask hmask
    unfold shufMasks at hmask
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmask
    let S : Finset (Fin c) := univ.filter fun i => maskHas mask i.val = true
    have hS_eq : finsetToMask S = mask := maskToFinset_surj mask hmask.1
    have hS_mem : S ∈ Shuf := mem_filter.mpr ⟨mem_univ _, by
      rw [← maskWCount_finsetToMask S, hS_eq]; exact hmask.2⟩
    have hm0 := hmin0 (shuf g hg S hS_mem) (mem_filter.mp (hshuf_mem g hg S hS_mem)).1
    have hgb2 : gapBound m (shuf g hg S hS_mem) 2 = c := (mem_filter.mp (hshuf_mem g hg S hS_mem)).2.1
    rw [ha2C_eq S hS_mem, hb2C_eq S hS_mem, hS_eq, hgb2] at hm0
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hm0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have htb_lt5 : tailB < 5 := by
    by_cases hq0 : qR = 0
    · have := (htailB_bd.1 hq0).2; omega
    · rw [htailB_bd.2 (Nat.pos_of_ne_zero hq0)]; omega
  have hcert := cert_k2_2C_nat (by omega) (by omega) hwM1_lt4 hrM1_lt4 (by omega) htb_lt5
    htailA_bd htailB_bd.1 htailB_bd.2 hallMin0
  rw [hmasks_bij, hmasks_bij] at hcert
  have hL : (∑ S ∈ Shuf.attach, Fval (shuf g hg S.val S.property)) =
      ∑ S ∈ Shuf, (2 * c12_3 (c2A c wM1 rM1 tailA (finsetToMask S)) (c2B c tailB (finsetToMask S)) c +
        c23_3 (c2A c wM1 rM1 tailA (finsetToMask S)) (c2B c tailB (finsetToMask S)) c) := by
    rw [← sum_attach Shuf]
    refine sum_congr rfl fun ⟨S, hS⟩ _ => ?_
    have hgb2 : gapBound m (shuf g hg S hS) 2 = c := (mem_filter.mp (hshuf_mem g hg S hS)).2.1
    dsimp only [Fval, Fval2C]
    rw [ha2C_eq S hS, hb2C_eq S hS, hgb2]
  have hR : (∑ S ∈ Shuf.attach, Gval (shuf g hg S.val S.property)) =
      ∑ S ∈ Shuf, 2 * tot3 (c2A c wM1 rM1 tailA (finsetToMask S)) (c2B c tailB (finsetToMask S)) c := by
    rw [← sum_attach Shuf]
    refine sum_congr rfl fun ⟨S, hS⟩ _ => ?_
    have hgb2 : gapBound m (shuf g hg S hS) 2 = c := (mem_filter.mp (hshuf_mem g hg S hS)).2.1
    dsimp only [Gval, Gval2C]
    rw [ha2C_eq S hS, hb2C_eq S hS, hgb2]
  rw [hL, hR]
  exact hcert

private lemma eq3_2C_pq (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hWR_incomp : ∀ w ∈ WSet m, ∀ r ∈ R3Set m, ¬ w ≤ r ∧ ¬ r ≤ w)
    (p qR : ℕ) (hp2 : p ≤ 2) (hq2 : qR ≤ 2) :
    let c := p + qR
    let Gpq := (linExt (Rest m)).filter fun g => gapBound m g 2 = c ∧ (prefWSet m g).card = p
    ∑ g ∈ Gpq, Fval2C m g ≤ ∑ g ∈ Gpq, Gval2C m g := by
  let q := Fintype.card (Rest m)
  set Fval := Fval2C m
  set Gval := Gval2C m
  intro c Gpq
  by_cases hGpq_empty : Gpq = ∅
  · simp [hGpq_empty]
  obtain ⟨g0, hg0⟩ := nonempty_iff_ne_empty.mpr hGpq_empty
  have hc_le_q : c ≤ q := (mem_filter.mp hg0).2.1 ▸ gapBound_le_q m g0 2
  let Shuf : Finset (Finset (Fin c)) := (univ : Finset (Finset (Fin c))).filter fun S => S.card = p
  have hwSet_card := eq3_wSetC_card m c hc_le_q
  have hShuf_pos : 0 < Shuf.card := by
    have hW0 : wSetC m c hc_le_q g0 ∈ Shuf := mem_filter.mpr ⟨mem_univ _,
      (hwSet_card g0 (mem_filter.mp hg0).2.1).trans (mem_filter.mp hg0).2.2⟩
    exact card_pos.mpr ⟨_, hW0⟩
  let shuf (g : Fin q ≃ Rest m) (hg : g ∈ Gpq) (S : Finset (Fin c)) (hS : S ∈ Shuf) : Fin q ≃ Rest m :=
    (shufPermFin q c hc_le_q (wSetC m c hc_le_q g) S
      (((hwSet_card g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans (mem_filter.mp hS).2.symm)).trans g
  have hshuf_mem := eq3_2C_shuf_mem m hWR_incomp p qR hc_le_q
  -- Self-inverse involution on Gpq.attach ×ˢ Shuf.attach!
  have hcard_mul : ∀ H : (Fin q ≃ Rest m) → ℕ,
      Shuf.card * ∑ g ∈ Gpq, H g =
        ∑ g ∈ Gpq.attach, ∑ S ∈ Shuf.attach, H (shuf g.val g.property S.val S.property) := by
    intro H
    have h1 : Shuf.card * ∑ g ∈ Gpq, H g =
        ∑ x ∈ Gpq.attach ×ˢ Shuf.attach, H x.1.val := by
      rw [sum_product]
      simp only [sum_const, card_attach, smul_eq_mul, ← mul_sum]
      rw [sum_attach Gpq H]
    rw [h1, ← sum_product (s := Gpq.attach) (t := Shuf.attach) (f := fun x => H (shuf x.1.val x.1.property x.2.val x.2.property))]
    symm
    refine sum_bij'
      (fun x _ => (⟨shuf x.1.val x.1.property x.2.val x.2.property,
          hshuf_mem x.1.val x.1.property x.2.val x.2.property⟩,
        ⟨wSetC m c hc_le_q x.1.val, mem_filter.mpr ⟨mem_univ _,
          (hwSet_card x.1.val (mem_filter.mp x.1.property).2.1).trans (mem_filter.mp x.1.property).2.2⟩⟩))
      (fun x _ => (⟨shuf x.1.val x.1.property x.2.val x.2.property,
          hshuf_mem x.1.val x.1.property x.2.val x.2.property⟩,
        ⟨wSetC m c hc_le_q x.1.val, mem_filter.mpr ⟨mem_univ _,
          (hwSet_card x.1.val (mem_filter.mp x.1.property).2.1).trans (mem_filter.mp x.1.property).2.2⟩⟩))
      (fun _ _ => mem_product.mpr ⟨mem_attach _ _, mem_attach _ _⟩)
      (fun _ _ => mem_product.mpr ⟨mem_attach _ _, mem_attach _ _⟩) ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro ⟨⟨g, hg⟩, ⟨S, hS⟩⟩ _
      have hwset_shuf : wSetC m c hc_le_q (shuf g hg S hS) = S := by
        ext i
        have h1 := shufPermFin_mem_iff q c hc_le_q (wSetC m c hc_le_q g) S
          (((hwSet_card g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans (mem_filter.mp hS).2.symm) i
        simp only [wSetC, mem_filter, mem_univ, true_and] at h1 ⊢
        simp only [shuf, Equiv.trans_apply]
        refine (iff_of_eq ?_).trans h1
        apply congrArg (· ∈ (WSet m))
        apply congrArg g
        exact Fin.ext rfl
      apply Prod.ext
      · apply Subtype.ext
        dsimp only [shuf]
        have hcard1 : (wSetC m c hc_le_q g).card = S.card :=
          ((hwSet_card g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).trans (mem_filter.mp hS).2.symm
        have hpeq : shufPermFin q c hc_le_q (wSetC m c hc_le_q (shuf g hg S hS)) (wSetC m c hc_le_q g)
            (((hwSet_card _ (mem_filter.mp (hshuf_mem g hg S hS)).2.1).trans
              (mem_filter.mp (hshuf_mem g hg S hS)).2.2).trans
              ((hwSet_card g (mem_filter.mp hg).2.1).trans (mem_filter.mp hg).2.2).symm) =
            shufPermFin q c hc_le_q S (wSetC m c hc_le_q g) hcard1.symm := by
          congr 1
        rw [hpeq, ← Equiv.trans_assoc, shufPermFin_trans_inv, Equiv.refl_trans]
      · exact Subtype.ext hwset_shuf
  apply Nat.le_of_mul_le_mul_left _ hShuf_pos
  rw [hcard_mul Fval, hcard_mul Gval]
  refine sum_le_sum fun ⟨g, hg⟩ _ => ?_
  exact eq3_2C_pq_orbit m hm hm_all hthin hWR_incomp p qR hp2 hq2 hc_le_q g hg

private lemma eq3_case_k2_2C (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h12 : 2 * (linExt P).card < 3 * ltCnt (m 0) (m 1))
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hW2 : (WSet m).card = 2) (hR3_card : (R3Set m).card = 2)
    (hWR_incomp : ∀ w ∈ WSet m, ∀ r ∈ R3Set m, ¬ w ≤ r ∧ ¬ r ≤ w) : False := by
  let q := Fintype.card (Rest m)
  set Fval := Fval2C m
  set Gval := Gval2C m
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc12 := eq3_hc12 m hm
  have hc23 := eq3_hc23 m hm
  have hmask_valid := eq3_mask_valid m hW2 hR3_card
  have hsum_pq := eq3_2C_pq m hm hm_all hthin hWR_incomp
  have htot_2C : 2 * ltCnt (m 0) (m 1) + ltCnt (m 1) (m 2) ≤ 2 * (linExt P).card := by
    rw [hc12, hc23, htot, mul_sum, mul_sum, ← sum_add_distrib]
    change ∑ g ∈ linExt (Rest m), Fval g ≤ ∑ g ∈ linExt (Rest m), Gval g
    let part (pq : ℕ × ℕ) : Finset (Fin q ≃ Rest m) :=
      (linExt (Rest m)).filter fun g =>
        gapBound m g 2 = pq.1 + pq.2 ∧ (prefWSet m g).card = pq.1
    have hcover : ∀ H : (Fin q ≃ Rest m) → ℕ,
        ∑ g ∈ linExt (Rest m), H g = ∑ pq ∈ range 3 ×ˢ range 3, ∑ g ∈ part pq, H g := by
      intro H
      rw [← sum_biUnion]
      · congr 1; ext g
        simp only [mem_biUnion, mem_product, mem_range, part, mem_filter]
        constructor
        · intro hg
          let p := (prefWSet m g).card
          let qR := gapBound m g 2 - p
          have hv := hmask_valid g
          unfold validPrefixMask maskRCount at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          rw [maskWCount_finsetToMask] at hv
          have hp_le : p ≤ 2 := hv.1.1.1
          have hq_le : qR ≤ 2 := hv.1.1.2
          have hp_le_c : p ≤ gapBound m g 2 := by
            calc p ≤ (univ : Finset (Fin (gapBound m g 2))).card := card_le_card (subset_univ _)
              _ = gapBound m g 2 := by simp
          have hc_eq : gapBound m g 2 = p + qR := by omega
          exact ⟨(p, qR), ⟨by omega, by omega⟩, hg, hc_eq, rfl⟩
        · rintro ⟨_, _, hg, _, _⟩; exact hg
      · intro pq₁ _ pq₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro g h1 h2
        obtain ⟨_, hc1, hp1⟩ := mem_filter.mp h1
        obtain ⟨_, hc2, hp2⟩ := mem_filter.mp h2
        have hceq : pq₁.1 + pq₁.2 = pq₂.1 + pq₂.2 := hc1.symm.trans hc2
        have hpeq : pq₁.1 = pq₂.1 := hp1.symm.trans hp2
        exact hne (Prod.ext hpeq (by omega))
    rw [hcover Fval, hcover Gval]
    refine sum_le_sum fun pq hpq => ?_
    obtain ⟨hp, hq'⟩ := mem_product.mp hpq
    exact hsum_pq pq.1 pq.2 (by rw [mem_range] at hp; omega) (by rw [mem_range] at hq'; omega)
  omega

private lemma eq3_case_k3
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hW_add_R3 : (WSet m).card + (R3Set m).card = 4) (hW3 : (WSet m).card = 3) : False := by
  let q := Fintype.card (Rest m)
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc23 := eq3_hc23 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hu_lt_third := eq3_hu_lt_third hno m hm hm_all hthin
  have hprefix_U3 := eq3_prefix_U3 m
  have hmin_bc_le_W := eq3_min_bc_le_W m
  have hR3_card : (R3Set m).card = 1 := by omega
  obtain ⟨r, hr_eq⟩ := card_eq_one.mp hR3_card
  have hr_lt : 3 * ltCnt r.val (m 2) < (linExt P).card := hu_lt_third r
  have hsum : 2 * ltCnt (m 1) (m 2) ≤ (linExt P).card + ltCnt r.val (m 2) := by
    rw [hc23, htot, ltCnt_rest_m2_eq m hm r, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g hg => ?_
    have hmin3 : min (gapBound m g 1) (gapBound m g 2) ≤ 3 := by have := hmin_bc_le_W g; omega
    have hcert := cert_k3_nat (hb4 g 0) (hb4 g 1) (hb4 g 2) (hmin0 g hg) hmin3
    have hrh_le : (if gapBound m g 1 < gapBound m g 2 then
          g3ge (gapBound m g 1 + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) else 0) ≤
        if (g.symm r).val < gapBound m g 2 then
          g3ge ((g.symm r).val + 1) (gapBound m g 0) (gapBound m g 1) (gapBound m g 2) else 0 := by
      split_ifs with hlt hlt_r
      · -- b < c: g b ∈ (R3Set m) = {r}, so (g.symm r).val = b!
        have hbq : gapBound m g 1 < q := lt_of_lt_of_le hlt (gapBound_le_q m g 2)
        have hgb_U3 : g ⟨gapBound m g 1, hbq⟩ ∈ (U3Set m) := hprefix_U3 g ⟨gapBound m g 1, hbq⟩ hlt
        have hgb_R3 : g ⟨gapBound m g 1, hbq⟩ ∈ (R3Set m) :=
          mem_filter.mpr ⟨hgb_U3, gapBound_lt_q_spec m g 1 hbq⟩
        rw [hr_eq, mem_singleton] at hgb_R3
        have hsym_r : (g.symm r).val = gapBound m g 1 := by rw [← hgb_R3, Equiv.symm_apply_apply]
        rw [hsym_r]
      · exfalso
        have hbq : gapBound m g 1 < q := lt_of_lt_of_le hlt (gapBound_le_q m g 2)
        have hgb_R3 : g ⟨gapBound m g 1, hbq⟩ ∈ (R3Set m) :=
          mem_filter.mpr ⟨hprefix_U3 g ⟨gapBound m g 1, hbq⟩ hlt, gapBound_lt_q_spec m g 1 hbq⟩
        rw [hr_eq, mem_singleton] at hgb_R3
        have hsym_r : (g.symm r).val = gapBound m g 1 := by rw [← hgb_R3, Equiv.symm_apply_apply]
        omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    omega
  omega

private lemma eq3_case_k4 (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2))
    (hW_add_R3 : (WSet m).card + (R3Set m).card = 4) (hW4 : (WSet m).card = 4) : False := by
  have htot := linExt_card_eq_sum_tot3 m hm
  have hc23 := eq3_hc23 m hm
  have hb4 := eq3_hb4 m hm hthin
  have hmin0 := eq3_hmin0 m hm_all
  have hprefix_U3 := eq3_prefix_U3 m
  have hR3_empty : (R3Set m) = ∅ := card_eq_zero.mp (by omega)
  have hsum : 3 * ltCnt (m 1) (m 2) ≤ 2 * (linExt P).card := by
    rw [hc23, htot, mul_sum, mul_sum]
    refine sum_le_sum fun g hg => ?_
    have hcb : gapBound m g 2 ≤ gapBound m g 1 := by
      rw [le_gapBound_iff]
      refine ⟨gapBound_le_q m g 2, fun j hj => ?_⟩
      by_contra hlt
      have hjR : g j ∈ (R3Set m) := mem_filter.mpr ⟨hprefix_U3 g j (not_le.mp hlt), hj⟩
      rw [hR3_empty] at hjR
      exact notMem_empty _ hjR
    exact cert_k4_nat (hb4 g 0) (hb4 g 1) (hb4 g 2) (hmin0 g hg) hcb
  omega

private lemma case_eq3
    (hno : ∀ x y : P, ¬ (((ltCnt x y : ℚ) / ((linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)))
    (m : Fin 3 ↪ P) (hm : ∀ t, ∀ y : P, ¬ y < m t)
    (hm_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m)
    (hthin : ∀ t, (univ.filter fun y : P => ¬ m t ≤ y ∧ ¬ y ≤ m t).card ≤ 6)
    (hpref : ∀ i j : Fin 3, i < j → 2 * (linExt P).card < 3 * ltCnt (m i) (m j)) :
    False := by
  have h12 : 2 * (linExt P).card < 3 * ltCnt (m 0) (m 1) := hpref 0 1 (by decide)
  have h23 : 2 * (linExt P).card < 3 * ltCnt (m 1) (m 2) := hpref 1 2 (by decide)
  have hU3_le := eq3_U3_card_le m hm hthin
  by_cases hU3_le3 : (U3Set m).card ≤ 3
  · exact eq3_case_U3_le3 m hm hm_all hthin h12 h23 hU3_le3
  have hU3_eq4 : (U3Set m).card = 4 := by omega
  have hW_add_R3 : (WSet m).card + (R3Set m).card = 4 := by
    rw [← card_union_of_disjoint (eq3_WR_disj m), eq3_WR_union m, hU3_eq4]
  have hW_cases : (WSet m).card = 0 ∨ (WSet m).card = 1 ∨ (WSet m).card = 2 ∨
      (WSet m).card = 3 ∨ (WSet m).card = 4 := by omega
  rcases hW_cases with hW0 | hW1 | hW2 | hW3 | hW4
  · exact eq3_case_k0 m hm hm_all hthin h12 h23 hW0
  · exact eq3_case_k1 hno m hm hm_all hthin h12 h23 hU3_eq4 hW1
  · have hR3_card : (R3Set m).card = 2 := by omega
    obtain ⟨w1, w2, hw_ne, hW_eq⟩ := card_eq_two.mp hW2
    have hR3_not_le_W : ∀ r ∈ R3Set m, ∀ w ∈ WSet m, ¬ r ≤ w := fun r hr w hw hle =>
      (mem_filter.mp hw).2 (le_trans (mem_filter.mp hr).2 hle)
    by_cases h2A : (∃ r ∈ R3Set m, w1 ≤ r) ∧ (∃ r ∈ R3Set m, w2 ≤ r)
    · exact eq3_case_k2_2A hno m hm hm_all hthin h12 h23 hW2 hR3_card hw_ne hW_eq h2A
    · by_cases h2B : (∃ r ∈ R3Set m, w1 ≤ r) ∨ (∃ r ∈ R3Set m, w2 ≤ r)
      · have hex : ∃ u1 u2 : Rest m, u1 ≠ u2 ∧ WSet m = {u1, u2} ∧
            (∃ r ∈ R3Set m, u1 ≤ r) ∧ (∀ r ∈ R3Set m, ¬ u2 ≤ r) := by
          rcases h2B with h1 | h2
          · exact ⟨w1, w2, hw_ne, hW_eq, h1, fun r hr hle => h2A ⟨h1, ⟨r, hr, hle⟩⟩⟩
          · exact ⟨w2, w1, hw_ne.symm, by rw [hW_eq, pair_comm], h2,
              fun r hr hle => h2A ⟨⟨r, hr, hle⟩, h2⟩⟩
        obtain ⟨u1, u2, hu_ne, hW_u, hu1_r, hu2_nr⟩ := hex
        have hu2_W : u2 ∈ WSet m := by simp [hW_u]
        have hu2_not_le_u1 : ¬ u2 ≤ u1 := fun hle => by
          obtain ⟨r, hr, h1r⟩ := hu1_r; exact hu2_nr r hr (le_trans hle h1r)
        by_cases hu1_le_u2 : u1 ≤ u2
        · exact eq3_case_k2_2Bi hno m hm hm_all hthin h12 h23 hW2 hR3_card hu_ne hW_u hu1_r hu1_le_u2
        · have hu2_incomp : ∀ v ∈ U3Set m, v ≠ u2 → ¬ u2 ≤ v ∧ ¬ v ≤ u2 := by
            intro v hv hne
            rw [← eq3_WR_union m] at hv
            rcases mem_union.mp hv with hvW | hvR
            · rw [hW_u, mem_insert, mem_singleton] at hvW
              rcases hvW with rfl | rfl
              · exact ⟨hu2_not_le_u1, hu1_le_u2⟩
              · exact (hne rfl).elim
            · exact ⟨hu2_nr v hvR, hR3_not_le_W v hvR u2 hu2_W⟩
          exact eq3_case_k2_2Bii hno m hm hm_all hthin h12 h23 hW2 hR3_card hu_ne hW_u hu1_r hu2_incomp
      · push Not at h2B
        have hWR_incomp : ∀ w ∈ WSet m, ∀ r ∈ R3Set m, ¬ w ≤ r ∧ ¬ r ≤ w := by
          intro w hw r hr
          refine ⟨?_, hR3_not_le_W r hr w hw⟩
          rw [hW_eq, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact h2B.1 r hr
          · exact h2B.2 r hr
        exact eq3_case_k2_2C m hm hm_all hthin h12 h23 hW2 hR3_card hWR_incomp
  · exact eq3_case_k3 hno m hm hm_all hthin h23 hW_add_R3 hW3
  · exact eq3_case_k4 m hm hm_all hthin h23 hW_add_R3 hW4

end CaseEq3

end OMA.Proof_Peczarski_H1

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H1_R1.H1 := by
  intro P _ _ hmany hthin F hall
  let _ : Fintype P := Fintype.ofFinite P
  classical
  obtain ⟨hF_eq, hlt_eq⟩ := OMA.Proof_Peczarski_H1.F_ncard_and_lt_eq F hall
  by_contra hno
  push Not at hno
  have hno' : ∀ x y : P, ¬ (((OMA.Proof_Peczarski_H1.ltCnt x y : ℚ) /
      ((OMA.Proof_Peczarski_H1.linExt P).card : ℚ)) ∈ Set.Icc (1/3) (2/3)) := by
    intro x y
    have := hno x y
    rwa [hF_eq, hlt_eq x y] at this
  let M : Finset P := Finset.univ.filter fun m : P => ∀ y : P, ¬ y < m
  have hM_card : 3 ≤ M.card := by
    have hEq : M.card = Set.ncard {m : P | ∀ y : P, ¬ y < m} := by
      rw [← Set.ncard_coe_finset M]
      congr 1; ext x; simp [M]
    omega
  have hthin' : ∀ x ∈ M, (Finset.univ.filter fun y : P => ¬ x ≤ y ∧ ¬ y ≤ x).card ≤ 6 := by
    intro x hx
    have hEq : (Finset.univ.filter fun y : P => ¬ x ≤ y ∧ ¬ y ≤ x).card =
        Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} := by
      rw [← Set.ncard_coe_finset _]
      congr 1; ext y; simp
    rw [hEq]
    exact hthin x (Finset.mem_filter.mp hx).2
  obtain ⟨mAll, hmAll_mem, hmAll_pref⟩ := OMA.Proof_Peczarski_H1.sort_finset_by_pref hno' M
  by_cases h4 : 4 ≤ M.card
  · let m4 : Fin 4 ↪ P :=
      ⟨fun i => mAll ⟨i.val, lt_of_lt_of_le i.isLt h4⟩,
       fun i j h => by
         have h' := mAll.injective (show mAll ⟨i.val, lt_of_lt_of_le i.isLt h4⟩ =
           mAll ⟨j.val, lt_of_lt_of_le j.isLt h4⟩ from h)
         have hv := congrArg Fin.val h'
         exact Fin.ext hv⟩
    exact OMA.Proof_Peczarski_H1.case_ge4 m4
      (fun t => (Finset.mem_filter.mp (hmAll_mem _)).2)
      (fun t => hthin' _ (hmAll_mem _))
      (fun i j hij => hmAll_pref _ _ hij)
  · have hM3 : M.card = 3 := by omega
    let m3 : Fin 3 ↪ P :=
      ⟨fun i => mAll ⟨i.val, hM3.symm ▸ i.isLt⟩,
       fun i j h => by
         have h' := mAll.injective (show mAll ⟨i.val, hM3.symm ▸ i.isLt⟩ =
           mAll ⟨j.val, hM3.symm ▸ j.isLt⟩ from h)
         have hv := congrArg Fin.val h'
         exact Fin.ext hv⟩
    have hm3_all : ∀ x : P, (∀ y : P, ¬ y < x) → x ∈ Set.range m3 := by
      intro x hx
      have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hsub : Finset.univ.image m3 = M := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hmAll_mem _
        · rw [Finset.card_image_of_injective _ m3.injective, Finset.card_fin, hM3]
      rw [← hsub] at hxM
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxM
      exact ⟨i, rfl⟩
    exact OMA.Proof_Peczarski_H1.case_eq3 hno' m3
      (fun t => (Finset.mem_filter.mp (hmAll_mem _)).2)
      hm3_all
      (fun t => hthin' _ (hmAll_mem _))
      (fun i j hij => hmAll_pref _ _ hij)
