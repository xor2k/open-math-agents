import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2
-- Credit: @skhakim

/-!
Balanced 4-way case split of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2` on `g 4 7 10` (then `g 4 9 11` on the true branch
and `g 6 9 11` on the false branch), reducing the leaf into four SAT-tractable subcases
(915, 933, 439, 564 Glucose-3 conflicts).
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1

/-- Branch g 4 7 10 = true ∧ g 4 9 11 = true (915 g3 conflicts). -/
def H1 : Prop :=

  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  (g 4 5 7 = false ∧ g 8 10 11 = true) →
  (g 4 7 10 = true ∧ g 4 9 11 = true) →
  joined 4 4 ∨ joined 5 3

/-- Branch g 4 7 10 = true ∧ g 4 9 11 = false (933 g3 conflicts). -/
def H2 : Prop :=

  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  (g 4 5 7 = false ∧ g 8 10 11 = true) →
  (g 4 7 10 = true ∧ g 4 9 11 = false) →
  joined 4 4 ∨ joined 5 3

/-- Branch g 4 7 10 = false ∧ g 6 9 11 = true (439 g3 conflicts). -/
def H3 : Prop :=

  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  (g 4 5 7 = false ∧ g 8 10 11 = true) →
  (g 4 7 10 = false ∧ g 6 9 11 = true) →
  joined 4 4 ∨ joined 5 3

/-- Branch g 4 7 10 = false ∧ g 6 9 11 = false (564 g3 conflicts). -/
def H4 : Prop :=

  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  (g 4 5 7 = false ∧ g 8 10 11 = true) →
  (g 4 7 10 = false ∧ g 6 9 11 = false) →
  joined 4 4 ∨ joined 5 3

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 g
  dsimp only
  intro hp hnoT5 hF5 hnoF6 p0 p1 p2
  cases hc1 : g 4 7 10
  · cases hcF : g 6 9 11
    · exact h4 g hp hnoT5 hF5 hnoF6 p0 p1 p2 ⟨hc1, hcF⟩
    · exact h3 g hp hnoT5 hF5 hnoF6 p0 p1 p2 ⟨hc1, hcF⟩
  · cases hcT : g 4 9 11
    · exact h2 g hp hnoT5 hF5 hnoF6 p0 p1 p2 ⟨hc1, hcT⟩
    · exact h1 g hp hnoT5 hF5 hnoF6 p0 p1 p2 ⟨hc1, hcT⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1


namespace OMACombCase1


/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H1.
The case split it closes is the reduction by skhakim.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S95H1

private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true ∧ g 4 7 10 = true ∧ g 4 9 11 = true

private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def maskL (a b : Nat) : Nat := ((1 <<< a) - 1) <<< (c3 b + c2 a)

private def maskRGo (b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc => maskRGo b c k (d + 1) (acc ||| pt (tri b c d))

private def maskR (b c : Nat) : Nat := maskRGo b c (15 - c) (c + 1) 0

private def maskL2Val : Nat → Nat
  | 2 => 0x1
  | 3 => 0xe
  | 4 => 0x3f0
  | 5 => 0xffc00
  | 6 => 0x7fff00000
  | 7 => 0xfffff800000000
  | 8 => 0xfffffff00000000000000
  | 9 => 0xfffffffff000000000000000000000
  | 10 => 0x1fffffffffff000000000000000000000000000000
  | 11 => 0xfffffffffffffe00000000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
  | 13 => 0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def maskR2Val : Nat → Nat
  | 0 => 0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
  | 1 => 0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
  | 2 => 0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
  | 3 => 0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
  | 4 => 0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
  | 5 => 0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
  | 6 => 0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
  | 7 => 0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
  | 8 => 0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
  | 9 => 0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
  | 10 => 0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem testBit_maskL_imp {a b j : Nat} (ha : a < b) (hb : b < 16)
    (hj : (maskL a b).testBit j = true) :
    ∃ x : P, x.val < a ∧ j = tri x.val a b := by
  unfold maskL at hj
  rw [Nat.testBit_shiftLeft] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hlt : j - (c3 b + c2 a) < a := by
    have h2 := hj.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact h2
  exact ⟨⟨j - (c3 b + c2 a), by omega⟩, hlt, by dsimp only; unfold tri; omega⟩

private theorem testBit_maskRGo_imp {b c j : Nat} :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) →
      (acc.testBit j = true → ∃ e : P, c < e.val ∧ j = tri b c e.val) →
      (maskRGo b c k d acc).testBit j = true →
      ∃ e : P, c < e.val ∧ j = tri b c e.val := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc hj; exact hacc hj
  | succ k ih =>
    intro d acc hd hle hacc hj
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega) _ hj
    intro h
    rw [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact hacc h
    · have := hle (by omega); exact ⟨⟨d, by omega⟩, hd, rfl⟩

private theorem testBit_maskR_imp {b c j : Nat} (hc : c < 16)
    (hj : (maskR b c).testBit j = true) :
    ∃ d : P, c < d.val ∧ j = tri b c d.val :=
  testBit_maskRGo_imp (15 - c) (c + 1) 0 (by omega) (by intro _; omega) (by simp) hj

private theorem mono5_forbid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h2 : val g (tri b c d) = true) :
    val g (tri c d e) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pb pc pd hbc hcd] at h2
  rw [val_tri g pc pd pe hcd hde]
  cases h3 : g pc pd pe; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_left {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h2 : val g (tri b c d) = true) (h3 : val g (tri c d e) = true) :
    val g (tri a b c) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pb pc pd hbc hcd] at h2; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pa pb pc hab hbc]
  cases h1 : g pa pb pc; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_mid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h3 : val g (tri c d e) = true) :
    val g (tri b c d) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pb pc pd hbc hcd]
  cases h2 : g pb pc pd; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private def m3Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos.testBit (tri b c d) then acc ||| maskR c d else acc
    m3Loop pos b c k (d + 1) acc'

private def m4Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos.testBit (tri x a b) then acc ||| maskL x a else acc
    m4Loop pos a b k (x + 1) acc'

private def m5Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos &&& maskR c d != 0 then acc ||| pt (tri b c d) else acc
    m5Loop pos b c k (d + 1) acc'

private def m6Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos &&& maskL x a != 0 then acc ||| pt (tri x a b) else acc
    m6Loop pos a b k (x + 1) acc'

private def mono5Mask (pos a b c : Nat) : Nat :=
  let mL := maskL a b
  let mR := maskR b c
  let lab := pos &&& mL
  let rbc := pos &&& mR
  let acc := if lab != 0 then mR else 0
  let acc := if rbc != 0 then acc ||| mL else acc
  let acc := if rbc != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc
  let acc := if lab != 0 then m4Loop pos a b a 0 acc else acc
  let acc := if pos &&& maskR2Val c != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc
  if pos &&& maskL2Val a != 0 then m6Loop pos a b (a - 1) 1 acc else acc

private theorem m3Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m3Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd16 : d < 16 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp hd16 hj
        exact mono5_forbid hm hab hbc hd hde e.isLt hv (hp _ hbit)
    · exact hacc j hj

private theorem m4Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m4Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hj
        exact mono5_forbid_left hm hyx hxa hab hbc hc (hp _ hbit) hv
    · exact hacc j hj

private theorem m5Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 15) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m5Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd15 : d < 15 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp (by omega) hmk
        exact mono5_forbid_mid hm hab hbc hd hde e.isLt hv (hp _ hpk)
    · exact hacc j hj

private theorem m6Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m6Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hmk
        exact mono5_forbid_mid hm hyx hxa hab hbc hc (hp _ hpk) hv
    · exact hacc j hj

private theorem mono5Mask_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ j, (mono5Mask pos a b c).testBit j = true → val g j = false := by
  unfold mono5Mask; dsimp only
  have h1 : ∀ j, (if (pos &&& maskL a b) != 0 then maskR b c else 0).testBit j = true → val g j = false := by
    intro j hj; split at hj
    · rename_i hne
      obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
      obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hmk
      obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hj
      exact mono5_forbid hm hxa hab hbc hcd d.isLt (hp _ hpk) hv
    · simp at hj
  have h2 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then acc ||| maskL a b else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hmk
        obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hj
        exact mono5_forbid_left hm hxa hab hbc hcd d.isLt hv (hp _ hpk)
    · exact hacc j hj
  have h3 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m3Loop_sound hm hp hab hbc hv (15 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h4 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL a b) != 0 then m4Loop pos a b a 0 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m4Loop_sound hm hp hab hbc hc hv a 0 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h5 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR2Val c) != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m5Loop_sound hm hp hab hbc hv (14 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h6 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL2Val a) != 0 then m6Loop pos a b (a - 1) 1 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m6Loop_sound hm hp hab hbc hc hv (a - 1) 1 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))

private def addLit (s : Clause) (v : Nat) (sign : Bool) : Option Clause :=
  if v < 560 then
    let b := pt v
    if sign then
      if s.2 &&& b != 0 then none
      else if s.1 &&& b != 0 then some s
      else
        let p' := s.1 ||| b
        let n' := s.2 ||| mono5Mask s.1 (triA v) (triB v) (triC v)
        if p' &&& n' != 0 then none else some (p', n')
    else
      if s.1 &&& b != 0 then none
      else some (s.1, s.2 ||| b)
  else some s

private theorem addLit_sound {g : Table} (hm : NoMono5 g) {s : Clause} {v : Nat} {sign : Bool}
    (hs : Extends (val g) s) (hv : val g v = sign) : OptOk (val g) (addLit s v sign) := by
  unfold addLit; dsimp only
  split
  · rename_i hlt
    cases sign
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.1 v h1; rw [hv] at this; exact Bool.noConfusion this
      · exact extends_or_neg hs hv
    · simp only [ite_true]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.2 v h1; rw [hv] at this; exact Bool.noConfusion this
      · split
        · exact hs
        · have hc := triCoord_valid ⟨v, hlt⟩
          have hv' : val g (tri (triA v) (triB v) (triC v)) = true := by rw [hc.2.2.2]; exact hv
          have hs1 := extends_or_pos hs hv
          have hs2 := extends_or_neg_mask hs1 (mono5Mask_sound hm hs.1 hc.1 hc.2.1 hc.2.2.1 hv')
          split
          · rename_i hne; exact extends_disjoint hs2 (bne_zero_iff hne)
          · exact hs2
  · exact hs

open T8 in
private def pktTabPacked : T8 := (l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def pktTabGet (idx : Nat) : Nat := (pktTabPacked.get 0 (idx >>> 5) >>> ((idx &&& 31) * 8)) &&& 0xFF

private def pktMaskOf (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private theorem pktTab_valid :
    ∀ m : Fin 16,
      (m.val = 0 ∨ m.val = 1 ∨ m.val = 3 ∨ m.val = 7 ∨ m.val = 15 ∨ m.val = 14 ∨ m.val = 12 ∨ m.val = 8) →
      ∀ p4 n4 : Fin 16,
        (m.val &&& p4.val = p4.val) → (((15 ^^^ m.val) &&& n4.val) = n4.val) →
        let r := pktTabGet (p4.val * 16 + n4.val)
        r ≠ 255 ∧ (m.val &&& (r &&& 15) = (r &&& 15)) ∧ (((15 ^^^ m.val) &&& (r >>> 4)) = (r >>> 4)) := by
  decide +kernel

private theorem pktTab_monotone :
    ∀ p4 n4 : Fin 16,
      let r := pktTabGet (p4.val * 16 + n4.val)
      r ≠ 255 → ((r &&& 15) &&& p4.val = p4.val) ∧ ((r >>> 4) &&& n4.val = n4.val) ∧ r >>> 4 < 16 := by
  decide +kernel

private theorem packet_mask_allowed {g : Table} (hp : Packet g) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    let m := pktMaskOf (g a b c) (g a b d) (g a c d) (g b c d)
    m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 14 ∨ m = 12 ∨ m = 8 := by
  have h := hp a b c d ab bc cd
  cases e0 : g a b c <;> cases e1 : g a b d <;> cases e2 : g a c d <;> cases e3 : g b c d <;> simp_all [pktMaskOf]

private def addBitIf (s : Clause) (mask bit i : Nat) (sign : Bool) : Option Clause :=
  if mask &&& bit != 0 then addLit s i sign else some s

private theorem addBitIf_sound {g : Table} (hm : NoMono5 g) {s : Clause} {mask bit i : Nat} {sign : Bool}
    (hs : Extends (val g) s) (himp : mask &&& bit ≠ 0 → val g i = sign) :
    OptOk (val g) (addBitIf s mask bit i sign) := by
  unfold addBitIf; split
  · rename_i hne; exact addLit_sound hm hs (himp (bne_zero_iff hne))
  · exact hs

private def applyPktQuad (s : Clause) (w : Nat) : Option Clause :=
  let a := (w >>> 12) &&& 15; let b := (w >>> 8) &&& 15
  let c := (w >>> 4) &&& 15; let d := w &&& 15
  if a < b ∧ b < c ∧ c < d then
    let i0 := tri a b c; let i1 := tri a b d; let i2 := tri a c d; let i3 := tri b c d
    let p4 := pktMaskOf (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
    let n4 := pktMaskOf (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
    let r := pktTabGet (p4 * 16 + n4)
    if r == 255 then none
    else
      let np := (r &&& 15) ^^^ p4
      let nn := (r >>> 4) ^^^ n4
      bindOpt (addBitIf s np 1 i0 true) fun s =>
      bindOpt (addBitIf s np 2 i1 true) fun s =>
      bindOpt (addBitIf s np 4 i2 true) fun s =>
      bindOpt (addBitIf s np 8 i3 true) fun s =>
      bindOpt (addBitIf s nn 1 i0 false) fun s =>
      bindOpt (addBitIf s nn 2 i1 false) fun s =>
      bindOpt (addBitIf s nn 4 i2 false) fun s =>
      addBitIf s nn 8 i3 false
  else some s

private theorem pktMask_agree {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = true) (h1 : q1 = true → b1 = true)
    (h2 : q2 = true → b2 = true) (h3 : q3 = true → b3 = true) :
    (pktMaskOf b0 b1 b2 b3 &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_agree_neg {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = false) (h1 : q1 = true → b1 = false)
    (h2 : q2 = true → b2 = false) (h3 : q3 = true → b3 = false) :
    ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_lt16 (b0 b1 b2 b3 : Bool) : pktMaskOf b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem mask_bit_imp :
    ∀ m x : Fin 16, m.val &&& x.val = x.val →
      (x.val &&& 1 ≠ 0 → m.val &&& 1 ≠ 0) ∧ (x.val &&& 2 ≠ 0 → m.val &&& 2 ≠ 0) ∧
      (x.val &&& 4 ≠ 0 → m.val &&& 4 ≠ 0) ∧ (x.val &&& 8 ≠ 0 → m.val &&& 8 ≠ 0) := by
  decide +kernel

private theorem pktMask_bits (b0 b1 b2 b3 : Bool) :
    ((pktMaskOf b0 b1 b2 b3 &&& 1 ≠ 0 → b0 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 2 ≠ 0 → b1 = true) ∧
     (pktMaskOf b0 b1 b2 b3 &&& 4 ≠ 0 → b2 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 8 ≠ 0 → b3 = true)) ∧
    (((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 1 ≠ 0 → b0 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 2 ≠ 0 → b1 = false) ∧
     ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 4 ≠ 0 → b2 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 8 ≠ 0 → b3 = false)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem xor_bit_imp {a b bit : Nat} (hsub : a &&& b = b) (h : (a ^^^ b) &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  intro h0
  have hb : b &&& bit = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm b bit, ← Nat.and_assoc, h0, Nat.zero_and]
  rw [Nat.and_xor_distrib_right, h0, hb] at h; exact h rfl

private theorem applyPktQuad_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    {s : Clause} (hs : Extends (val g) s) (w : Nat) : OptOk (val g) (applyPktQuad s w) := by
  unfold applyPktQuad; dsimp only
  split
  · rename_i hord
    let pa : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
    let pb : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
    let pc : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
    let pd : P := ⟨w &&& 15, and_15_lt _⟩
    have ab : pa < pb := hord.1; have bc : pb < pc := hord.2.1; have cd : pc < pd := hord.2.2
    have e0 := val_tri g pa pb pc ab bc
    have e1 := val_tri g pa pb pd ab (bc.trans cd)
    have e2 := val_tri g pa pc pd (ab.trans bc) cd
    have e3 := val_tri g pb pc pd bc cd
    let p4 := pktMaskOf (s.1.testBit (tri pa.val pb.val pc.val)) (s.1.testBit (tri pa.val pb.val pd.val))
        (s.1.testBit (tri pa.val pc.val pd.val)) (s.1.testBit (tri pb.val pc.val pd.val))
    let n4 := pktMaskOf (s.2.testBit (tri pa.val pb.val pc.val)) (s.2.testBit (tri pa.val pb.val pd.val))
        (s.2.testBit (tri pa.val pc.val pd.val)) (s.2.testBit (tri pb.val pc.val pd.val))
    let m := pktMaskOf (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
    have hmAllow := packet_mask_allowed hp ab bc cd
    have hmp : (m &&& p4) = p4 := pktMask_agree (fun h => e0 ▸ hs.1 _ h) (fun h => e1 ▸ hs.1 _ h) (fun h => e2 ▸ hs.1 _ h) (fun h => e3 ▸ hs.1 _ h)
    have hmn : ((15 ^^^ m) &&& n4) = n4 := pktMask_agree_neg (fun h => e0 ▸ hs.2 _ h) (fun h => e1 ▸ hs.2 _ h) (fun h => e2 ▸ hs.2 _ h) (fun h => e3 ▸ hs.2 _ h)
    have htv := pktTab_valid ⟨m, pktMask_lt16 _ _ _ _⟩ hmAllow ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ hmp hmn
    have htm := pktTab_monotone ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ htv.1
    have hpb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
    have hnb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
    have hmp2 := mask_bit_imp ⟨m, pktMask_lt16 _ _ _ _⟩ ⟨pktTabGet (p4 * 16 + n4) &&& 15, and_15_lt _⟩ htv.2.1
    have hmn16 : 15 ^^^ m < 16 := Nat.xor_lt_two_pow (n := 4) (by decide) (pktMask_lt16 _ _ _ _)
    have hmn2 := mask_bit_imp ⟨15 ^^^ m, hmn16⟩ ⟨pktTabGet (p4 * 16 + n4) >>> 4, htm.2.2⟩ htv.2.2
    split
    · rename_i h255; exact htv.1 (beq_iff_eq.mp h255)
    · refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hpb.1 (hmp2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hpb.2.1 (hmp2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hpb.2.2.1 (hmp2.2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e3.trans (hpb.2.2.2 (hmp2.2.2.2 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hnb.1 (hmn2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hnb.2.1 (hmn2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hnb.2.2.1 (hmn2.2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      exact addBitIf_sound hm hs fun h => e3.trans (hnb.2.2.2 (hmn2.2.2.2 (xor_bit_imp htm.2.1 h)))
  · exact hs

private def applyClause (s c : Clause) : Option (Option Clause) :=
  let r := rem c s
  if r.1 == 0 && r.2 == 0 then some none
  else if r.2 == 0 then
    let i := bitIndex10 r.1
    if r.1 == pt i then some (addLit s i true) else none
  else if r.1 == 0 then
    let i := bitIndex10 r.2
    if r.2 == pt i then some (addLit s i false) else none
  else none

private theorem applyClause_sound {g : Table} (hm : NoMono5 g) {s c : Clause}
    (hs : Extends (val g) s) (hc : Holds (val g) c) : AppOk (val g) (applyClause s c) := by
  have hr := rem_sound hc hs
  unfold applyClause; dsimp only
  generalize hrem : rem c s = r at hr ⊢
  rcases r with ⟨p', n'⟩; dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, h0.2] at hr; exact not_holds_empty _ hr
  · split
    · rename_i hn0; have hn0' : n' = 0 := beq_iff_eq.mp hn0
      split
      · rename_i hp; have hp' : p' = pt (bitIndex10 p') := beq_iff_eq.mp hp
        rw [hp', hn0'] at hr
        have ha := addLit_sound hm hs (pos_unit hr)
        cases hadd : addLit s (bitIndex10 p') true <;> rw [hadd] at ha <;> exact ha
      · trivial
    · split
      · rename_i hp0; have hp0' : p' = 0 := beq_iff_eq.mp hp0
        split
        · rename_i hn; have hn' : n' = pt (bitIndex10 n') := beq_iff_eq.mp hn
          rw [hp0', hn'] at hr
          have ha := addLit_sound hm hs (neg_unit hr)
          cases hadd : addLit s (bitIndex10 n') false <;> rw [hadd] at ha <;> exact ha
        · trivial
      · trivial

open T8 in
private def origPacked : T8 := (n (n (l 0xa3aa6f401acde8f1da28017acd861c8d519783481c515a087123048df34178ace4e5e1598ead9b048e2b25c769a05eb3795c8a6b636b26d9faecd67eb37939784641c4d165c768a6bf36f95c7a9b63ab2f63874566bf3af56c7a9b67ab2f54978564e5e116afcbde 0x41c4c918fcebd05e3378178acd1eb37bc1378ac8f1d62a6e79bd821c4940127ac0df37bc07acde005f3781237ac8e9d1603568ac8f1d1616d8a9ba3ea77a3a7468048de2801237c0048dfc0137ef0deb37a3a7568571e9ac017def048d59c178acf5b5f26e8facde 0x48dfa7fcade9ffab365e7acd465e0d40acdef006b7bd6e8c9d5ba366e07123581c48da3c769a89cd15817adef01eb7bc013cde9b9eb361a7236869c8d54c7a6b41c4d5929384563f36f93c684b8f1d6696d8c9ba3aa7343458ac0048f360a71235b9f66e187246 0x465e08d29784557a366c01cdef008df3c12357c04de2bc1378ae4f2292c3acdef0049f340127cf01f37bc0137ac0deb7bd3c5a4b8f1d1a15d7c9b005e2b00237ce4a4dd141237ae5b6b26d5d8c9b8e9d158178cef04deb34178ade5b22a6c0127ef0049f780127ce 0x4f6292c123ace63b366c123cde829c49437acef861c9153c594b9bdeb783468ac861c8da1a73580d159f01378bc048df393c7a694a5e118178def41c4d195c8a9b971da6c123cef048e2b8123acd8b0de280123cf97deb7a6f78ac9b9e3366e78ac04df7bd3c7a4b 0x971da2d3b8a59576b26e3ca79b0048f3a2a7368829c49801237a8b1d66a7fe8cd9bde2b8013def004f3be5f78ac979e2b25f78ae4f1a92c34567d465e0d906134500eb378137ace8284de0178cdf57631ad4c8a5b4f1e9641378ad63eb66e2a7458575f1a417cdef 0x575e9a63ec89d048e2f21ca23806b37be3dc89b41c8d5a2c348a0048fbd5c8a698b1d62a3f78ac0de33792938565bab66d5d7c6b4f1e12c017ace008df363c756a4ede9658eac9d8a9d5a24c769a81c4d1929384604deb7d5e8c9d8f1d66e3c758b8a8d1625d768c 0x49f7c012cde0048df40127ae8f9eb3427cdef1e337bd2d8a4b9bdf37a7fcbde9bdeb393c584b9bde33834567e8b1d5aa0a1237048debe2874565b9f2761a7368871de281278ac04da2b01358ac04d22b00237df53229ad3b8a69531e96c1389bc571e26c027cde) (l 0x4a4dd18037ace5fb36ad5d8a6b048da328ec9bd055a2b23c769b53161ae3c768b048dfbc12357e536296d5c6a9b52de95a3e759a979e6f402378a81c49161ca3788f9d6301379bc979da68178aef05eb3bd5c7a69048eb3c1238af8f2a26e3ed89b41c8d140123de 0x5ba2a74378cef9ff237a1c728a4f5f12c037acd63eb3798facbd5b9f26e6f79de4b1a12d0612459ff6b3a3a7569464e115193745979e3365d78ac979da2a6f78cd9b5e2b23c748a8f9da295d8a9b9feb378017ade005e2ba7ecabd861cd5a1a7238872a26d8eac9b 0x576b1ae5dc69a975da696eac9d05eaf7a173245048dab012357d049eb353d7c6957a2a6d4d7c6b53629ad4d7a69535e96d4c7a698a8d1660a127805eb37d6d8c9a8fb2af4389bde00ab3780123ac8fdeb7807acef4b0e9a68fabde01e337801259a0de37be5dc69b 0x4b2292e1a74588fb5eb12c384b82848e20c1237830515d6d7c8a5fb366d6fadbe57ab66c568acd9fea3793d7c5b87288dd6e7dac4f1a96c1237ad465e1595e7dac4f169ae0ca178005e2bd3c8a9b465e090017abc0d5a6f00378ac8f29e280238af008e2ba1da379 0x4f1a52d2d3a5901e37bc27acde004b3bd2c6a594b0e9640127af4b1e9662c738a4588d152d3c690d166b23d768a8b0d1a16e8a9b9ff2af93d584b979e2b59fcebd9b9e2b56e7c8d67f36fa6e79cd63eb2fa3d768c004df7d6f7e8a4b5a12e1a7268975da28023def 0x531a16e3d748a8f5d62889cdef52e295a3e748a04deb794d7a6b83048e90813458a8d5a22a34685b5ea6e2c7468048eaf14c785b41c8d18123cdf048f7be3fcbde8b0d628023cde08deb3519274600ab7bd2b7a56095a2b027acef004b7bc27adef08deb7a2d738a 0x8768da013456763f7a6d6d7a8c008d5f50615235b9f2280278ac4eda96402357c09159f01279bc575e9ad09184504da6f21ca3698728de55b7a6904d1a321dc78a048da34023acd56e29a56c789b63eb6f81358cd008f37e8fe9cd4f2296e3d759a8f5d1613d7c59 0x97dda2a3d758c875ca2a0a71358f9d62a5e76bd4b1612e1a7258004deb9193846464dd18013acd8a8d1a4013ace004eb3e18745697deb3a3c745a0d159fe1c7238871ce2a3d74688305e2a3e769a63ebaf4023cef830626c017cdf4b1692c78adef1e2b37a7ec8ad) (l 0x4e2b14d7c5b00f37bd4d8c6b871c920378cdf009f7bc3456ac4ede95a2c748a8fb1e355e7c8d97a1a721c725887708de5f7cde8fb1eb43569ac004df7a0c7136008df796eac9b9ff63392a35495bdfa6c37acdf5bdf6b14c6a5b869c91a3e768d4b5216d163425 0x8b715aa1c2468095ab352d7b5808eb7be2d758c4b4e9a4078cdf829cd60258ace4b4f1663f78ae4b0e9262a735809e33782358ac4f5592c078cef8f9e3353d694b8b9da3407acdf049f378237cde4f5a12d2d7c59831c49a2c768a831ce2a3f7cde831c48e3c746a 0x4d62f13dab5604d22b41358ad8f2915e07124685cc9195d9c6b0e273794c7a59048da281238ad04eb7bd5c786b8b4d22a3da89b8b0de6e1a32788f295ae2c368a8ff9eb00123bc8b0d1622c369a832848d092714008e2b11a2348008eb38237ace8b68de5052314 0x8288de16e7acd4144c918fae9b57a2a766e7abd048daf21c768a05a2b3824567e63aae74017cef0562b3a1c758a4f5ad656e7cbd005e2f21a756800de2f00238ad008eb3c023abc04da6b013468d04d26b28fc9de04d66b013457c5b5e26c12367e0d15f381356ac 0x83448f10712458f5d5aa7fd8ac9f722b27ed8ac875c9695eac9b4a5e15a3dc56a9ff22b53d7c6b871cd68158acd00d159d3d784b531e99e1d76ac05ab3796e7a8d4f5a16d3c685b4f1e96c0178ad531e95c1358ae0562f7815acde4184c900378ad00de2b80378af 0x4b5e52e3ea79d87289e4013aef464e095193856004e2b92c794b004e2be1a3249868d5a106133400d62b25f78ce975da6e5d76ac4f5e92e5e768c465e09a1d738a8f1d1593d8c5b049159c0236ae04da2b90917248729e6c0389bc8304da9097834425e0922c346a 0xd5a6b53d7a594f5b1656fcdbe5beb2fa3c756b57a31ac358acd57ab5ae3d75ac8a9d5a4027acd4f5ed616f7eac97deb366f7acd9faa3353d6a8c5b9f6323e759c4b1216e1a72484b2296e5e79cd005ebbc0137cd458d4912d584b979da70358cde53169ad193724 0x53ab5ae1d724a4b1296d2b4669931d62a1c3268935da6a18725604922b20c11375ff36f8245cdf97de3365f78de9bde3797fcebd0d173be5ec69b091737a1c34685bebaf56fcebd5beb2f55d8c9a5bab2f47abdef5bdf2ae2c74560d1a6b23dc45857a35ae1c328a) (l 0x8fdda2a3f78de4b169242358ae8b9d62a3f7ace0048e290635120048e68235cde8b9d6b62c735a8b716292d6a59821c4994d9c5b095a6b8258cde08d6338137cef57629a4238ade8fde33a2c73588b9d66a2d759a8f9e2b40137ce4b5b1640137cf820c4993d6a59 0x4649d163dc79b4f5e52e2ea79d8b28de4012aef82884e012adef4f1e52e2da79c86891a423acde4188c516e8c9b4ade964012cdf8b1d5ac237acf095a2bc2568ad418d04a1d238a8bb5e302358ad09e37bd3d5a6b08da2b40127ad8b5cd6a2d759c8fdd6293d7a69 0x868d15a2d378c0d1a2f13d8c4604eb3790a23684288d623ca69b4b4eda23fc7ae8fb1e2e3ec7ab8ff1eae3ec7ac0def7bc0123df8ff5eb23dc7ac828c4a11928468b0d66a3fcade830c49e3feacd0048eba3dc78c8feb3780123af4f66d195e9c6d4248c51093714 0x4d73781349ad8770d6413458d04d163013457e8f21a681238ce57269ac12458c04da2f01358ce04da2b4136acd531a56c1369ae4f1e9ae3ca59b57a366a0c135a931d5a01368cd04da33a0c127a424dc90127ace04962f20c1468055a3381235ac0d162f10a2348 0x8768da50813378728d5a3ca46b8768d661a337804debbe1a737805a2b3d6e7cab0562b3c0236ce8f1966c0236bc56de9a13b7a584244c921ca39b008eb7a1ca78a876a26c18cdef83048e23ca45942460921ca3594f631653dab798770da413467c8f7166a5c869a 0x4ace9143459bc8304dea0c17ab4308ce96e7cad4f5a96c1237df5beb26c156acd871d5a8135acd8f715ac1467cf0519f3a1dc35a0115f34135ace871c8e93dac9b4f5b12e1c7236005e37812369a4188d153c785b875d6b21a7369869d5a53c7a9b8f2116e1da38c 0x41c4c5a1c739a875ce321a6238005ab353b694505a2b34168bde830462812468c5366d655d7a6c82855a50a2389434deb107132582855a14d9b6941c8c9412458d83055a812458a8345eb14c786b8f5dab20d12378f71a6e0d137c0da6f7a0d127c8f1d5a20c148a 0x1e2b78078acf01e2b38078acd0115fbc0358bc0091fbc013abc004de2801367f004d5fc01357e004d5f401357c004d59c0127bc0049e2801257f00495f801257d00495f0012567004919c0124570048d9c012357875cd6804567c01159fc04567e4f1a26d197846) (l 0x915f3c2457ce0915f3424567f09159f42389bc08de6f02378bc08de2bc2378ae08de2b42378ac0515f3c1457ce0515f3414567f05159f814567c049e2bc1278ae0491f781247ce0491f3412467f04919f812467d04915fc12457e04915f412457c048d5fc078aef 0x4a5e0d9297835465e11519782545c8d59172345425e04907231441c4c55071256226f7bc78acef1e2b37c457cde0de2bbc378ade0de2b3c378ace0de2b343568bc0d1f3783457ef0d15f783457cd09e2bbc278ade09e2b3c278ace09e2b342569bc095a2f02457de 0x81cc49a07312581cc49207245681c851a07214581c84d607112463f3a758fce9b63f36798fcd9b63eb26d8fabde5b9ea756e7a9b579eda55d7b69575ea715d7a9b575e1a55c689b535e9654d785b4f5f1253d7a494f569253c7a494f16a6d3c5a494b0ea6d2c389b 0x8f7126a3d74ac8f5d26a3c878a8f1de2a3c749a8b8de2a2dc78a8b28e6e2c758b8b0e26e2c378b8b0da2e2c358b8b0d15e2a3378870de2a1c3457870c91e1c2457869c9e21a237885cc95a17323585c915a172356831de2a0a7348828c9e20a317882889e2073145 0x5366d593c589b008d6693d5a6997de7795d7a8c829d5a00568bc41c485402367e471e9a4017adf048d6b80157cea3fa6f68fd9bea3f26fa8fa9cd9ffa2b27fc8ae9b9e6f24a75688ff9e2a3f748a8fb5e2a3ec78a8fb12363ea78a8fa1e2a3e749c8f9d26a3dc78a 0x874ca28158cde868d1a0389cdf85cd15a3ed79c874de312c784b464dd581278de571e9a12b594687689e63da79c004eb781278ad83284e21d37ac8fb1ef61c37ab868d1601278bc46cdde5091745868d1661c379b41c4c5107121405159f61c736a4f631ac1235bc 0xabfb37a1a72694b1e9ae1ca2684b1e92e1a723787689a14c6a594b1a1253c6a594b1a16e3ed48c8f5d2323e748d0d2337a3a74698a9d1a52c694b57dfa2a19824663ebb361ca2780d166ba3ed58c4f56a323e758d67ebaf61a724500915f60a724553229a43458ad 0x4b5692e3e75ad4f571a61c7235821c4d90712468fb15b52d564b0de2b7d2d7a4b8f715a41268ac8f5d5b0356acd049637e5d869c57ab1ac1258cd15a6b363d769a575a26d3c6a490d5a33a0a7139869d1a01237bc005eb3d1956240d5a3362a74560d1a6b96e7a9c) (l 0x4923bd4d8c5b931da28067cde048d9f13d6c498b5d1a00135ac874d1a21d7458571a26a3ec56a8f9d5b0356ade871c8de1c74580d5ab3e5dc68b0d737be3c5467871c9a22c769b575b26c0137bc575e1ac1258ac8fb1634125cde00963bc3458ef8f9d6b21c725a 0x464e0914d7c9a53561ad3d7c9a535f1661c3257575f2293d78494f571260c71354b6296e3dc469535f1a64e76bd8f9d2b52d4a5b871c9294dac6b0d5a3794d685b04959f001367e875c9214e8d6b539f5ae3dc48a877091e0c3247830491c0247cf535e1ae4e869c 0x8debe8fc9bd08da2b13d7c454b5e9652d3c9a575b26a3e78ac5bdf2293d7a5b831cdaa1d3268004f37e1d378a874c9623d746a8f5d2723ed4ac53a31ad4eac6b8f5da700248cd8fb52712c495b8f5d16802467d11a2b3402467c0d19f397fde9b8f711a92b4969 0x8b715a52d5c69831c4960831258b1de292c78699fea33401268a8b28da02368ae8b1cda12c78590d2b3795d8a9c8b9d6362ec58d8bb1e355e7c6d08d63bd5e8c6d08e33bc238ace8708e28258ade57ab2762e768a8b9da752c7a494f1a1253d684983288de0ca127 0x975da722d768c8b5d6b02358cd0962b354e9d5b4b4e9252c3a5b4b0e92e3f7acd4b4e2692c385a8fde3363d78ac00496ba5e869a004a2b801258e0962bbd09351253671ac01258c4f5692e2e759d4f5652d5d8c69576b1a423cdef4708d5d5d789b8770d622dc359 0x8f5d66d2d5a9b575aa6e2a73598f69a6e0a7129829c8e0457def821c4912d4a69829c49034adef00492694c9a6b00491f22ed7ac009e2b62ed58c579f6315e8a9c8bb4e29295836049eb3d5f7d9b579f6723da45715ab7be0a11274b5a8e62c736b4b569a53c5849 0xd17378027cef8b1d66e6f7abe8b1d1615e8c9b4b16128027cdf09e337e2d756c4f1592e28735608e2b361d24688bb5e2a2d756a8b5cd622d758a0d19f363e768c8f9dab12d7a58869d158137abc53a6d9c2568ce97de6fa2e758c4b16a6c27acdf0915f7e072136 0x8b28d5812acde08de7796e8acd08d5a6801358a004ab3c2568ae0095a291723250d1a2bc2379cd83288e001459a004ab7e2da3598b28da63ca4698b68da63da4695b5ea70237aef8b28de02acdef095ab3d5e7c9b8bb15a8256ace8b9d5b0256ade09e33be2ec78a) (l 0x4b4ed622e37ac8b8d6300379bc0e2f7be3fc7ac4b4ede12b37588b4d1ae2d358c00eb7be2d378a8a8d5a62d358a8b4d1623fc7ad8f71e2e2e359a00deb7a2d369a4b5e9a52d7c698b8da692c7a698328de11723465b66eb28fa9cea3ea6fa8ea9bc004ab362ca79b 0x22c369b5ba2e752b3a684ace9a62e368c8b4da3037abde579ea755e8b9d4ace9652b3a58 0 0 0 0 0 0) z) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x7ade568a37ab78ef38ab347c567c278aacef045689ac02343acd14597cde6acd017a7abc357c69bd135769be89bd13462357238a7ace137a78ae35696bcd68ac459b58ab245678cf456901240237456b8acd378cbcef49bd68ab237c34563789123778ce012778cd78ac0123045937ac569bacde0137bcde7acd178a378a469b 0x235357e568912474689034523ac04896bde38cfabef146914569ade078c37cd7acf245b58ac278912340156013689cd567e127801ac1acd35acabde134513784589245923cd9bde235a9cde38ac236a127a23560135569d17cd369b69bc05691347013a012a9abd023a469d046936792378bdef127c237acdef9acd01342469 0x37ae2578037a267c359b158a237937ad018c469a468a568c456c356a37ce346902470468045823ad46bd048b038a037837cf38ef38af569a69cd49cd27cd78df345958ad68ad79cd235b237d69bf135858cd01250145adef58ae9bce0126016767ac68ae69de078d367e078a7aef59bd567d679b017c4bcd23676ace7adf7cef 0x167c235c123c9adf17ac9ace457e567f25692369246b256b5acd1458123a1238379b014a034a356b59cd035612369abe89de89ce78af78ad789c69ab5bcd457c39bc367f25892489234b2346234514891257035701570147456d15681368459d03670146168a013801680158469c056c023c015c012c7cdf017d7def37de378e 0x3acf378b38bc389b3cde1267379a6bef6bce0245689a468b67bc357836ac38ad245a56ad368a8bde8ade8ace3568289a127d359d246a49be1259367c12582359359a259a23682acd67ad47ac578c368b689b5bde137d457d458b678d 0 0 0) z z z z z z z)

private def origWord (i : Nat) : Nat := (origPacked.get 6 (i >>> 5) >>> ((i &&& 31) * 26)) &&& 0x3FFFFFF
private def pktWord (i : Nat) : Nat := (pktPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 16)) &&& 0xFFFF

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def decodeOrig (w : Nat) : Clause :=
  let tag := w >>> 24
  let a := (w >>> 20) &&& 15; let b := (w >>> 16) &&& 15; let c := (w >>> 12) &&& 15
  let d := (w >>> 8) &&& 15; let e := (w >>> 4) &&& 15; let f := w &&& 15
  if tag == 0 then
    if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      (pt (tri a b c) ||| pt (tri b c d) ||| pt (tri c d e) ||| pt (tri d e f), 0)
    else tautClause
  else if tag == 1 then
    if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then
      (pt (tri a e f) ||| pt (tri e f b), pt (tri a c d) ||| pt (tri c d b))
    else tautClause
  else if tag == 2 then
    if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then
      (pt (tri a d e) ||| pt (tri d e f) ||| pt (tri e f b), pt (tri a c b))
    else tautClause
  else tautClause

private theorem decodeOrig_sound {g : Table} (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (w : Nat) : Holds (val g) (decodeOrig w) := by
  unfold decodeOrig; dsimp only
  let pa : P := ⟨(w >>> 20) &&& 15, and_15_lt _⟩
  let pb : P := ⟨(w >>> 16) &&& 15, and_15_lt _⟩
  let pc : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
  let pd : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
  let pe : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
  let pf : P := ⟨w &&& 15, and_15_lt _⟩
  split
  · split
    · rename_i hord; by_contra h
      have f1 : val g (tri pa.val pb.val pc.val) = false := by
        cases hv : val g (tri pa.val pb.val pc.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pb, pc], hv⟩⟩).elim
      have f2 : val g (tri pb.val pc.val pd.val) = false := by
        cases hv : val g (tri pb.val pc.val pd.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pb, pc, pd], hv⟩⟩).elim
      have f3 : val g (tri pc.val pd.val pe.val) = false := by
        cases hv : val g (tri pc.val pd.val pe.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pc, pd, pe], hv⟩⟩).elim
      have f4 : val g (tri pd.val pe.val pf.val) = false := by
        cases hv : val g (tri pd.val pe.val pf.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
      rw [val_tri g pa pb pc hord.1 hord.2.1] at f1
      rw [val_tri g pb pc pd hord.2.1 hord.2.2.1] at f2
      rw [val_tri g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
      rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
      exact hm6 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1, f2, f3, f4⟩
    · exact holds_taut _
  · split
    · split
      · rename_i hord; by_contra h
        have f1 : val g (tri pa.val pe.val pf.val) = false := by
          cases hv : val g (tri pa.val pe.val pf.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pe, pf], hv⟩⟩).elim
        have f2 : val g (tri pe.val pf.val pb.val) = false := by
          cases hv : val g (tri pe.val pf.val pb.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
        have t1 : val g (tri pa.val pc.val pd.val) = true := by
          cases hv : val g (tri pa.val pc.val pd.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pa, pc, pd], hv⟩⟩).elim
          · rfl
        have t2 : val g (tri pc.val pd.val pb.val) = true := by
          cases hv : val g (tri pc.val pd.val pb.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pc, pd, pb], hv⟩⟩).elim
          · rfl
        rw [val_tri g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
        rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
        rw [val_tri g pa pc pd hord.1 hord.2.1] at t1
        rw [val_tri g pc pd pb hord.2.1 hord.2.2.1] at t2
        exact hj44 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, t2, f1, f2⟩
      · exact holds_taut _
    · split
      · split
        · rename_i hord; by_contra h
          have f1 : val g (tri pa.val pd.val pe.val) = false := by
            cases hv : val g (tri pa.val pd.val pe.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pd, pe], hv⟩⟩).elim
          have f2 : val g (tri pd.val pe.val pf.val) = false := by
            cases hv : val g (tri pd.val pe.val pf.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
          have f3 : val g (tri pe.val pf.val pb.val) = false := by
            cases hv : val g (tri pe.val pf.val pb.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
          have t1 : val g (tri pa.val pc.val pb.val) = true := by
            cases hv : val g (tri pa.val pc.val pb.val)
            · exact (h ⟨_, Or.inr ⟨by simp [pa, pc, pb], hv⟩⟩).elim
            · rfl
          rw [val_tri g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
          rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
          rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
          rw [val_tri g pa pc pb hord.1 hord.2.1] at t1
          exact hj53 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, f1, f2, f3⟩
        · exact holds_taut _
      · exact holds_taut _

private def unpackClauseGo : Nat → Nat → Clause → Clause
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code == 0 then acc
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let s := (c &&& 1) == 1
      let acc' := if s then (acc.1 ||| pt v, acc.2) else (acc.1, acc.2 ||| pt v)
      unpackClauseGo fuel (code >>> 11) acc'

private def unpackClause (code : Nat) : Clause := unpackClauseGo 32 code (0, 0)

private theorem unpackClauseGo_mono {v : Nat → Bool} :
    ∀ f cd a, Holds v a → Holds v (unpackClauseGo f cd a) := by
  intro f; induction f with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro cd a ha; unfold unpackClauseGo; dsimp only; split
    · exact ha
    · apply ih; split
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩
        · exact ⟨j, Or.inr ⟨hj, hvv⟩⟩
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩

private def assumeNegGo : Nat → Nat → Clause → Option Clause
  | 0, _, s => some s
  | fuel + 1, code, s =>
    if code == 0 then some s
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      bindOpt (addLit s v (!sgn)) fun s' => assumeNegGo fuel (code >>> 11) s'

private theorem assumeNegGo_sound {g : Table} (hm : NoMono5 g) :
    ∀ fuel code acc s,
      Extends (val g) s → ¬ Holds (val g) (unpackClauseGo fuel code acc) →
      OptOk (val g) (assumeNegGo fuel code s) := by
  intro fuel; induction fuel with
  | zero => intro _ _ s hs _; exact hs
  | succ n ih =>
    intro code acc s hs hnh
    unfold assumeNegGo; dsimp only
    unfold unpackClauseGo at hnh; dsimp only at hnh
    split
    · exact hs
    · rename_i hne
      rw [if_neg hne] at hnh
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      have hneg : val g v = !sgn := by
        cases hv : val g v <;> cases hsgn : sgn
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_neg (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
        · rfl
        · rfl
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_pos (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
      exact bindOpt_sound (addLit_sound hm hs hneg) fun s' hs' => ih (code >>> 11) _ s' hs' hnh

private def initPktList : List Nat := [0x3457, 0x457a, 0x467a, 0x478a, 0x489b, 0x48ab, 0x578a, 0x6789, 0x789a, 0x89ab, 0x4789, 0x478b, 0x5789, 0x457b, 0x467b]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
  bindOpt (addLit s (tri 2 3 4) true) fun s =>
  bindOpt (addLit s (tri 11 12 13) true) fun s =>
  bindOpt (addLit s (tri 4 5 7) false) fun s =>
  bindOpt (addLit s (tri 8 10 11) true) fun s =>
  bindOpt (addLit s (tri 4 7 10) true) fun s =>
  bindOpt (addLit s (tri 4 9 11) true) fun s =>
  buildInit s initPktList

private def initState : Clause := rawInit.getD (0, 0)

private theorem buildInit_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) :
    ∀ qs s, Extends (val g) s → OptOk (val g) (buildInit s qs) := by
  intro qs; induction qs with
  | nil => intro s hs; exact hs
  | cons q qs ih =>
    intro s hs; unfold buildInit
    exact bindOpt_sound (applyPktQuad_sound hp hm hs q) fun s' hs' => ih s' hs'

private theorem initState_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) (ha : Anchors g) :
    Extends (val g) initState := by
  have hraw : OptOk (val g) rawInit := by
    unfold rawInit
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 2 3 4 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 11 12 13 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 7 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 9 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0x14a 0x1a4 0x212 0x296 0x66 0x68 0x6a 0x6c) (l 0x6e 0x70 0xe1 0xef 0x1b9 0x23c 0x138 0x148) (l 0x127 0x129 0xa5 0xdd 0xa7 0x5a 0x54 0x56) (l 0x58 0xeb 0x5c 0x5e 0x60 0x62 0xed 0x84) (l 0x18d 0x1af 0x23a 0xbc 0x17f 0x238 0x104 0x181) (l 0x236 0x1103e19e1151aa1a 0x48a157eb25bead6 0x913e018508a310e2450dabf 0x10a143668dc7ad7 0x1201851a1a 0x40284f8e200c284518f8 0x91fa8915ea1b) (l 0x24030c657eb5898022 0x13e57ca3a01260e30ff460 0x8f8d0688b5c2338f 0x47c681ee551185498d3 0x23e0f44d99071b10cd0a235a448820a24 0x7b82331028eafdb938d 0x13e6e8af84b3dc1186803b57f0a0f3a01260265c638f 0x923e018289ee4e41102309b1a01f55f931) (l 0x27cafb0e08c34098224 0x21e4af86888b44886c7e0a1 0x8af82700d 0x9f3740815f0a20967a9850d3 0x47c4bb8d886488c81a1082b4819a24 0x423eafc5187c5ae34463b8d 0x423e28c3e2d71a231dc638f 0x21ba00e48d122d711e8d423223)) (n (l 0x108fabf146b5c6338d 0x409028c3e2d71a2319c638f 0x437401c91a245ae1191aa23 0x108fabf146b5c6838d 0x834007850 0x4010240a35ae341c6026 0x2008120dd00757e28c3e224 0x9f040afc51122614b5cb9b8d) (l 0x23e080511225ae5cdc638f 0x40289372241a0e28231a0 0x812010097144489371ee3208916ba201a118519a23 0x4f82057e288f5372850804f393211e26c68b8f 0x13e6e8102bf1447a9372d66e50a1009e72684c84d8d1 0x40288f508f5a46815c846 0x4f932554e30b4c60 0x9f0400d15f8a23d4dca142013ce4c80808f136340ff38f) (l 0x40284f8f21c40195f8a3 0x90900195f85118c3403ea24 0x90a67aa2fb0b 0xa28ac6d106234 0x957e018511305ac1188d845 0x95f8070f88956b0500180f9ae8d1 0x489f57e080511225ae5ccbab8f 0x201448d423222) (l 0x211f040288911ee448b5c68046 0x209f068288912d71a00401138f 0x847c512245ae340080d2045185199a0 0x90081215f807144488f5224 0x10f257c86c5084511634533a24 0x240b11f57c018d0a235a44884da24 0x240212304e88c9ab73 0x402c1215f02012e28891224) (l 0x100413eaf8100a2244281128d1 0x208d144894d08d3 0x847d5f12244adca140d01a410422846 0x42468996b80708c31d1aa23 0x108f8a344cb5c0387c1a2e30230c7 0x848d122d700e11863223 0x20481468916b8070f8345c6046 0x913eafc5184e43624443806) (l 0x484857e28912006 0x4f95f260e3155460 0x12058241e757e28912806 0x209f37679d5f8a244a01c100d1 0x37651c6981f714b14eab8f 0x120100b09f376afc5122500e08068046 0x1227d5f85344a0d0a3b8d 0x209f376afd128341a0041c6028) (l 0x48f557c28d12006 0x120115f12308c88c9ab73 0x9008af851a2400e11863ad6 0x120100b04857c28891224 0x24242be14480512806 0x91ea28d6b806 0x900847d5f8a35ae31c68b8d 0x798525aee302880c688a9868c60) (l 0x12010240f31468916b80708c319c60d1 0x4146890690d1 0x240204857e28912223 0x24020481e6afc51224 0x100402c12079872 0x24020f3146b5c0384618ee303eb8f 0x4804092af86c0a3 0x90080588f1223424d49b89b)) (n (l 0x24b8d1448911189f 0x12124741220404c4cf806 0x92e35122232442344711f 0x100402c1255f224 0x123a11289e33e6844d806 0x900805824b8d886a38740a244a67cd0846 0x24248e824467c10006 0x8e3429a2518c67cf808d2e045803935) (l 0x100402c24c24abe 0x9008145132d71463cdfd34455001dc6046 0x120100504f0a2afd120a3 0x94480183e91e 0x1212428abf44828823006 0x20495ae119c603c 0x120100b049448b5c5104600e3408f1a0 0x120100b04957e89051046) (l 0x2424abf44828823806 0x2402049448b5c2391e1a0318899a0 0xb5dc62232bec408b38f 0x48040928916b8a208ee311111f 0x120104484957e89423006 0x2444abf44a278299475ac07c67b8d 0x804a3ad61a6d6c11b8e 0x121255fa250a651c038d36b607cba97157287dc7820) (l 0x480444a288d08d3 0x121255f853072118d08d255246cf3b8f 0x2008125128465ae080869a0 0x40100b04957e8941c846 0x957e14ca29f026edc862b8d 0x4804092afc4f05318c11c9bad66e4884f39a0 0x20080280b02a 0x1201024a2457e2882389f) (l 0x9008125122bf14411c1a917 0x401015a2457e288239a0 0x222423c7a84699f 0x90081251285319c3483d8c657e11c9b9a0 0x90081251287b57ec40101ff5a2adcfe38f 0x401005016 0x4002 0x2401821) (l 0x2401835 0xc1380f 0xc1d80f 0xc2181b 0xcf781b 0xd3981b 0xd8781b 0xde281b) (l 0xc5084d 0xcbd84d 0x142281f 0x14f781f 0x153981f 0x158781f 0x15e281f 0x15e3833) (l 0x1451851 0x14d68fb 0x2400b 0x24017 0x4f048 0x1251289f 0x1255489f 0x125a289f)) (n (l 0x125fd89f 0x14006 0x1d39821 0x28c03853 0x362ab0d 0x5d00c 0x5004a 0x12d128a1) (l 0x2701d 0x744698f 0x5104e 0x13c51a25 0x13c51aa9 0x13c51b45 0x13c51bfb 0x74879) (l 0x8e2ab0f 0x1ad0b6 0x4d03e 0x8e09d 0x8944ead7 0x8944eb73 0x8944ec29 0xe2d5489d) (l 0xd144ec5b 0x7808 0x9808 0x14008 0x1e008 0xaf008 0x2422821 0x24f7821) (l 0x2539821 0x2587821 0x25e2821 0x2451853 0x11c07827 0x9c079ef 0x9c07a73 0x9c07b0f) (l 0x9c07bc5 0xec07a75 0xed8880f 0xec07bc7 0x2600f 0xb44079ed 0xdb4079ed 0xe1407a71) (l 0x4100e 0x5d00e 0x8100e 0x2601b 0x4501a 0x4a02e 0x5004c 0x135128a1) (l 0x135a28a1 0x13450bfb 0x134d18d9 0x9f0ae 0x2801f 0x4601e 0x4b032 0x51050)) (n (l 0x14451a25 0x94239f1 0x9423b11 0x9423bc7 0x95689ef 0x95b69ef 0x96119ef 0x47024) (l 0x5c880 0x15f0b8 0x1ad0b8 0x4d040 0x8f09f 0x8944fad7 0x14027 0x23028) (l 0xb4028 0x1e03b 0x6803c 0xb903c 0xaf15d 0x29021 0x46020 0x4b034) (l 0x51052 0x28d12853 0x28d54853 0x28da2853 0x28dfd853 0x28cc9853 0x68c6d853 0x7487d) (l 0x9807c 0xa00b4 0x11c139f1 0x11c13a75 0x11c13b11 0x11c13bc7 0x9d689ef 0x9db69ef) (l 0x9e119ef 0x9dc2a73 0x47026 0x4c03a 0x5d882 0x99082 0xa10ba 0x15f0ba) (l 0x1ad0ba 0x2080ba 0x4d042 0x26c21991 0x68469843 0x6188a 0x9a08a 0xa20c2) (l 0x9b094 0x738a0 0x738d8 0x900a1 0x970a1 0x89450ad7 0x89450b73 0x89450c29)) (n (l 0xe2c50aa9 0xd1450c5b 0xa4239f1 0xa423a75 0xa423b11 0xa423bc7 0xa5689ef 0xa5c2a73) (l 0xa62ab0f 0xf69ea 0xb45c79ed 0x26c22991 0xf59d4 0xf79ea 0x9a08c 0x188b0a) (l 0x1e3bc0 0x9b096 0x748a2 0x910a3 0x980a3 0x89451ad7 0x89451b73 0x89451c29) (l 0x28dc5aa9 0x28e2db45 0xafdc68e9 0x3a5c7ad5 0x11719b 0x4d046 0xf79d6 0xe3cf7ad1) (l 0x9a08e 0xa20c6 0xb48c6 0x119168 0x68898 0x9b098 0xa30d0 0xb98d0) (l 0xd08d1 0xd0973 0x11a172 0x15e192 0x1601b4 0x16b222 0x1c52a6 0x160132) (l 0x1ae132 0x15f28f 0x1c62be 0x2212be 0x22e35a 0x15aa30 0x1c7230 0x222230) (l 0xf89ee 0x13aa72 0x188b0e 0x6989a 0x9b09a 0xa30d2 0x11a174 0xd8934)) (n (l 0xd898e 0x160134 0x1ae134 0x15ba32 0x1c7232 0x222232 0x15e192 0x169200) (l 0xd11a1 0x15f1a2 0x1ad1a2 0x16a210 0x1c4294 0x1101f1 0xd9936 0xd9990) (l 0x160136 0x1ae136 0xd99a0 0x1071a1 0x11a1a1 0x15ca34 0x1c7234 0x222234) (l 0x108201 0x112a00 0x112a22 0x895c7ad7 0x89622ad7 0x8962fb73 0x153a84 0x1185c5aa9) (l 0x1a2b20 0x1a2b42 0x1fdbf8 0x113a24 0x15fabc 0xafe30b8d 0x16aad2 0xe3e30ad5) (l 0x1b8b6e 0x1c4b86 0x1ae35b 0x1b8b5a 0x1bab5a 0x1c7375 0x1c738d 0x23038e) (l 0x826023 0x82603f 0x1028017 0x1028023 0x1805852 0xc5789c 0x2029025 0x2029041) (l 0x245a89e 0x2785d80f 0x6c4f0c3 0xbc4f0cd 0x4f013 0x7c4f0c5 0xcc4f0cf 0x944f0c7)) (n (l 0x280108c5 0x28067835 0x28063827 0x2806883b 0x28069843 0x1f0fc199 0x868cc8fc 0x288148c7) (l 0x2881e8d1 0x288228d3 0x8788620b 0x66d0f10c 0x4891120b 0x4315128f 0x4895328f 0x7a96828f) (l 0x69847 0x1111ef 0x88863a0d 0x88919969 0x88868a0f 0x8d511173 0xa10b4ab7 0x31d53291) (l 0xa98b4ab7 0x5cd532b9 0x684da0d3 0x4d0d08d3 0x268cf9fe 0x468cfa20 0x10019f 0x88869a0f) (l 0x8891a975 0x11119f 0x890cf934 0x34d49a84 0x34d49aa6 0x5d55caa6 0xafd5319f 0x835532d5) (l 0x34d49aba 0x34d97b56 0x1001a1 0x1111a1 0x890d0936 0xafd421a1 0x7fd69aa6 0xafd531a1) (l 0xe1d41b42 0x685a135b 0xa4dc4b42 0x8915fad6 0x1ae389 0x891b935b 0x891b9389 0xd6dc52a8) (l 0xe39adad2 0x118609387 0x89214411 0x1045a245a 0xb4a08c44 0x111169459 0x1045b745e 0xdba2f43f)))
open T8 in private def ml1 : T8 := (n (n (l 0x104630386 0xc07848 0x1201380d 0x12023823 0x140f84a 0x2c1284a 0x2c1c84a 0x12823823) (l 0xc2700f 0xc2701b 0xc2702f 0x2c1284e 0x12c508f4 0x13c7a0a3 0x1244f8f8 0x12c7c0a1) (l 0x47008933 0x8944e9e4 0x1140f84c 0x11c26025 0x2428021 0x1401380f 0x1400783b 0x1402181b) (l 0x144518f6 0x134508fa 0x1345091e 0x94f79be 0x3cf69c2 0x94f79c2 0x8944f9c2 0x14823827) (l 0x28c7e053 0x9cf79c4 0x22cc79c4 0x254c89c4 0x894509c4 0x64c509c4 0x68ce20d9 0x739c4) (l 0x22cf418f 0x860cd8b5 0x28554ac6 0xd1450ae4 0x894f5133 0x7a913943 0x234f518f 0x7a8cf8c5) (l 0x7a84b991 0x684f50cf 0x28d129ea 0x894519f8 0x89451a1a 0x868d18db 0x10d0e9 0x9b954933) (l 0x9b8a1aab 0xb5d3721d 0xb20a1aab 0x28d642a9 0xafd640e9 0xd1499b0a 0x50d85347 0x82db8b0a)) (n (l 0x28da2b18 0x28da2b3a 0xe1db227f 0x28da2b64 0xe2474b64 0x28da2b7c 0xd6c74b7c 0xfec99bc0) (l 0x28dfdc4c 0x11c9b89b 0x26cf7191 0x7b8d08d3 0xc40d0b75 0x8956bad0 0xe2d54b6c 0x895b9b84) (l 0xaa620c22 0xd161145b 0x89614c3a 0x89614c54 0xafda238d 0xd11c7ad5 0xafdc6b6e 0xfea22ad5) (l 0xfea30b89 0xd6e1245d 0x109230b89 0xd6e1e45d 0xafe21c56 0x115a22ad5 0x1f092891c6a2326a4884708d 0x944910c4da23130085b9ad6) (l 0x480402e8915f8a2136118d038d 0x1256b8461a63420889f 0x1f0928916b8a208c1111a820 0x121256b85308ce306815f7884d5c791f 0x1201024ad70a611865b8c1a027810b8f 0x120100ba2457e28819846 0x401005224 0x1207d1289e0a60f5c6c4351c66c69046) (l 0x480403a07c12a25144278612be 0x1004 0x2a24246af90d8fb 0x4890242be 0x2448120d0223 0x28a371f1850a07b 0x58c28c56a8db6b6134ae8a1 0x489024046) (l 0x912048 0x4890d02d6 0x209a2ec6891e 0x1049340b5c232be 0x22423c03e089732eae3c12c44 0x4a2413c8d422134 0x5446a9c3bb5b6e718497923 0x244868023223) (l 0x4644516861026 0x4971f1850a09f 0x4890d0046 0x122434088dc7050 0x2448681118d1 0x25ae11d5fc1133c081b9a2323c281c780e 0x25ae11d5fc1133c081b9a2323c2801db8f 0x29a04440f4078c713cb55a2851)) (n (l 0x9121a0 0x891c735b230f1937169 0x4891c7047 0x91238e 0x4481251191f 0x1224 0x44a09d6b847 0x96b821) (l 0x8072d7 0x256b0533e0314a2b8e 0x218a3189bc2871f185672d1 0x628c6851185681ea 0x4038d0047 0x14128d371e11568293 0x271e7acf3ad1 0x201c681c7845) (l 0x44a680232d2144ae4f5020 0x201c681c7c61 0x100ad6340119c70d0 0x8071a0 0x100e71e28a30847 0x100e71e34851461 0x100e71e34851047 0x680d3845091c6c61) (l 0x80738f 0x807047 0xa6841cc61146e189b35b 0x100e 0x138f6b628a30937 0x138f57e314298492d31809bad1 0x3d5f8d141e20e2f443 0x4e3cd00d2) (l 0xf18c27954134 0x271e34e308a2 0x4e3c69c61 0x51804f13244ce2cb9827 0x4e3cd00a2 0x9c79a0 0x4e3c51461 0x11a113ce2cf7027) (l 0xa271611d54829 0x138f 0x44a0356b937 0x10a2 0x2 0xa208e30d12ad68c248862b8b3d07a8f2029 0x144681c78d244b18402b8b 0xa208eaa568029) (l 0x187184f813728b0a026b89 0x44a02585373 0x511a0024e3c69225 0x511a071e3496bc61 0xa6681c78d25ae3189b809 0x2edc7c115aee1d8804d51e82c8a896 0x1c7c1162057c4b444 0x14c2695f19ce25112b5) (l 0x53340e3d5fc11186b5e3031078c3189b84d2be0d5c4896 0x28a895691e80840855c8c3 0x69a258c2b406801b 0x511a071e118222258c07a960809 0x7438f44ab44f515f71622d5a935 0x34d12c600fa3411338b4ce4d0fe131 0x34c10abf41f17846c43 0xe2c0daa9)) (n (l 0x144681c784608889630009 0x28869a258c0b40af8211a10441288b0347adc5b8c 0x41a08091222 0x288d038f1a609d12461 0xe3c69a241a08040d134 0x1c795f0430456bb8756a22c9aa23 0x69a241a0aa106934 0xa271e34d1215f1a0d140d134) (l 0x1c795f82222c46444 0x38f5aec2622a23 0x1446800738f 0x129b912ad7 0x25e020143eb4c85c45 0xa271c02467a25 0x1ce3804bc05ae88dacad2 0x14468007009) (l 0xb5d12935 0x14468007225 0x46146257d69ad14484dc2483371645536223 0x46146257d69ad14484dc26849066e2c8aa23 0x1a071c34168a241a6e2d3911509a4d40fa0f 0x288d000e 0x511a0 0xa2448e380438b) (l 0x5138e0fa31898b8a18a11d3a35b 0x2891238e 0x111b8f6e6f188d461 0xa2010db4239eb 0x342891c78086e63484dabd0420d630120 0x1448900435b 0x1a104b185c68d3 0x9b89b8c2e3469098) (l 0x28912008 0x51224 0x144e380435b 0x5138e 0xa201011cf52bf 0x14402023b5b 0x28804047 0x288042bf) (l 0x144021ad937 0x2880435b 0x51008 0x512bf 0xa2 0x8c 0x122 0x130) (l 0x5ae14dc7c61 0x41a057ed6d12047 0xe2e3082518a0194880b 0x40461a6130f8147242fe9c5b8e 0x216b8467f4e3c3ec61 0x8916bb7308c34c261f026c02090c61 0x222f88108c8916ba23 0x81a68916bb733e0e3c4cc61) (l 0x808c8916bb72 0x857e10869a24 0x20d02bf 0xd184c5ae31c6d025 0x834089050b5b 0x41a0 0x8 0x4)) (n (l 0x53 0x7d 0xb5 0x1ad826448b5dc7223 0x1a01a48916bb8e 0x71f1850a04f 0x1a01a4b5dc7c61 0xa3b5b402b5866b8e) (l 0x6815f8d2 0x15f8468c0e2d0704f 0xafc69c60444068138a0 0x57aa9e2e9c5 0x2bd44a09e30b8e 0x2bf3f27ac0d0fc8c2d6c631c5 0x57e89413c61 0x2bf8c0d6cba9c5) (l 0xd02bf 0xe363084f 0x68112461 0x681b984f 0xd0224 0xd0461 0x1a0 0x200) (l 0x222 0xd1 0x21a 0xfd 0x157 0x15fa24 0xafdc51c5 0x2bf) (l 0x38c 0x442 0xba 0x28f 0x38e 0x82 0x3a 0x224) (l 0x2f 0x94 0x388 0x1c5 0 0 0 0) z z) z z z)

open T8 in private def multiLits : T8 := n ml0 ml1 z z z z z z

private structure BR where
  wi : Nat
  cur : Nat
  rem : Nat

private def BR.at (t : T8) (wi bit : Nat) : BR := ⟨wi, t.get 9 wi >>> bit, 1024 - bit⟩

private def BR.read (t : T8) (br : BR) (w : Nat) : Nat × BR :=
  if w ≤ br.rem then
    (br.cur &&& ((1 <<< w) - 1), ⟨br.wi, br.cur >>> w, br.rem - w⟩)
  else
    let got := br.rem; let need := w - got; let wi' := br.wi + 1
    let nw := t.get 9 wi'
    (br.cur ||| ((nw &&& ((1 <<< need) - 1)) <<< got), ⟨wi', nw >>> need, 1024 - need⟩)

private def readOrigIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (512 + x, br)
    else let (x, br) := br.read t 13; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (d0, br) := br.read t 1
  if d0 == 0 then br.read t 6
  else
    let (d1, br) := br.read t 1
    if d1 == 0 then let (x, br) := br.read t 10; (64 + x, br)
    else let (x, br) := br.read t 12; (1088 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (p0, br) := br.read t 1
  if p0 == 0 then br.read t 6
  else
    let (p1, br) := br.read t 1
    if p1 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 10; (192 + x, br)

private def runProof (t : T8) (ci : Nat) : Nat → Clause → BR → Option BR
  | 0, _, _ => none
  | fuel + 1, s, br =>
    let (b0, br) := br.read t 1
    if b0 == 0 then
      let (r, br) := readOrigIdx t br
      match applyClause s (decodeOrig (origWord r)) with
      | none => none
      | some none => some br
      | some (some s') => runProof t ci fuel s' br
    else
      let (b1, br) := br.read t 1
      if b1 == 0 then
        let (delta, br) := readDelta t br
        if delta < ci then
          match applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => none
          | some none => some br
          | some (some s') => runProof t ci fuel s' br
        else none
      else
        let (b2, br) := br.read t 1
        if b2 == 0 then
          let (r, br) := readPktIdx t br
          match applyPktQuad s (pktWord r) with
          | none => some br
          | some s' => runProof t ci fuel s' br
        else
          let (code, br) := br.read t 11
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          let subRes := match addLit s v (!sgn) with
            | none => some br
            | some sSub => runProof t ci fuel sSub br
          match subRes with
          | none => none
          | some br' =>
            match addLit s v sgn with
            | none => some br'
            | some s' => runProof t ci fuel s' br'

private theorem runProof_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) :
    ∀ fuel s br br', Extends (val g) s → runProof t ci fuel s br = some br' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro s br br' hs hrun
    unfold runProof at hrun
    generalize hr0 : br.read t 1 = p0 at hrun; rcases p0 with ⟨b0, br0⟩; dsimp only at hrun
    split at hrun
    · generalize hri : readOrigIdx t br0 = pi at hrun; rcases pi with ⟨r, br1⟩; dsimp only at hrun
      have ha := applyClause_sound hm hs (decodeOrig_sound hm6 hj44 hj53 (origWord r))
      cases hcl : applyClause s (decodeOrig (origWord r)) with
      | none => rw [hcl] at hrun; cases hrun
      | some o =>
        rw [hcl] at ha hrun
        cases o with | none => exact ha | some s' => exact ih s' br1 br' ha hrun
    · generalize hr1 : br0.read t 1 = p1 at hrun; rcases p1 with ⟨b1, br1⟩; dsimp only at hrun
      split at hrun
      · generalize hrd : readDelta t br1 = pd at hrun; rcases pd with ⟨delta, br2⟩; dsimp only at hrun
        split at hrun
        · rename_i hlt
          have ha := applyClause_sound hm hs (hprev (ci - 1 - delta) (by omega))
          cases hcl : applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => rw [hcl] at hrun; cases hrun
          | some o =>
            rw [hcl] at ha hrun
            cases o with | none => exact ha | some s' => exact ih s' br2 br' ha hrun
        · cases hrun
      · generalize hr2 : br1.read t 1 = p2 at hrun; rcases p2 with ⟨b2, br2⟩; dsimp only at hrun
        split at hrun
        · generalize hrp : readPktIdx t br2 = pp at hrun; rcases pp with ⟨r, br3⟩; dsimp only at hrun
          have hq := applyPktQuad_sound hp hm hs (pktWord r)
          cases hpq : applyPktQuad s (pktWord r) with
          | none => rw [hpq] at hq; exact hq
          | some s' => rw [hpq] at hq hrun; exact ih s' br3 br' hq hrun
        · generalize hrc : br2.read t 11 = pc at hrun; rcases pc with ⟨code, br3⟩; dsimp only at hrun
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          have hv : val g v = sgn := by
            by_contra hne
            have hflip : val g v = !sgn := by cases hv0 : val g v <;> cases hs0 : sgn <;> simp_all
            have hadd := addLit_sound hm hs hflip
            cases ha : addLit s v (!sgn) with
            | none => rw [ha] at hadd; exact hadd
            | some sSub =>
              rw [ha] at hadd hrun; dsimp only at hrun
              cases hsr : runProof t ci n sSub br3 with
              | none => rw [hsr] at hrun; cases hrun
              | some br4 => exact ih sSub br3 br4 hadd hsr
          cases hsr : (match addLit s v (!sgn) with | none => some br3 | some sSub => runProof t ci n sSub br3) with
          | none => rw [hsr] at hrun; cases hrun
          | some br4 =>
            rw [hsr] at hrun; dsimp only at hrun
            have hadd2 := addLit_sound hm hs hv
            cases ha2 : addLit s v sgn with
            | none => rw [ha2] at hadd2; exact hadd2
            | some s' => rw [ha2] at hadd2 hrun; exact ih s' br4 br' hadd2 hrun

private def checkOne (t : T8) (ci : Nat) (br : BR) : Option BR :=
  match assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => some br
  | some s => runProof t ci 5000 s br

private theorem checkOne_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j)))
    {br br' : BR} (hok : checkOne t ci br = some br') :
    Holds (val g) (unpackClause (multiLits.get 9 ci)) := by
  by_contra hnh
  have hass := assumeNegGo_sound hm 32 (multiLits.get 9 ci) (0, 0) initState (initState_sound hp hm ha) hnh
  unfold checkOne at hok
  cases h : assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => rw [h] at hass; exact hass
  | some s =>
    rw [h] at hass hok
    exact runProof_sound hp hm hm6 hj44 hj53 t ci hprev 5000 s br br' hass hok

private def checkRange (t : T8) : Nat → Nat → BR → Bool
  | 0, _, _ => true
  | k + 1, ci, br =>
    match checkOne t ci br with
    | none => false
    | some br' => checkRange t k (ci + 1) br'

private theorem checkRange_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) :
    ∀ k ci br,
      (∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) →
      checkRange t k ci br = true →
      ∀ j < ci + k, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
  intro k; induction k with
  | zero => intro ci _ hprev _ j hj; exact hprev j (by omega)
  | succ k ih =>
    intro ci br hprev hok
    unfold checkRange at hok
    cases hc : checkOne t ci br with
    | none => rw [hc] at hok; exact Bool.noConfusion hok
    | some br' =>
      rw [hc] at hok
      have hci := checkOne_sound hp hm hm6 hj44 hj53 ha t ci hprev hc
      have hnext : ∀ j < ci + 1, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
        intro j hj; by_cases hje : j < ci
        · exact hprev j hje
        · have : j = ci := by omega
          subst j; exact hci
      intro j hj; exact ih (ci + 1) br' hnext hok j (by omega)

open T8 in private def ad0 : T8 := (n (n (l 0x80f1cad100fbedc1b6080d6b0f9041124262181821739a18fa96e17a1a66aea6c81f3847c1c04d782b34ac136e0ae2100db1bac3e41044909866062f020c13809af1b2085ce62b04f42724e0adaccc12408d70016d01308821c0794a0ec4261000418c1e0e2bab4959531a206c8b57f0609c04159ad0ead3821c0780204d4ac2 0x830040221143214c13e0f45893c6be17a2c29d2c0e03c4f08800a228438162962c09bc228000051cae0a278d883ef81c4f131b740981ef82452c4ac4350c22dc04036c6eb0f90411242621818bc1b2085ce6863ee5ed59d884c040940201115f429a1496c00a0af21456b44e8e33a33e19810da2944c7ad1386c5c086d028209 0xc11175a10f4618081c21e5804010f5611a8621da6c22142ce87e2cc80e2ca9e2e9e304da9b437acc34e38310ddac04007a983883109008420088293b811924600480280aa8581483294d05c6cc021118645a0841e4104482a2098bf3643802302114203450021090b2233dc7a726120060e01f10716340705818c0a0521be22c 0x207c10c16044ca4306d82037031871079102d8a434058a30c802018c220460982c0407802207c10c20304db80b07e106650f012c2280221836c100792131f8250940b08ec6d815d40c71039f9f58ac8227a80110030104b07e5403c04a02207ca50218f8838b4a0383902001b103302f00a0001c80a0440588383e00e42c5108 0xc61101c440009bb14a130dd10802243c0f821846f962d1be6e44c8503c87814802c02008032d994c0084403630e2102e1a02c260080322114b67520a40b40a07914812c010e20946d8128313eb089c724100c62f19fc1e04609c3816938c020650030c1b6080a887918a0b491a28c3200406308811b8de098b287e2340207802 0x8180480c2a14c08c0f400cc844c5381505e554840091507085b57041780100423830d902d886300f46f1b08500642a854c018542982d6b76008e00a001a00c2386814e0bc008c1844e3d3a3e0b061120ce0045a9124df82c0286f8a0d4c026e1904c22c31801089ca40674d0236381037a0540a001804de11114a4264c0105 0x82a05033dca4066110020185412804023e1a948a9199c43e094041719a422047020125478a368438c611e56801001d64348e4392c2a004e2111202e2a715b258289c50ac02319255c170041d22d1e21916e4e9608383c820890545c31fadf303dc5b50908e933cfb36e921220302022d7096c90127364e222b15252756140034 0x22c3d026022086001940bca0a278d891150f8e415b980a0815cd2e48581488c063366010008243200808b1c0a05205d4198447284c0730104938c0508b8520620b8a9a066100980850ad8361011383000c67f07811958b4d338b055028148175066a61c60041cc1c420228b8a5c1240008b7a0200802204601898458630200b8) (l 0x41211827a9a30609ca0160fc20cca388251b604a006527d609aeea9e7280583f083328302ae0cb00056c4ce32366a1ba0e48151882ec8cc32c3cb000052b63a0008e702a0084780c00308d430b0220b388aeaa831881904c0441e863003021c820e0f8038ba21883d1180207082fa008150040d1e11886c101627855041d057e 0x80c31952fa86647c1c33d86814e3e47a755b8de32a878031c5fe8b5f12f69d0215af486440139ad8311059844ee70180f00b057012238541c1231cb23639018d4645080d140006ba048ac07a02a0d1e312d0af28614bc238c06468717c3272426030008818f00b0220b34f8641620c002207d964d8c38840b8680b09802000c8 0x4607a38dfcd0684e91ce304a831e0220b31705403a2443207180c44b8d0316160b36591d13a3029381f071bcc348d9a0c09987303202e1333491938c30093a0051af9819078ebe4707402fa2c8541a3c5c04805030a3207180c44b8d0316161c5f6cc780c82cc03af07c17f5cc2a61f07080c5f90cebb2d83dd8020fa024470a 0xf2314518a4016020488271f39e6e02281e1127043e0268805ac0758d80a0b01e8331ce00a000ad81917c39024c2603000811a8681858110992a8561523d03202070849830008118860138006110d686a54f07e2486500700241a8609ea7b148c78000ca3d38289e3620b5804aa18ac2b80911c2a030c694c1a0687c069501a60 0x44e591ab15888b826287a8611abce45233e806a03c4241831ca0dc61300091103200800c1846632c32229199a80f19171bcd4467210f821b8bfc9a158c898308ef30080eb958089c08020b8c02551220f1e2170ca0660f1122d2a4114628a32a01e43c0a415412c900018264c04030aa3e370b009165905a00513398ac868780 0xc4a914b67498c5e67bea61138c41e04635688b8ac04c50f2c06639a014000e93a239ca0c0212619192d16c9542b0397502202c10464166020024840f0040100868839e68a10e3783f04a00a000010416440932580b07e0f584c1d02202c01c55092372018102980200e2482882c46008093358c3a5e121156078248e58863178 0xd0420741cd26018008610c8c7183349c403409542b095689758c620094cb29b998a84880c02588d0160fcacc7ac265901d1630786c7821129802182b10204562d00950cb7c628a30f21e05200b0102c7b25918b4143a4546251636e0c520f0e37f75894101d2163908c4a4abb106e3f489082c22281e22f7621106062cc76106 0x8904999cea87e2d008c44c3459c3f899611190630030204560200e32299c5980c8b03188f03459c4cb088c846008002044e81c2810f5034c0e32099c598b30cb24401c670118de8f422c4a0372130c7a0106b18e41e008020550073cac6d5640562a404c4385029f3c3580b3a6080f0b58d8d4dc08a0c61e056584b1131826c) (l 0x507a40104d641e53a41e132e8775120462b0339d50764ee022019268f0fc068b38323b01b42cc424940e1475050cd314c75438a6590e0bae1b01c8e817c085da0e88000146550e687248b0147261b3ac490360cb18648c8c91903dc026d0641660a0f42545f0e40260e29940e0a12cd83289863269924941d8004123115823 0x165905a106ba05440f04522f7dc814102530040040807c86b328a167910488144021583fa54809ea60f05a02cacea1f574c1f907844b388402263ea860cda48bcccb20a685a334a2ff8f939b3287c5cf03c114b005905a45fe3678cfedf18a050518592c0050359518941685990b663178ac661020020650131ed7641d175c00 0x3456811086425020768b68150030601a2d0224009cfe20667b9088d43c72523321507c10e93717c1e090b60d2a2115ac269db1a44943d2c20768900d1a0a801da81005a2131281c023b481a183119a13f809ab44814505164304c90f8a15805b40e2f66dd293085c38004030600f103b407f244046d0a68108020d5070c19f49 0xc6fbcc8f404004030261112e388b5784f076090b804722355bc270ad0b62b090039808570231130d011be65a2d47744e87f08c5dc08b445224b15535083e34e9121a8b71c31a6444a0200803808c7cc42061130080f1030102d01b52296924a110ada4180089402043a3cfc6630021c064221e0183004844f3f1844318042d61 0x6c1cd00c2a0911e338c8551a2932ccb63900a8950365d0249267f9180120661e4dc7b59e82d80c03435a9ac47f3b36e810bad4e130da2063a053ef8480b25ccee061bbcb70cf1002b0e0818ef048a7189d1ab4d521f949c198ef0d42b4b9044a560f98042d81a2d40802d1de0904d4aa89dd22f7b48277dc49301e063118081 0xb1c90cc6801b3ac064435f052ad3b46c76d02a0060c0cf7190598c56a70081a0da0e814c481348995750985e31b445b08012e82a76034c180683683a053ba1e23c22e7761a236689649c0f412abc0247c9b649b15f16210665867a1166c4d87802515d46c1546d36804a2711c664559269e3940e80b61b46bd1861213a35c97a 0x5f562d617ab26182aa404fca0a1e21804ee16a1abce6e38f0e11846e4706605c360dd2b90142f02ceedca00d6424b5685b1580e67f1f3010930462261a12211cec80303e37089d44e2688dba619231b641100f880d81713378c9b5e12e82e649220824012135f908ebed9d6196474bb8cd19848c087c12daa17099c64089a48c 0x8f0245db8ea08327902024e967980288702c37ea9e048bb70162f08512166b1be4317fe5c3813fc0400611aaa419fc13143caa1585f0130295118bf0b046c0006601404c1101602952c0662360000280a0260b00b951178289e10cf88d7e766dd02176f50f445979032020708498300088184c650de114000028de28289e1bb) (l 0x10cf0a153ae2808c1890e070d04eaf11c24e338547eb4cd7e01ee0a2f20640b55d43ac2cc440581e01300c53cd030600100d5d0fca004e8f396070546008940b53300000a0747011662202c042a3d230720f383108648c24ac02454feb08942a008610347887161117bd0f0193038aa1240e84680404ac0e2a84903a0105683f 0x80220e00f821cb5b8bec7003249c61ca46602a0082852a614252ca46f87255340cdc84e509802aa2182ca8f01800633fb8e984707888ba67161845a7d1d387195e8780c993e8a04e2a3484fa6d08718c23cad00200319fd331802164b11a0fcacc740f005d6f60262879542b013a8242b8a83961bc47111b888c309013af66dd 0x2c0f00980629e68183000806ae87e5002700f6570122385406195028d01cbea0de022a5129501d0727a4758598880b03c0026c01e81938828585406025098014a9014a0100417184400b7e1c540076006fbc054480e310009402009a804899ba032114de015120190128040100c6111c6fd800607a03850b0a9e81200949490 0xa348e00e5378470fa3988fc0082850240136c811c0ce9cc022a092a3c061d18cff3165121c92a03a7a4758598880b03c00254ce2c5a74e2f43c064ca67240654085220300962340583f2b31eb1d03c0175bd90e013143caa1580485715072c3791185c090e5a47013a850a9d71400954cc142fcbc819262c2d5751e91d616622 0xacd244d5b28039f973d106e725a9c04006218cfe88b846b7b21c2a404c50f2a8562360282c07a046198e700000a56c5f0e40260880b00028c81e81901038424c1800440dbc2280000506004c11016001501041625649b64d79011cd539b261828ac548098a1e03ec43009d43579d2ae2ac06d80bb1a10182b8cc0122a02a0120 0x5b32980c2834b523f3168141021e45204b01f5010d9ee42050755c5f00c67fbd8881d2418281aa013ba281e222e2b152026287960331cd000014749d11ce506010930c9d9f0fa4b3110163e34e1e0327e61bc21c2507e000014010416300932580b2b31d02202c01c5509211a01012b0c55781f8358080221f8005493058e82 0x242530041ac2990205e052a1a0ab03c24805807093b0d656a71cbbcc43089ed23562b111704c50f291019b579c0bd815b84b341081d073498060025c6f2c1864c0b1c00f22550ac6643366841804af03520f11172996501950217624412c12c4680b07e5663d61307458c1e0ea2dc815a8500276046cf0290830e9a058040107 0x205a37c62815aa8c3c87814802c02008253c10754b25800a06b0165462505a4048344131d881b16e4039cb8bed98c5e113d041e0d5a22e2b013143cb0198759000028e93a239ca0cfc004755126193b3e100bf49542b0ea2922202c544641660200214a83c01004021a20e798082504164992c0583f0260e8038aa124032a04) (l 0x2392bc2c938761180c206ec463c8030ae0022260c03405c08c330e0887950ade14e8b62b09cb890f988c3380600222646a0d06a13392919bb083e08749b8be6938a641e222ea914d9a0840e839a4c030012e2c186463979c0807912a8561d75997591129965019502146012c4680b07e567b10996407458c1e00c2834b21298 0x3958ae1043c80d06d12830c460eeabe0241dc49d2e03b689e5bc00952b863b48b64801183983c40c042b452b008ae1e406804d0587c30ce58702a1138078790301a002590e01f0239280f0121041212a09afc80cc0b8210023c280c774eca4980615c044020300d06d0740040d06108ca20c0984440213d771b0c4a0412e009 0x609ede44f1a7893c2812d823b043649b85433f8320b3579df300801db47812b42b506840cda0e82b10900a0410229730357877122212ad3b00b81c0460841c004032933da3c8030ae00206814aa503078d18481fb445ddf5416a96076d4ae8ac62552f605b3d61a0198830da1549067b02d8317797ac149258e67f1f3498232 0xfd3fc9fd4fe294b7ed148880440a2095907e902dbec0fca871db2d24942211b405760a6df84fba7d93ea9f44f9a7c93e29f04f7a7b93da9ec4f5a7a93d29e84f3a799104120f2a0492c08e7b818c022f1e31c8c225405c108380132b203118933da3c8030ae11324a44178ed188145bcceb80000a0f49d2f1ac8230794841044 0x5aed3b4e2c515ae8e2a514a8a17b4790ae12644ea26512a891446b83e0d62d62c1ddc44a2140e6e2050fa87943aa1c43b286d754869432a1850ba85942aa14539837b06b60cec780460c6e135092845420a0f50721d159f508354189d402fb82d414a094f1704281d40ca05502280d4048a942b2015142b01e8118ad6ad70027 0x41501800490548089748f0fc47ea3e51ea5685b03415aa3c5670fe476a3a51ca8e102c8dd46c89e421887497496146c27d84dbde0a171aaa4f53097719c67e2024dc68a335e10b32cc23dc26456456116d334ce7ae32c21dbc6f1bd5a75c75f27116a180601806ed6f9c64820d83fb15d5288c5460a2f51728b502609a060f6e 0x729b54d8a6b42729a94d285955a268533a9994caa64531a9890fea61530297d4bca5d52e296d4b4a5941921a4b0bba4aea5652aa9510f8a5352924e8141944801d503c9454a088c5b33b80c68c6010e4127a93949aa4c5d31be496918020129061c2448929724e71b82a2492a4844c2a038c15910e80448ea46522a911486a42 0x51fd492591c54aad6450b149a7bc8383e0ae4b9a7aa9e2a853f566d528710a45520866547a1694728d04503e51a89c5462255134bc0136a8b48b17e514a89544281143a6f1432a15508a835412a056e86d14029fd4fca7d5be2062f0b193e29ed4608b0c31844f4a544f2a7853ba9d94ea84f53a243939a9c94e2a7045326f53) (l 0x8552cb450d5c6f4a8b128cca342844325ea8b8acba8b6a2133dd9852ab5a54315a550f8a3b06850a765729c0b584d0025c0bc519d542550543615eaa2cd42c020564c3e0a31a500801c1ca520878b4a27b954643eeb02ac2ab12a28a30adaca4d254a6b2e12d03627cabeab8ea07b970a2baa44a491ede3128c6a6a0e358147e 0x72a391a94695188321a5510d4445179698463f8eea113d15aa593416959c1701881c6ca88aa328e458072a2ea8daa34a8c4190d2a886a2228bcbb18eea0f3b4ea95ad65d2e8257579eaad6a51cd55d52ab6015925578380b044e2964c3fac4a342845185761f18980e03203850e549056004802c5115592527079008254250d 0xbc270ec0700d2a55ac4658a2c1232aa22d3a9635f8c380643950e949152b105ca2410a5b0a711c02681c10053692a5b80af64829a4a93d75b007a0980ee05aa090d8a1aac6a191a1469510860a5f28baacc28a4d3533dc5e566542adec6a960a3b36a192b46a94062086aa3aa2635a8d2a321a552f543a515546207068532858 0x47a98ca60a99ef230605089c0234a8d6a3728d8a6b2ad6a9428447655b56aacaaeb2d835011d220bc768c41e600002851659a42082149512d7e024ca922a4ab4fa4cbc02c7a96ca37a8d4a2fa8d6a910de3b42c0592000051642c4a791fae0a0ae50d8a22a8aaa3ac8c60d54750b81c042074bf006854915845619402a56c9aa 0xb68d6e520809048135cb024d308a2f0a850b921659a57d4422f4615656406a52c47f012754955265a8d273e2c29041200909afc831eb5123489525c0b826944215ea0a0b050d8a42a92b11b20bec3d60cc68150a0b36352cbc7cd59254a8b125c2d595ca0a0365409475521549564559255e8c9ab1ca352950b616afa96581ee 0x729954c86af280342e66ff2ea660092a2707c55abd7055bd643479422764c5328c12000335f4fe47c45c14b85e801e1325a215561ac19f5155af5245027ec4a8b0a192d1332acdab3ea42aa842270f543806aa2c28c2a1ea88ead52b384b940e2bce37a323d6855a556a55ad51c50bb636285bb1f9f43009ea5413bd48825702 0x915358a1cb0d953450516b04a9f88058cb7557a3617e616c8365be8b41107d0ab910611088590c5308a3ea1c280402c14530940b51694425ab52cc0d16534956ac4703fa6f91414b54013094830001a2fa617efe47c45c56605568937ed6aa4647fcc19d41553cb0001a2fa754af91f11715aa154e862f1e94875043c83b0ccf 0x832a1628fcb51d6e84e51654ba42729a6a5ca7f14c7506558c4c40c3609e09683b05fa2f917a8bc41e04b50cd5923975b24d941551ad42e506542c5b2b1f97ea09ca2ca932b17b89aa33fb8de27ad6a8fef08d688bb4272832ad20ba53104d54485ca138d13514805717cda55d14cf75cd64314c52912876a192e1566ab245) (l 0xe6a08faf4a35a8a2ace00231908a4934c6e51e14175495477547d5b051606ea8c483243fe616c831d8f8e66287aa39235403f42bd441886a63a888a5bafb0c1af10e7e2da8b4a2e2864db51cdf333bebb408f8bea67b832a0828043c510c86c9a46a29aeaa518c6325aa3a17e806641884a21aad0ae95728b855c21ad562c6bf 0x2e0c47281003e5305170b0929ea31020142a3407638de31020047720e373580a72a64b05727830f0501dca5d06f588c43e442b8bec18dcbf717e5b0107ea100e209c38d421509de53105442698cfe9528661c0d219148c6bf41f2ad03897d036040978a62c5c0cb7172fc57c820087e1baaacf4848a6021e55a3559e90916600 0x70140772c53e622fc891286ca71a982a56ffe004cc81a03b04e0e4a0e29a6e37cb453d48018681c6e63629c0581090b81345515555580c02d8abf6424fd0280ee55554c25fa3f2074ad12e9e1c52e71a973ff823363de534894adf04cc81391122147250714d3717dd31054cf5fc87ea8110a5b00cf660aaebb1129cb61a4e3e 0x11016a178507164a1954575159469526885142f10fd4c55ff3020daabf2aa0aa729001f54205fc1f90136420e17003c8b6973303857310b1847ff0519fbffd03f5120852d858e8e01346015825115cc65320e3500df0910772fe244a7ea8e4a0e29a656f87cb09968362970fe0a7a9001f54c54aaa984a5e074a5d09a1c0b191 0xc25d5de0daa402804b40c0b7107156054bb46100d4b41d819d4545091427790ca450767c3070f3299086451b54715fb8c0aaa4a1228247f52014c74bd2930a4cadc66cfb43ee9d988be45fa2f117aacb42023e48652ab2d94940550542051c547654a1406790838f8aaa1e24c5e63191dee378c467f16945851a14228134c924 0xa0d8b032c250a4844257897fe4b4c08c0a900aa9aaa2aa92848a402ce4b01575108e0a70283884878af864cab86428bb8fca1a6c7554cb165582d99a4a598f83b2848aab2b02a38ad463228b2a122c8633a8dab21ec8a007166a5811114b0699151554946d51c5472590d815049c0a12284eed0f8fea3aa8e41f54b546a584c9 0xadac9e163f822681b4a3d2a2ea8c2bb84a153329a60a1e28ec3a544e5a883d5c01332d2dcc5a6936732d19494c00087351d1583500886a00a9cda493eff88a02e968a32d07eb10b9949ca00083b5b411d0a3b04e0e6e37d9e9b328d222328d6a09ab8698fea97a8702c944c942139d42354488aa3528043340542050e0699449 0xaa21eb0a8e637a8a4e279140002e10071395a835aaa6aaa29001dd47656194855f8838dcff2b5050524ba174a0221d96d844f0034422aa4aa9a9005654027528ec138a14c540242809c60c92b6a94415a08383314401405d2d75351064a4270282d645d04052595687dcd6a13c687c825c19410094a41405d0405270832de5aa) (l 0xa8f0ab96adadb2ae64d09a8590c314559e0f0a062dc3bc780be2a0008152b528c0671b144755891e8f7f719c6a50214485c2897005581a980110f0a01a559554556d4ce49709c090bfd30c0904098630a4cc27020aabc3355c0705e6a608be1342441dc1f551a57708e2dfc4ad506511d406761d442090c84aa1c16269894a22 0x3c5e717f8cea3c2b0eab193001a8c8639a8d6a432ad2f6f2b75175a66ab1239cd318c27f56d450440c200e282a51001a85a84f2d66dc58304f533d1a867857a329559f0fd7804e64e13aaef14a130b17fdc40f1262f38802801c6105a941a8a94b6d5b48bac8e79a03c28185f151a546d42054c552b528d62698c6033850ac3 0xff4c3024102092a411acf9a982036ddf004d4105910170f33b83fadc491c54794225bf896ab464a2d5c09d489558d4d95019f82c1155507551d4b9534c334d543822456504892a970095c0d4c00881c1ccb511b1572ee1435a86bb0a142951cd4865fb80160149e5ac8e0b399384eabbc1cd4865b8136fe3131d1682616df571 0x2893604c096b81038dbc5e7215c556942d5b91124129406571a130490d142529c06004d18c563942179a8972e080df6c92ae1a7c12b7f727e28dc803618661c094564a4457515942264a2c9dca1528bea3107a500a04208ac2aaca01a160721895365427f131488557570a7f8015124c38682bf0f3064517d55333925c270252 0x70335abc8c5b9d260a6da9a6a723d85eb3d80b281c34d44e51455ea13c51033a8c4aa9c5434942c9c03e1ea2885cc5151c8cea4f16af0595224dc13d52256b3cbad1f5b9917bfc148147d56054a33383216650955134d9422f68c0670a953850082458537145952c544269a85b2000d2514144d50e172a671660d9f1d57f8214 0xb32a72a09958ee122542146375a1304d07a50091700e76c37938140c02dd488a701d13cc40ad2f2444516078a9caa3b04e06627a8a2a45abd817144e594d3e54fd792073a32964546870389a04c1f2a10faa64c28f84d174a131c9e8a3ab2994c4f514d5736b3cd3514547019ea3ca9c02e0652ff063d79374213072a8d01d82 0x1c39835202210b8472f3585212f525529b88db4a9816b824ea02934428dacf3695e4bc378abc1587123980251ac8d9577a2b95a9fbb91b080841d6eed5320d544caf186ba359010a5c5d891e512081153e0954b320d549513a56e3cd44702908a852ce82b54cf72e54020a01254298c92152697a255a958ab99e4af108cb80d8 0x8d40007bac5fe131633e159653e946010aa51ca4b55248c5a30885ea50182c664848217a9405097aa9e0331f04ecc5891314708c1806a12d4bc0a8a6f2bc18970cf600412f70b251908422ff08b5eb7a241134112514d5450304229e6c42adaa39a52a932a4ea942858a3da9471118a6ea9eaa74a19068473801ba80c40d03a1)) (n (l 0xdf698ac2402839878a8d4198c9a8a655aacfe74a910a51a7eaf905079c96ea5910b46091c9012814598052bf2ad209d5be9035eada87bb55d42a5598702be53e0be15ee953f0f360300e46fa14b22948b545544f7048043bdacc38101e9f05ec8f6501807237d22aae12eb61d4d35094fb5239d57527548b57e541a01c867704 0x8b3f91ca8ca8a4ac5ab2aa75ab2629914a5d2a7ca28382432e378c4a3a4972a6968d41528b76bb182aa2ca94038819a8d6ad00ab53a548d556555d52cb1a81e2aa8ab1b30a7ea9c48e15bd05955c54bc4f45083628daa08ad8ee4f827070ef42467b1640340d8b728485080140d593514cab53d1c1a2c8bf5020afc41b16e500 0xaadaabea5961f2aaca7e2b34b8e01441b1735c19188a3860a80f70116bc228c117845450fb671a466c10655881b171504d606b186c4720440f72d54060483713b10552614c33d1ee2df000cc68b10362e2a09ac09630d88a0c052d8af8a715bf2d570057faaf97f2801406370e0921c804203dc12eba0484a567805c3cd71319 0x74a4e2b2ea29d64f269a1695ec1ca8f611009d40008400184a39102c892fa1a157b8b3fa105d54ce0184c552e544ca3509402462a8ab8422f7ce4544b9538bfaa130a156694fe556d4e3445291ea0129167c014f08a8ab30e305506aaa6ae0e9417680adfbe03e94065749e0121295109e6b89ac6b3f8a4a316afb9d6a47aa32 0x9c8a742c598827c13c0720cc0b82107020c57bd04406d1aaeea0613354c1531544d445088a6720bb5239547568d1c563959328ec281009ce817587a399000315460212b6938d5bb517062a8c0c3961a9755c311d2e6e287fb3c9c42160a762b464630b4632828c290cbe7aa8d4500fa0c057c85daacfeaf7804b7506b50d4e41 0x2e80a00cb2425348cf61b0c4d0a03a9008a5d29d2ab83303691e8f81e24a7e190a3010c5c09cca316aa79183792f02e2d58840506fa86c6895a45c453306f945c190a3010c534810fabde090893eacd29c814ca33c986a283dc46872f9522d1a92a77a8846e5f0bd86598f0a2dda4dc3d86c1883cc1780502651c814a9e8e30a 0x452b9903164240fa1040492c05e1e2aeac8e0e40b171541705303048a9e6caab4cabd283093654cd53550e551328ef2d1a94aa3a8a46300a046f51614f0477a3b963c18d402732d0070ce33b52a2aa929f2a0628faa43aacc3b1028a5827e4f8028000e652800e29d885c11857bc60070aadab4c40150155d159f53ad6289140 0x82a512b3ca29e4562011c54f542ea987770f44ab29f8b4000f5c89ae01a4090020fa8c0579682344b8ca06515c208090f34792379796171e81c2a0a0366309a456995a752595d8d70090174052c74bb8919ec668cc0cb518087a94672021f67545351956352a94507c48c6911b5468704958a113c94d251cb4660aaa56862e81) (l 0x5282e42a8388965200112e55f245fe52ab42a2992ea51986ac028a0ebd28e7a931559219c8163eb18002ae02e3c9044b006d2e2ab9285ea182e3a86605c44971c47bf982a51ab3ea0980d738dabc19206452f046a82280153e0e19ec8f621069141a05ca1d08c53d1c1a634946f420f700c4d2285ca1d0e60d459fca33094e41 0x4b632f40e2cb938ae0da0c95900cc0b88a2acfe0967ca5bd6dac96510369cfe5a8f844032c58a12c6568f7f0010028f75130105071514048a302810a9c0e348cd820801995261fc1e418a8744554f4704944a4d78bcb94a121942c9d64c898fc9526fe02a83a8f84f42f0e1e488df7c8d1b8f912843ea8064a0da1a8a0167fc8 0xc02146055987182a84255c148850792b5f9aa4194061f2a783205bd5028a2e2692aaceab92ac6b3f8bca11a94019d4425389540855280212e68b3340d0e340ef8d42e550b541d5638bfd72c475121508569940147ba0716a622818140850414e348cd8182a01019542e4062a192a2aa7a3b34ab633240e200982a03331428330 0xa3516332144e70004404c507d214ad4aa1aa01e0b846248a9f4e099ca4c8bda825e34a9789e8492e70941704500ca7c1c33d91ec5909917850686e033524551353d1cd0264049034cdd28deb201059b25e147211039819a8d4267d40138ab4aae8af9167f29d5a3539029932a51ee4c753195b2292415324a029957056407180 0x6c09b5009003700a0365cf106ea8b2956a7a3fb838d57a083b31bc024da9000ad43650dd41401a82e208b89990ab3f8c6a552b4ca29938a51f44ca578904935048840654c5898d1322f6ae92a54732826204ca12a94069d443569173b46e33a47b788aa5c2940a08132986a0d326114a09388612b89e53a950a4eaad4abaaa1c 0x24be43314fd5d010cbe562b50a29f86025100acc0814465cfd156a050f359413102950a14a0354a232b4ea242e7c8a0052a86280cc991c042a9b954a55aac72600c340a70aa52ad4124793b4c28156d55e156332d44e757bc8809ea0fa4395ac544140211251453d97c9249b52019ea0510285f94880641550a540d54e071a46 0x68aa561403e905aa4605c25800b3f10a4ad31b054b02e01a5d11039fa1a6d7c421003694b37d630b804b250adf58c2e411707da47955370484082e212a690cd52c5085b4e3d79559fc30503568482257ab56a299c0a2839fea802867f267ac64d38b00c246a2e31a0284c8bfab04b092b54b3a0a688500c652007d21706ba918 0x41b50290168205a826888129fe8fe5890fd5a7a5a7c31510f6b40ff47f23f509054f4e486f836a66ae9a80f5025605b98c49a62d2d062a9b3e9483e54a8dc3e929b7f2f55bd7d211f08733394a2533dc9a537140b40dae8e8985753dc146a75aa6436146413f200010f542e196a61ae6392962ad6a8a651802a68aca4f209d19) (l 0x69aacfe642b76a39825005aaa068b71080744b8670a5503093aad0d5104ca5732025800b3f1204a81acc40956aa04ca091686a6b524913860a4409b530d7e51cd5901a4a343b62a26ab5cab435141329f4aa9930b1529d49b53ed3205f94c31cd4b2534957455fd44e707d22ea2b299ef410cd518c5554595b35008450331009 0xbc91aca7b855a2a940c258a8131304fcbc562b398350d856fd567f1e943200fc5fe6b2b8ca398a4306b099b5109d05b9aba0680ba866f00184b143035065d41a150ab02905438abab22f056aa0485437ab11169508216a5328184a14e41a6a09fe5040503408d3502a01d0224180214291c5500b159cc1a8fa1c253514d25390 0x5af2883f5d58a1c3ca88224090a8b90e4a889b0184703a6b88f472c55bf536150f5705401f179504154a0612f54b5413f1c556770950488e63e8088f4a740bc04cb5b412a10adc0911cc1a8fa167f08b1b0e27a068122f2a107b85528184bd52c564bf41560be0a872542394101411a64b0e9ad20890600850a47254dd406264 0x4bb0a2ad760413217d462706964e1a0a901ca5d7d156b9832e0bea313bf7e5a0cb51d8e3a8e6313082f2a0c8aa57254a8025860415334b13006004a817c72540627c5b9961c950a508db17950407424954a0612d504fc455117663fb89e142c4c0603c8a80052852f82a1c953018a12309d4ec300b73b200c0755c5f748ac08b 0x2847295cd534a1094e354a10a1a984c420eb0803808172e3f05a86b2846a01cd0b901c6cc96a046ab90c2f6544802c48128cbef2ab8ae83a3105d06813c443c125b2b8ea597e0116422a000b1202a514184807950ad1885c85d02a5b221e15f820c21176347f3ec49407209081a19912003cb291f617c5c0e5ab90a398e6ac39 0x80a10241ece4820bd16ea73a900aa10e821150ebaa646e63469d5d0548826b6d58c0215db10a5ed690b4852da9195ed29fc0eea9f30adc06d09aa0e43c86032b0b921291ad886ce84b502884a86032ba1816a46b340bd03020aa86470a880ce10471fa0c3e6faabde2f0fa51c82629245217c74d4b353854e237164346a0d024 0xa5d3383850e4f408b5070a2aa1e8c2567811080d611f5dc93582e8620885dc521cb1c3d00c9292b9c10f5608628bf5375420358471476146a47a974aa206c5100ed48f51d8011514520a85c079bb6ab100fcdb52ed4b25528502ee0b36638209430471978bb7acd91c08250c950d423ecfd7265c6555ed50c4a12edc8bc514b6 0x2a093b547c76554866910d546c14e974224cf4fc3754ba143ba2cd189669644a93c70dcc85ca8a90a53b2a3b2acfe6128185195445515430362a1a207090068038a281a2445060210db291aea604c59484203343411049003550d15a17f40fb05217c5c0f0a826eb112367afee690df259572ef28e6ad60478d0e9baba4c429a) (l 0x82a1e2500fce4530955ef6a018052182a0005e29c6a80d1646fc8105bea1b8ed2819e12122530541a06a88e1a0179be208d3501c81120c010a148f12807e722984af906a18abbda13fd5ef4450f0a0a01647312a57d0b3fc5fe782a23e602972bbd2de56f08345cc1bba12f7bb25d0a1c4b4491a5a24895129c4ade159847657 0x10aa2a44a096307ec75d024182a71050a1285092a5c4cc253b9567f0c0d41b350002ea8a415060a9c491347d09257f1c229e85e06e5e0d1c2ec1a9b828d7824a0ba94a62a834090d0161570c2f5e051c29135c02dfd124a1829f07f13d0bc387790dc71b9583550852a94cae1b99ce79d8d9ad2253054303506cd7e26e13c514 0x3d085514c254896e2cf15183d9acc15249a04352d86e543650f006066bc4a4552288c43805b06814951792810a534af4567c6e2c46d140627c28e580a53b6acb2819eb61b9540fe82cb803154364a5a9d8a030c42d8e2120787415664a98aa3314954f9102984bc54552288c43805b1c3252550b5c2a70dc5e1a42f4266dc57a 0xb15bf18c9657cb61bd5ef45d09bb42545b51485f0541e6f12984a01f8c596537060162538c335051180775596520818f8e0304614f81238a45177548217a265c895715ebc22c9234f55620dc76d5b450186e0244ec4f14f4752d406048300b129c619a906bc22c9234f55025930062a86c94b53b14e301819a8489d89e29867a 0xd4a8510818e194c0276c31462a9c6a54a954a2114d085515225183d0a47719e228a6128c6acf928a44a92ca60ac2c1f14628606e8d45e31186a4211a54607c42c0b5188a65fa329440d824d6d012ee2d294ea542956a8c299881c6e6181b150d1459f10020358fd90f035530568a71683341a2a308847ec0dd0d008054a9e8af 0xc552f14a80bea0918cc31c8d91814f357e85f0520a1b3dfcea1e68628bcaf2a8a880860e51070b934f90c1c926d95e20e0c35b9f8c4752c02e1093914ed2bb6a012a14128da031d1c54d60e2fe362bc82e3d0dce3909fb08b58265d0f40e0a952a94020947171a91b411a10aa2984a9128c1e1aa8d04d85529b59c032117076 0x98aa5f298ebcd2e65678e61108288902cce8e06ca4baa42b7a07297210828947036511d45750cc53da982ed40d52884212059e28e06ca8fac90ee0cc504bd3e5265de351cd703bca343824605148fd0541e6f32bcea2188908e5d054b96449052db4fe4aac24121f40e16741b9caa0c08f2ce87d01200451d818eb70035e082f 0x43398f3c8902e47605100d50ce5201ba891a3806ba48d624380912183f9d46ca02506ab81620abfc3089aff3886e222ade29e8a980d05265ccc554d42418ea602adc3a83eabcaa0528e63439e2ab9992a94aa94a61930a642b3c18825e25e6d4b88ca308374510840728a251c197e45531962e7f80086ca90a5101006c0671ba) (l 0xf9844de4803be114ae61642997305e7a1022e43243fa342a6c0f74b84b299aa66200240ff0c2045a4ab4024889d5711e6c635e7c24b3911a6bd123a8f22922b9508157a540c2a2aa7a8e6343cc64fa9dc0c9864e2b3c3314cd514945425a0f4290a26c79143a4b90c27408fd74a0513f334b03d433e7d168a4da9a739309f980 0x60d181166a2bfc3082aed244f22e80097c9d52c14eb5d1093a56552646d6851363cabd52067f3e074802f40324ff0a2752ba84572966a93236b4289b1e5548918428869af4e8ad5cf801339ce2980d4579152d539949a53d5425f30b579d324e3f030ed74a9c4fc8b32d7be1202c9730a65e91660d0997100260049a8a892309 0x251ccc552cd46219cab81ec504fc62040a66298abdb24ad10abdaa289da253fc9e50f55895ecd09ca2f2822a19f649ca180bd8a3d7d703f4148f629e4ae3397c3355eb5445c543daa4a2b78a01a496aa762f609295a312a4482a50b4625492956167628406b04cbf5e824f5655e75eb975a9e8250bac4d609972596667569002 0xa92e3d6a67151574d8a5290ada845e983bc46168020ca5c9b04f2aa2a33a8afb6294a42b6a07b9205d0c17ddaee9772bb849c7a040ed688289f9d8674299eaf628b0328972954a25aaa0a19956a0115b64f3cc67714453194e603454908adfa8d0a66298abdba8c9b8a6ca8d2aec29068a25684052154840b0a341ca180afb0a 0xe0a1923a86a23410c421549157985da978a5b2e4649aa7e022194194611255a0002410a156b3cb2ded533806155554d51374d4653a89190aa34ae460155544c28ca07b9dc08bc1226aaa4a68a9d6a01bbdca2c2c3328199d4a56aa60a562846c2422f7e8c2204d00410a05049d2b59ef92144d8f3a93cac01920649e5cd181f7 0xe03416af2b9120709517f13d52157b15ed5648ba0b052bd487502b30082248dc0534d5ea0ec06bcf04228e1442854d157b54bc5df98604c1466c09ab92068552154b5148fd0543e0af8ab0016364934878493623a8d14152248792bd2ac00903245d047bf82938f82be38a9942af5aa58b022a7f118981395fe07480544930e0 0x18597eaaf06813c5abd061205d0360c67300310ba522548a544c2572fd4703d449d450545dc2b4b90274ba334188ce03409e112a4e280e870152a36ae20425461f1ad412117c54ce2aeaac2ba61178a2a2c17558f12994ea55a962a9a2960a310c9aaae1af868e654d8e428e0f794612654d9ef28c0f850d59f2a14dace026c2 0x161960012e5e42367c58004125628ec8bfd3752cd44cf2f572324d5334bf1d30fe79a9e8a113615c652d14927e28c68825a96b5a21ff05457bd5f25c8819e032b86cba8a4a59aa6aa3e3c64b9952ad4ae90ce036003e2a7b5432d92152ba4076035c5ff118981494745311e223490f89c0f5062152a13a0ad188271407438172) (l 0xaa1aafaa827fe5a2f82dedf651302aaaa6afca95ab4407645fe8fa1485aab71e3828b0150b81f85008e4b454e14a3a13a0f607750f10b5b1676562df85cc637b941b5419e529c85e17ace80eea0712e52a54ac57a84f0c25f255f81b00daab4ae9b89e462938afa2986a096191b9455515150c4bc2898161a42538f054aa5ca7 0xc207abd0437112e6aac8ab578b9bc8089a8283e9e7a41979c81944d292678a2383a2dd59047d94620da81857955c574cda572166e79a8f7f08bda20aca812ab6ab9ddc2a551954e54025a29e6a592b540e0c64211a54607c7989732b54702208da50cd1d6a421cd57d8343102a2a86aad5efb0840d0cc8863986a670d95c40a8 0xa5014135eff0505f591b68dc497a0f57aabd44370ea18ea8a2af8187d23743d342aaa0cae72acaaa82ad5f2c10840908e354059246750c657dd48f507140c2c0aaeaba6117b45e460136d5c952dd40372d54f452e153a53082763796370f259d0ae7a84084112857c95f45788753d25a30ae138be8a6f1d274ed289fe2928148 0xf371080137156154b00613b5348445ed8604796742b8091622eeddc3f0acc3d41bca4010244d46315d43a0e4ab91d955557c94523f415079bf4afda8dcf650708f35ec2d90b43be6afb2b3cb1d0575321468fbb01fad3098214963a0559d03a8361e2041e1f24c10f0beba13fc120b84514b953d514aa7a2a0061becacf2a88b 0x162ff4d146a065824420e008abde36092527972324d53008309084062cabf4a061635581561574cd552e94f22154d4de57317db4d53da474091579901791814008f0a499b87157d56257e55d33755cb580d040180cac0a48293aa751c027cc5881a0951cc9b0f722ff3a11a0178d532c04895155795f85729506407618e057d4 0x87f02b2e3c0ab3a01fa688fe05850ab300d678d80f93f823050a8f8a18a77d4bc54f944ff7883716ae864bc2306f02842112e57e15fa52f153e5033fdf4a42d0016d468f1708c2d003b53f4aa42e940506fab9aa4d79a440a16a1914804a2d314ed2487bc87b5eea183daa1e6eb51aafdc458a958a1e23953d83a04432c0007d 0x159202ea99ca3479d6be55a63360aeb2400a0559d0301f22788620555f8d1d28ea497a30085acdcae08daa28a716ba2e07f1243545287b8d82f551a508841e1f24c966cf85014f81360eb52b4589ff900028967f297ca39501522e7a824e152fd4a853c11de8ee471bf6ac02a92ba501417aa9faa2462702b9ca0900dd80fd69 0x92f88da8f4a6f03a404a4915001509543f11b8b01d159f80006e2c874d613f6ab7e94140bca5aae3c2c99eafeab02a7b7cfc000b42ad4b3f05853a0001e27ceb4c1cc8e755c10f71b08d2aeca12fb55e945d550c554cfd5083c0391a70a110c9c4ae82a64823702e4592028371623a6afd2b71e992d9060173f99525f957f158) (l 0x8aa54cd67cfb17d6906f37543b42c2b28a6f2b8ce6cafd4b4213aa5aa8b8a5cac00a482b2aacb2875bdaa9723e54b651cce052f542221fa57d0840326a19569422ad282460d804303507554001603994301eca84a0b9182a053a25f1b6f4e94026f03a0fea3d28a415101a824a2a1aaa7f26561802d54305fd918348602a1ea3 0x17d44d97e8907fd41f619550eb06fd3019aba20126fa9a8a6aa8b8ba180ffa919856695f153f948208fbb6a31719c527fafe69633f54325a0400e403f924dd0829365f8ad409aa06fdef54c07e2996a6ea9a4a69a99ca19e88a8b169722c62522e9cfc10808a6514d242917ef4552a6682c45f29b0a01fb926885b5d38522fda 0xf10d208ac102009a9025fd9019ed1ab8aa6c2c10ba903aca2610a3ddf5467c0262aa08a812d84675464557949261717ce856bd412612fea822093cc805388313b07328c641e5080a8888ff54d1a90831cd884014027f28fca213b08028869820848830806a2882a6069c29d5fc508952a05680a938a9ca4e169c10526e89c54e 0x9a8a6aa8c8bfe219574233cafb2a06aefa8c66d2823e27042bf2ff6bfa420202b4f527893b49d2fe56a04d5037e5f2becb65681a9c8a6caa48a29c6b20d4da54d10c8a27063a180fe32a8c9b3097f85fba4b5324da9f1a58863d944ef029849af4b160950f51eaa413114c6549d4b288bb59e1079a4a20918b625ba46a30ecf7 0x8a79b40ab22b72a013a55055e280913e481a92aa961a055914845249d8365432632a22e1967aa9d2aaaab62aa99c5d4686ae003abd5039a8faa22a4154e95255502540d4f36815b954156c233ca32aabea9229b2bffaa48dea958b00a8808ae502b4194a154e57fca9227693d450aa74bea278bfd4a4fea0fb0cd2875837e702 0xab0aa5a844f30eb13dcd28141d443482a88884244192aa232d50562a0eaab33321950552496922868ae55092829404cd60119b6004cdbf8cbb001e8b7c0059b9f67559f56815f853a54da53c851e6da89c4356c382d56af3195b353ad41269000e289400190b79809fa0394e239ae00048757c53540faa22a41546012aa81ab4 0x6541d752194a68aa22e343a055ef5554d25009e5123c2f98115210a0500020ca4c2a5868d565559945e40006a46af8d690854195a7567d66ac0e18ca2224d04192ca232d5056aa10aab33321d506524d5435490af55092829404096795f953a94db51381478a62ff4bd442005c872c18a88aad5ea9a20a01b0db4538a22e762 0x6a22a285da8044748f29d82d0b106547220000f9f6560d483886628d6afbabeaa5dac32a782804a455482ea1914529832d6001c42e96fa0673a0cd5059442a145d0cfb4c93ee0aa86519489051422b811209a824a3049402070424d02b48a006c143b45860842712b12b65021f4b94184b92a0ca83a9a47d55a455a15f251d15) (l 0x18a8608629281d400ad9401a0908e171b035025f5c14945255690126b17f804bf52f557155c95fc54b968a0d4aa42ccb6b8a3a271486521d47351a360b7b5c004e1fd41c0e0a008c5eabf07e956e54994735097d4453d147253cd5fa52fd61d501bc12270326a2b251172a141b5248e48628c8484672834a4168e501b5545595 0xc6992aeca612986b002be41f5e38010c00fc47aa18218e17883ca616b800ec40a8381c972e3f05c152851d553453a550754154e850754b2e987d4ef538d58c3f2a39a8e8a00dda16fda838a3968b856f58980300198484d82002ec1a7678a8e6a0aa2115b1731d4394a521b54d056cb23150c10c28d401786d52f0682b65e759 0xc80c442254090c4f9152a6b10b52b14226e0e7533bc94122a0121854a83a94941aa09903452d1b82b140285a89eebb2934a622c04b48099530b59e3501294a936a10a9e4d309cf0732a9487252f06aab65e75922a860864042053883484940935636000c002194023aaa1f45b8751095d5853a90c30d46469a9a5acfa0896a8 0xca7400c8831491fee77a84054ea353500572988d8500a654fca85009e80043110112a49a8a094e7265593569085a988ac1804b1b0b000e25f40ccef50806d2973e632a18b0fabb8b1329d6a711a41f4a77a9b0b0028eeb3a2035d0b805426f6b3c436e7d2a5467d12718bfcdc584a22e7fa8e63211a9d2a07a1e948b524d5761 0x8114c45531005f29aa002ac5d148955d54995690e9b26a542b48231582c93548d7610c3c9c3e7f2a24e3519deb990725521665b5c51d148a47291ea4a07b55d553a5449c51971498ea6328c4f053b94631381aa1dd5455956a22cc84a0c753194a223a2654ee54a14b41d8138a8253d005b124c38c10ad521863a98ca8827c29 0x5230d2cc53213fc84941e0a356c73f4d001bc070ac59c801ac019c5a35808e90c09497554c9e4e1f9c81e25eb5451d000c62a540e2881b09a0ef53c1620543d4c854489ee64a8041ad235405412818c84ab4406d4647c04b210cb38b69049a80486156aa5a0186814e092b560050d542d57956989b289ee6329c512d67824c75 0x9a4ce429536d403f9535ac10c1106c0001a8541144a4bc28857d532d609500cc428558d052279292854911eabb0c451192ac27953f46b0f256b825a00f6443e7015aa572b30b11ab5c00ee12d0f89c058aa881b09a1a61e2a7929eaa88a89ee652a64e1732d4026ea82562540d432919484eaa935878a980a3c00730d9e81284 0x2e54861a8a6929a6a19a9ca7400c84e1d2a782860af110dc41219188949d217a8d7b58ef2213edd167a40e10b940241d6412b82844ec5049d8a016213e131424a028024c361135d58d80b15f38ab2555008f340e022c021c020d4b0942a8891524950c2eca4050a9c2aa15c9c3e013354cc55fd60a54ed53c504a0aad4aac8a2)) (n (l 0x81f4a1d2d04e3c114865a6744f2115a3cb2014080598432dc28453550cae2a1908824039104c407a00aec3bd70301387c8c34c0480d2230222e4453d4a042626c05da804e25043c54ef5348c4abe70317f9aca6a2c26a09208e722290c94e65289522431395c4862af91caa094f4025d870926fc64ed42455b652f55c2097ed0 0x40538051804fa962a88a75430bb093e1f880422093ca84a27b2805ad70f96c2313c15574a9ad608612c3600006900f64921ead65020eb84442c92fa42309fc5fe0137543b58717b20109bdae009b09687c4e030d5761b8aa928f09a0f059c8aba01d46ddeb03f950c2a28c351b36070f054d06e2835aa4a23130f44d2118bff6 0x2c0090c80ab2a40232fa90f3e143f9028516557f2216e3db0084620157de2e76dbf2200452262108440225b9fdfe71564aaa3e1 0 0 0 0 0) z z z z z z z) z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 64 64 (BR.at allData 3 706) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 31 128 (BR.at allData 15 450) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 159 (BR.at allData 33 422) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 223 (BR.at allData 36 52) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 287 (BR.at allData 36 595) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 351 (BR.at allData 37 166) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 64 415 (BR.at allData 37 514) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 64 479 (BR.at allData 38 250) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 64 543 (BR.at allData 39 18) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 31 607 (BR.at allData 39 816) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 30 638 (BR.at allData 55 470) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 47 668 (BR.at allData 71 948) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 28 715 (BR.at allData 93 641) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 42 743 (BR.at allData 109 278) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 28 785 (BR.at allData 125 312) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 64 64 3 706 h c1_ok
  have h := step 31 128 15 450 h c2_ok
  have h := step 64 159 33 422 h c3_ok
  have h := step 64 223 36 52 h c4_ok
  have h := step 64 287 36 595 h c5_ok
  have h := step 64 351 37 166 h c6_ok
  have h := step 64 415 37 514 h c7_ok
  have h := step 64 479 38 250 h c8_ok
  have h := step 64 543 39 18 h c9_ok
  have h := step 31 607 39 816 h c10_ok
  have h := step 30 638 55 470 h c11_ok
  have h := step 47 668 71 948 h c12_ok
  have h := step 28 715 93 641 h c13_ok
  have h := step 42 743 109 278 h c14_ok
  have h := step 28 785 125 312 h c15_ok
  have hlast := h 812 (by omega)
  have hzero : multiLits.get 9 812 = 0 := by decide +kernel
  rw [hzero] at hlast
  exact not_holds_empty (val g) hlast

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

end OMA.E107S95H1

open OMA.E107S95H1 in
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H1]
  intro g hp hno5 _ hno6 hy0 hy1 hy2 hy3
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hanc : Anchors g := ⟨hy0.1, hy0.2, hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2, hy2.1, hy2.2, hy3.1, hy3.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc


end OMACombCase1


namespace OMACombCase2


/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.
The case split it closes is the reduction by skhakim.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S95H2

private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true ∧ g 4 7 10 = true ∧ g 4 9 11 = false

private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def maskL (a b : Nat) : Nat := ((1 <<< a) - 1) <<< (c3 b + c2 a)

private def maskRGo (b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc => maskRGo b c k (d + 1) (acc ||| pt (tri b c d))

private def maskR (b c : Nat) : Nat := maskRGo b c (15 - c) (c + 1) 0

private def maskL2Val : Nat → Nat
  | 2 => 0x1
  | 3 => 0xe
  | 4 => 0x3f0
  | 5 => 0xffc00
  | 6 => 0x7fff00000
  | 7 => 0xfffff800000000
  | 8 => 0xfffffff00000000000000
  | 9 => 0xfffffffff000000000000000000000
  | 10 => 0x1fffffffffff000000000000000000000000000000
  | 11 => 0xfffffffffffffe00000000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
  | 13 => 0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def maskR2Val : Nat → Nat
  | 0 => 0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
  | 1 => 0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
  | 2 => 0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
  | 3 => 0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
  | 4 => 0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
  | 5 => 0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
  | 6 => 0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
  | 7 => 0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
  | 8 => 0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
  | 9 => 0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
  | 10 => 0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem testBit_maskL_imp {a b j : Nat} (ha : a < b) (hb : b < 16)
    (hj : (maskL a b).testBit j = true) :
    ∃ x : P, x.val < a ∧ j = tri x.val a b := by
  unfold maskL at hj
  rw [Nat.testBit_shiftLeft] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hlt : j - (c3 b + c2 a) < a := by
    have h2 := hj.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact h2
  exact ⟨⟨j - (c3 b + c2 a), by omega⟩, hlt, by dsimp only; unfold tri; omega⟩

private theorem testBit_maskRGo_imp {b c j : Nat} :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) →
      (acc.testBit j = true → ∃ e : P, c < e.val ∧ j = tri b c e.val) →
      (maskRGo b c k d acc).testBit j = true →
      ∃ e : P, c < e.val ∧ j = tri b c e.val := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc hj; exact hacc hj
  | succ k ih =>
    intro d acc hd hle hacc hj
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega) _ hj
    intro h
    rw [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact hacc h
    · have := hle (by omega); exact ⟨⟨d, by omega⟩, hd, rfl⟩

private theorem testBit_maskR_imp {b c j : Nat} (hc : c < 16)
    (hj : (maskR b c).testBit j = true) :
    ∃ d : P, c < d.val ∧ j = tri b c d.val :=
  testBit_maskRGo_imp (15 - c) (c + 1) 0 (by omega) (by intro _; omega) (by simp) hj

private theorem mono5_forbid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h2 : val g (tri b c d) = true) :
    val g (tri c d e) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pb pc pd hbc hcd] at h2
  rw [val_tri g pc pd pe hcd hde]
  cases h3 : g pc pd pe; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_left {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h2 : val g (tri b c d) = true) (h3 : val g (tri c d e) = true) :
    val g (tri a b c) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pb pc pd hbc hcd] at h2; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pa pb pc hab hbc]
  cases h1 : g pa pb pc; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_mid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h3 : val g (tri c d e) = true) :
    val g (tri b c d) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pb pc pd hbc hcd]
  cases h2 : g pb pc pd; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private def m3Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos.testBit (tri b c d) then acc ||| maskR c d else acc
    m3Loop pos b c k (d + 1) acc'

private def m4Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos.testBit (tri x a b) then acc ||| maskL x a else acc
    m4Loop pos a b k (x + 1) acc'

private def m5Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos &&& maskR c d != 0 then acc ||| pt (tri b c d) else acc
    m5Loop pos b c k (d + 1) acc'

private def m6Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos &&& maskL x a != 0 then acc ||| pt (tri x a b) else acc
    m6Loop pos a b k (x + 1) acc'

private def mono5Mask (pos a b c : Nat) : Nat :=
  let mL := maskL a b
  let mR := maskR b c
  let lab := pos &&& mL
  let rbc := pos &&& mR
  let acc := if lab != 0 then mR else 0
  let acc := if rbc != 0 then acc ||| mL else acc
  let acc := if rbc != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc
  let acc := if lab != 0 then m4Loop pos a b a 0 acc else acc
  let acc := if pos &&& maskR2Val c != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc
  if pos &&& maskL2Val a != 0 then m6Loop pos a b (a - 1) 1 acc else acc

private theorem m3Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m3Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd16 : d < 16 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp hd16 hj
        exact mono5_forbid hm hab hbc hd hde e.isLt hv (hp _ hbit)
    · exact hacc j hj

private theorem m4Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m4Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hj
        exact mono5_forbid_left hm hyx hxa hab hbc hc (hp _ hbit) hv
    · exact hacc j hj

private theorem m5Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 15) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m5Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd15 : d < 15 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp (by omega) hmk
        exact mono5_forbid_mid hm hab hbc hd hde e.isLt hv (hp _ hpk)
    · exact hacc j hj

private theorem m6Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m6Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hmk
        exact mono5_forbid_mid hm hyx hxa hab hbc hc (hp _ hpk) hv
    · exact hacc j hj

private theorem mono5Mask_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ j, (mono5Mask pos a b c).testBit j = true → val g j = false := by
  unfold mono5Mask; dsimp only
  have h1 : ∀ j, (if (pos &&& maskL a b) != 0 then maskR b c else 0).testBit j = true → val g j = false := by
    intro j hj; split at hj
    · rename_i hne
      obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
      obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hmk
      obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hj
      exact mono5_forbid hm hxa hab hbc hcd d.isLt (hp _ hpk) hv
    · simp at hj
  have h2 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then acc ||| maskL a b else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hmk
        obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hj
        exact mono5_forbid_left hm hxa hab hbc hcd d.isLt hv (hp _ hpk)
    · exact hacc j hj
  have h3 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m3Loop_sound hm hp hab hbc hv (15 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h4 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL a b) != 0 then m4Loop pos a b a 0 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m4Loop_sound hm hp hab hbc hc hv a 0 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h5 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR2Val c) != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m5Loop_sound hm hp hab hbc hv (14 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h6 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL2Val a) != 0 then m6Loop pos a b (a - 1) 1 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m6Loop_sound hm hp hab hbc hc hv (a - 1) 1 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))

private def addLit (s : Clause) (v : Nat) (sign : Bool) : Option Clause :=
  if v < 560 then
    let b := pt v
    if sign then
      if s.2 &&& b != 0 then none
      else if s.1 &&& b != 0 then some s
      else
        let p' := s.1 ||| b
        let n' := s.2 ||| mono5Mask s.1 (triA v) (triB v) (triC v)
        if p' &&& n' != 0 then none else some (p', n')
    else
      if s.1 &&& b != 0 then none
      else some (s.1, s.2 ||| b)
  else some s

private theorem addLit_sound {g : Table} (hm : NoMono5 g) {s : Clause} {v : Nat} {sign : Bool}
    (hs : Extends (val g) s) (hv : val g v = sign) : OptOk (val g) (addLit s v sign) := by
  unfold addLit; dsimp only
  split
  · rename_i hlt
    cases sign
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.1 v h1; rw [hv] at this; exact Bool.noConfusion this
      · exact extends_or_neg hs hv
    · simp only [ite_true]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.2 v h1; rw [hv] at this; exact Bool.noConfusion this
      · split
        · exact hs
        · have hc := triCoord_valid ⟨v, hlt⟩
          have hv' : val g (tri (triA v) (triB v) (triC v)) = true := by rw [hc.2.2.2]; exact hv
          have hs1 := extends_or_pos hs hv
          have hs2 := extends_or_neg_mask hs1 (mono5Mask_sound hm hs.1 hc.1 hc.2.1 hc.2.2.1 hv')
          split
          · rename_i hne; exact extends_disjoint hs2 (bne_zero_iff hne)
          · exact hs2
  · exact hs

open T8 in
private def pktTabPacked : T8 := (l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def pktTabGet (idx : Nat) : Nat := (pktTabPacked.get 0 (idx >>> 5) >>> ((idx &&& 31) * 8)) &&& 0xFF

private def pktMaskOf (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private theorem pktTab_valid :
    ∀ m : Fin 16,
      (m.val = 0 ∨ m.val = 1 ∨ m.val = 3 ∨ m.val = 7 ∨ m.val = 15 ∨ m.val = 14 ∨ m.val = 12 ∨ m.val = 8) →
      ∀ p4 n4 : Fin 16,
        (m.val &&& p4.val = p4.val) → (((15 ^^^ m.val) &&& n4.val) = n4.val) →
        let r := pktTabGet (p4.val * 16 + n4.val)
        r ≠ 255 ∧ (m.val &&& (r &&& 15) = (r &&& 15)) ∧ (((15 ^^^ m.val) &&& (r >>> 4)) = (r >>> 4)) := by
  decide +kernel

private theorem pktTab_monotone :
    ∀ p4 n4 : Fin 16,
      let r := pktTabGet (p4.val * 16 + n4.val)
      r ≠ 255 → ((r &&& 15) &&& p4.val = p4.val) ∧ ((r >>> 4) &&& n4.val = n4.val) ∧ r >>> 4 < 16 := by
  decide +kernel

private theorem packet_mask_allowed {g : Table} (hp : Packet g) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    let m := pktMaskOf (g a b c) (g a b d) (g a c d) (g b c d)
    m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 14 ∨ m = 12 ∨ m = 8 := by
  have h := hp a b c d ab bc cd
  cases e0 : g a b c <;> cases e1 : g a b d <;> cases e2 : g a c d <;> cases e3 : g b c d <;> simp_all [pktMaskOf]

private def addBitIf (s : Clause) (mask bit i : Nat) (sign : Bool) : Option Clause :=
  if mask &&& bit != 0 then addLit s i sign else some s

private theorem addBitIf_sound {g : Table} (hm : NoMono5 g) {s : Clause} {mask bit i : Nat} {sign : Bool}
    (hs : Extends (val g) s) (himp : mask &&& bit ≠ 0 → val g i = sign) :
    OptOk (val g) (addBitIf s mask bit i sign) := by
  unfold addBitIf; split
  · rename_i hne; exact addLit_sound hm hs (himp (bne_zero_iff hne))
  · exact hs

private def applyPktQuad (s : Clause) (w : Nat) : Option Clause :=
  let a := (w >>> 12) &&& 15; let b := (w >>> 8) &&& 15
  let c := (w >>> 4) &&& 15; let d := w &&& 15
  if a < b ∧ b < c ∧ c < d then
    let i0 := tri a b c; let i1 := tri a b d; let i2 := tri a c d; let i3 := tri b c d
    let p4 := pktMaskOf (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
    let n4 := pktMaskOf (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
    let r := pktTabGet (p4 * 16 + n4)
    if r == 255 then none
    else
      let np := (r &&& 15) ^^^ p4
      let nn := (r >>> 4) ^^^ n4
      bindOpt (addBitIf s np 1 i0 true) fun s =>
      bindOpt (addBitIf s np 2 i1 true) fun s =>
      bindOpt (addBitIf s np 4 i2 true) fun s =>
      bindOpt (addBitIf s np 8 i3 true) fun s =>
      bindOpt (addBitIf s nn 1 i0 false) fun s =>
      bindOpt (addBitIf s nn 2 i1 false) fun s =>
      bindOpt (addBitIf s nn 4 i2 false) fun s =>
      addBitIf s nn 8 i3 false
  else some s

private theorem pktMask_agree {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = true) (h1 : q1 = true → b1 = true)
    (h2 : q2 = true → b2 = true) (h3 : q3 = true → b3 = true) :
    (pktMaskOf b0 b1 b2 b3 &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_agree_neg {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = false) (h1 : q1 = true → b1 = false)
    (h2 : q2 = true → b2 = false) (h3 : q3 = true → b3 = false) :
    ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_lt16 (b0 b1 b2 b3 : Bool) : pktMaskOf b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem mask_bit_imp :
    ∀ m x : Fin 16, m.val &&& x.val = x.val →
      (x.val &&& 1 ≠ 0 → m.val &&& 1 ≠ 0) ∧ (x.val &&& 2 ≠ 0 → m.val &&& 2 ≠ 0) ∧
      (x.val &&& 4 ≠ 0 → m.val &&& 4 ≠ 0) ∧ (x.val &&& 8 ≠ 0 → m.val &&& 8 ≠ 0) := by
  decide +kernel

private theorem pktMask_bits (b0 b1 b2 b3 : Bool) :
    ((pktMaskOf b0 b1 b2 b3 &&& 1 ≠ 0 → b0 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 2 ≠ 0 → b1 = true) ∧
     (pktMaskOf b0 b1 b2 b3 &&& 4 ≠ 0 → b2 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 8 ≠ 0 → b3 = true)) ∧
    (((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 1 ≠ 0 → b0 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 2 ≠ 0 → b1 = false) ∧
     ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 4 ≠ 0 → b2 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 8 ≠ 0 → b3 = false)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem xor_bit_imp {a b bit : Nat} (hsub : a &&& b = b) (h : (a ^^^ b) &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  intro h0
  have hb : b &&& bit = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm b bit, ← Nat.and_assoc, h0, Nat.zero_and]
  rw [Nat.and_xor_distrib_right, h0, hb] at h; exact h rfl

private theorem applyPktQuad_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    {s : Clause} (hs : Extends (val g) s) (w : Nat) : OptOk (val g) (applyPktQuad s w) := by
  unfold applyPktQuad; dsimp only
  split
  · rename_i hord
    let pa : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
    let pb : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
    let pc : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
    let pd : P := ⟨w &&& 15, and_15_lt _⟩
    have ab : pa < pb := hord.1; have bc : pb < pc := hord.2.1; have cd : pc < pd := hord.2.2
    have e0 := val_tri g pa pb pc ab bc
    have e1 := val_tri g pa pb pd ab (bc.trans cd)
    have e2 := val_tri g pa pc pd (ab.trans bc) cd
    have e3 := val_tri g pb pc pd bc cd
    let p4 := pktMaskOf (s.1.testBit (tri pa.val pb.val pc.val)) (s.1.testBit (tri pa.val pb.val pd.val))
        (s.1.testBit (tri pa.val pc.val pd.val)) (s.1.testBit (tri pb.val pc.val pd.val))
    let n4 := pktMaskOf (s.2.testBit (tri pa.val pb.val pc.val)) (s.2.testBit (tri pa.val pb.val pd.val))
        (s.2.testBit (tri pa.val pc.val pd.val)) (s.2.testBit (tri pb.val pc.val pd.val))
    let m := pktMaskOf (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
    have hmAllow := packet_mask_allowed hp ab bc cd
    have hmp : (m &&& p4) = p4 := pktMask_agree (fun h => e0 ▸ hs.1 _ h) (fun h => e1 ▸ hs.1 _ h) (fun h => e2 ▸ hs.1 _ h) (fun h => e3 ▸ hs.1 _ h)
    have hmn : ((15 ^^^ m) &&& n4) = n4 := pktMask_agree_neg (fun h => e0 ▸ hs.2 _ h) (fun h => e1 ▸ hs.2 _ h) (fun h => e2 ▸ hs.2 _ h) (fun h => e3 ▸ hs.2 _ h)
    have htv := pktTab_valid ⟨m, pktMask_lt16 _ _ _ _⟩ hmAllow ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ hmp hmn
    have htm := pktTab_monotone ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ htv.1
    have hpb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
    have hnb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
    have hmp2 := mask_bit_imp ⟨m, pktMask_lt16 _ _ _ _⟩ ⟨pktTabGet (p4 * 16 + n4) &&& 15, and_15_lt _⟩ htv.2.1
    have hmn16 : 15 ^^^ m < 16 := Nat.xor_lt_two_pow (n := 4) (by decide) (pktMask_lt16 _ _ _ _)
    have hmn2 := mask_bit_imp ⟨15 ^^^ m, hmn16⟩ ⟨pktTabGet (p4 * 16 + n4) >>> 4, htm.2.2⟩ htv.2.2
    split
    · rename_i h255; exact htv.1 (beq_iff_eq.mp h255)
    · refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hpb.1 (hmp2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hpb.2.1 (hmp2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hpb.2.2.1 (hmp2.2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e3.trans (hpb.2.2.2 (hmp2.2.2.2 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hnb.1 (hmn2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hnb.2.1 (hmn2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hnb.2.2.1 (hmn2.2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      exact addBitIf_sound hm hs fun h => e3.trans (hnb.2.2.2 (hmn2.2.2.2 (xor_bit_imp htm.2.1 h)))
  · exact hs

private def applyClause (s c : Clause) : Option (Option Clause) :=
  let r := rem c s
  if r.1 == 0 && r.2 == 0 then some none
  else if r.2 == 0 then
    let i := bitIndex10 r.1
    if r.1 == pt i then some (addLit s i true) else none
  else if r.1 == 0 then
    let i := bitIndex10 r.2
    if r.2 == pt i then some (addLit s i false) else none
  else none

private theorem applyClause_sound {g : Table} (hm : NoMono5 g) {s c : Clause}
    (hs : Extends (val g) s) (hc : Holds (val g) c) : AppOk (val g) (applyClause s c) := by
  have hr := rem_sound hc hs
  unfold applyClause; dsimp only
  generalize hrem : rem c s = r at hr ⊢
  rcases r with ⟨p', n'⟩; dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, h0.2] at hr; exact not_holds_empty _ hr
  · split
    · rename_i hn0; have hn0' : n' = 0 := beq_iff_eq.mp hn0
      split
      · rename_i hp; have hp' : p' = pt (bitIndex10 p') := beq_iff_eq.mp hp
        rw [hp', hn0'] at hr
        have ha := addLit_sound hm hs (pos_unit hr)
        cases hadd : addLit s (bitIndex10 p') true <;> rw [hadd] at ha <;> exact ha
      · trivial
    · split
      · rename_i hp0; have hp0' : p' = 0 := beq_iff_eq.mp hp0
        split
        · rename_i hn; have hn' : n' = pt (bitIndex10 n') := beq_iff_eq.mp hn
          rw [hp0', hn'] at hr
          have ha := addLit_sound hm hs (neg_unit hr)
          cases hadd : addLit s (bitIndex10 n') false <;> rw [hadd] at ha <;> exact ha
        · trivial
      · trivial

open T8 in
private def origPacked : T8 := (n (n (l 0x56e29a55b7a69a3eb37a18724663ef3798facde63ebb35497856829c48c0137cd9fb2af401cdef6bf3af417acde5b22a6c01237c4ee29241237ac4ede924013cde861cd1a3a756863ab2f55d7c698e9d161afcdbe8e1d1583458ac531ea6eafcbde005f37a3a7468 0x48df3c013cef869c8d4017abc048df355dab69869c8da1872455b5f2ad4b7a5983048dd5d7c688f1d62d3b6a4905e2b361a7246004dfbd071345971da6e7fcade4e5e1154b8a69636b26c12378a0d1a2b25c768a8f1d26d8eac9d1eb37be3a7456971da2c134567 0x63f3af50713240048f3837adef0deaf791634259b9eaf63dc7ab9ff2f781237ce008f3797ecdab04d22b03568ac4ede1263c768b5ba2af4178ace8a8d1623ca49b0048eb001237f0048df807cdef01eb378017acd931da6d6e7abd048d59d4b8a59048eb361a7248 0x5bebb358fcdbe8a9d5a0137aef4f6ad26273456821c48e1c7248869c9140137cf004def26f7cde004deb21a7568048deb80378ac56de9a0178acf05eaf795dac694ed6925397846048e2b037acde048eaf00127ac0df37be5e7abd9ffab34017def005f3bc01acde 0x8a9cd623e78bd575eda66f7ace04d15f0017ace5b5f26e1c734a4184d161a7238048def00acdef576326c178def52de9a54c8a9b04de2f22a346805f37bd397856048f3bd5c8a6b829c4953d7c498f1d1a837acef005e2b21a73480d159f16d8c9b05e337a071235 0x55a2b02458ac05eb3be071456049e2b24a756841c8d1407abde4689d222c758b5bab2f54b586997df3793b7a469feb379051324005f37d6e7cad869cda15e8d9b81c49164c759b8728de0137acd931da6817abce06b37be1ca78b04922b22c378a0048f3c0123cd 0x4f37c023def8b0d628378cde869c9600137de0de37bd4b6a598f9eb363e7abd0de2f794d7b69861cd1478cdef005ebbc017acf04d19f23b7456869cd612b37465b9eb367ea8bd82848de3c768a05e337e0a13785ba2b360a1238571e9ad4d7a9b5beb3781378ac 0x831c4d437bdef829c4d54dab691eaf7be1a726841849156e8a9d9b9eb36187356575f22e1c738a1e2b3793d6b5900deaf16d7c8a008dfbd6e8d9b535e26e3e768c536ad641378ae4ace124137abc5362a6c12357c05e2f781238bc8f7126c01237d09eaf7a2a7368) (l 0x9bde2b26e78ac4184c913d7c595b9f66c0236bc04d62b15c8a9b04d1a300237cd008df3e0b12378f1d6293d8b495b9ea753d7c5852de9595c7a6883048e96e8cbd57a3276173245048eb392b3a488fdeb3807acef829c49802cdef004b3bc0127ce8f1d16a1c328a 0x8ee95a50723568b0da2a2c345808debbe0c71230048e2916234546894e00127bc0049f3c0136ac53a3274037def9ff2af42568ac9ff2afa5e769d004df392c485b049f3783568bc8a8d5a23ec7ad829c4e27feabd4ede9152a36488f71e2e5e78bd979eb366e78cd 0x4a8d5218facbd0d337be5f78de535f1a61c724a8a9d158378cef8fb1ef55d7cab579f66e5f7ace531e26c0378ae869cde13b58495b9f2f40238ac8edd5a21ca3564ede9654dac9b4ace9263c748a4f5f1a01378af04deb3a4d769a5b6b26e3c756a4f62d64123acf 0x63b366d8ebc9d4eda124127abc05eaf3d4b7a5863ab66d6e8c9d535f26d07135605e33be5d769b8edd1620c137a048f37801237a8b0d62c037ace4ace9a027cdef004b37e5e768b004962a2c736a004df7e3ed7ac931da2a3d746a9371a6e7fc8de0d162f14b5a69 0x8d5f20ca3789ffa3340378af04e2b3a1c75ab871ce2e187235005e2f13d6b4987288dc1237af08deaf01237ef571aa6d6e7c9d465e0d034567e871da296e7cab8728dec12acde87708dc1356ac8771eac1568bc971daac1237ad04d16364d75684ace95a071236 0x5ff3af51a354857ab5a62a7569a3eaf783468bc979da300135ac46ce09a3e768a536b1a52b485952da1652dab499b9e2f61c72365bdfb361a34588a8d1a4013acd8fb1e340348ac975e2b25e76bd829c5625e768a048d5fa6d78ac536326e6e7abc579f2755d7c9b 0x8fb526e2d349b04de6f23ecabd8ee91622c348a8b28de21c237a830c49c03cdef0048fbc0123bc8ff2f7a2c368b4b0e9ae3f7cde4ace918012cde0049f360a71284188d14378cdf5ff36f98facbe004f7be4c758a9bde33a1dc24804933796d8a9b861c95a1c728a 0x67ef3794ead9b1e2b7be1ba5678b28ded29385604d16301359bc8b0d1a24dc69a04da2b00237ce4e959264c756863eb6fa3c759b8f1d1620d12374f6ad594c689b4f1e95817acdf531626d4b7859531e9ac137acf4ace11817adef85cc9193d7c56871de293d6849) (l 0x87289e21ca27b8f29e2e1a3468004eb3a5f7acd465e0d65e78cd979e2b013457e04d19f61c734b871cd221c723a871cead3dac59049159c13457d871d62a3e756a8304de2afecde571ea2c0178ae8728dad6c7a8b8728e2d2b38458f9d6f53d7c8b5b5f26a8fc9de 0x4b5216e5f7bde4b569265e76ac871c8d64e76bd535ad654d6a5957a2af55e6abd4b529663ec4ad87709294ead694ad29623dc4ab8f9daf66f7bde869d1a12d6a499bde37a2874564b62d243acdef004deb80137af4f5ed623e746a8f9d1695faecd4b5ed263ea7bd 0x8b716ac25abde4b5ed613d7b498b9e2f40127ef01eafbe2c735809e2f7a2c7368095a2f17ecd8b0deb37c3456ac870c9612938468f5d1695d8a6b8f9d1b16fcebd8f1d1ad5eacbd875c9214d7c594f5711a5f76de97deb7a5f78ac4b6296d6f7cab458d4923c745b 0x8bb5e2c012def8b4d228037acd00de2f12c3a69832849c0127af00ab37a2ca36b00ab37d2d3c5608de2f0037acf0049eb823cdef08deb3e3ec7ab46ca1190523144b0e9623e76ad939eb352d3c688f9d2b23e75ac00df3792b3a585b5f22d1a23488f9dab12d7c58 0x5ef7bd4c7a6885cd1583469bc8f711a2071246870cdea3a746905e2b793b7a568f1d5a12978460496af12978568304dee3ba45742ce9a54c7a598fb2274123def048f37e2c349b4288d614c7a5b4288da1063412821c4922c35688ff1eb8078cdf01e37bc078cde 0x937159c134cde8771e295d8a9b63eb2781348bc04d26f23ba56804d1a341358ad008df7c0237de8305e2a3d74588f71e6d07124583448f00278ac8304eae3c769b8f5d6323c75ab56de1a41358ce04d62f16dac8b048da281236ac8add5a20c14578f1d2ad3d7b68 0x9fb22b61dc36a4f5e9653d7b5905a2b3a7ed8ac53ab26c12467d04919f0168acf4f5a9658eab9d871daac0236ac87295ae1c837b5b1e26e0c17ab83046ae1ca78a8f215ad3b785986e95a15c8a69008eb3c023abc008eb383457cd04d6af01347cd5fb366d6d8c9a 0x53ab2754d8c5904d19fc13467e53629661c72370d159fe1a6358008d9fe1a63685315a6e1b7568871caae1c856b4ee29663e74bd82845e13b7846471e15a0ca178005e2bc1568ae005e3393d7c695b9eaf27ea8cd5bdeaf14c7a5605ab3793b7a4804915f0023567) (l 0x4f5f11803abde0d15ab93d7c4583284dd2d6b494f1e9193c7a45870c9e8013aef87709e23dc568004eb3e1a35684b5e12403456700d22f10713144ed69193dac69979eaf14e8abd46d60d11c7a3453a2b3413457f0056af25f768a46d58d012357f539eaf64fabde 0x4ade9655d7b68869c8dd4d7c6897de2b93c5a4697ddab94e6abd4f1692d1b58245baf2763ca56b871ca2d3d5b68004d6f13d5c6897ddab24c756b8edd1a078bdef939da313c6a45004daba6f78ae4ad29664c768b0491af23ca68b004daf22a7469871c9aa1dc26a 0x576b26e7ec8bd5beb2f66f7ade937162e4d769b975da2d6fadbe8f5d62857cdef4f5b1156f7cde8f1d66a3e74ad4b5296e4c756a004d2b23dc46a869c9591a352804916f25dc69b005ef7a3ec5ad871c96a1dc25a091a6f19eacbd975da2a4dc68b1e737be183256 0x8b70d6a1c73584f5b1652d6c588b1d5a22c735a97deaf8027cde09eb7bd3d5a494f5a92427abef0962f791a23388bb1eac3459ac8fb5e303458cd0d162b55e7b698b4d5a14e7b698f71a2e3d74ac8fb5e2c0138ac57631ac37abef57a2a755d8a6957eb6fa3dc458 0x8b8d5a812cdef8b71e2e2ec78d4f5e1252d3b684689d603468af0eaf7be3fe7ac8fb1eb20c237a08deb78237ace4b4ed623c756b08eb37a3f78ae821c4992b3a698fddab93c7a68004d62a3f74ac418d4492d3c588fddab20c21374ace9653b7a684ace9163e758c 0x8708e28238acd8b1ce28238acf08e2b3a3d78ac8fde37a3f78cd4b4e26801238d8f9e2b12c384a8f9e3361d237c8ff5eb00123df0048f7807adef01eb37e3f7acd939e7352d7c56821c4962ca3798ba9ef51b2746004abbc012acd8b29e2d2c3a5600debbe0a3127 0x4a958e0178bce83049ec13cdef04df37812468a04e2f781348ad056b3bc12357d048d6b15c7a6904e26f21832464288d21072346095a6b10b586904eb37a1a3248049eb363ba4590d15a292c4a6b4ad295801248c8ff1eb63fc7ab8b0d5a98faebd08d62b22c338a 0x9729a6e1dc35804deb781378ad8770de13d7a568f5da281237de8770da14e8d698770d20134abc5362d660c149b8711e2a3ca78a8b0d1ae2c778a8345eb014cdef5ff7a281347de53e2a6c1368ce04da33413468a05e2bbc1356ae4f1e9663d758b81c4d58156abc) (l 0x8771a2a1dc34a04d1f3a6e79bc875cd28134acd05a2b341348cd9321a6a1d768a04daaf016acef05aaf3a0c118a8ee919e1c83ab008e3361ca7ab8328dec18cdef04e337a1ba2384306aad0c14ab8f7166c1457bc4f6ad18356def41c4d181358cd04d62f4135acd 0x562b34158acf0562b39061523465e15a5ecabd4ed69a415abce008d5fe1c748a04e2bbd3c78494f159250b164983045ee0c1379871d5a10a16378ae91621ba35600633781238ae0d159ed0d4b1c87291ae1ca5ab05b37be1ba3588728da21ca6ab8770e2c3467ce 0x830452919784586949225ea8bd0056bbd1c5a348694da11a563841c4c551b7a3453ab2f401567c579f2f61ba346055a2b4138acf869d159197846869d1a61c756b871cde21c737b005b37a0c636b83045a004567c0d26f3a1c838b006b3bc02367e008d9f21c6568 0x1e2b38078acd0115fbc0457cf0115f38036abc009eaf00279bc0091fbc02467e008de28014567004eaf001378a004d9f801357f004d5f801357c004d59c01348a004d1f00134570049e2801257f00495f801257c004959c0123670048d5c01467d00519f14c8a5b 0xd15fbc3457cf0d15f383457bc09eaf382457ef0915f382457bc09159fc24567e09159f02378af08de2b82378ac0515f34126abc04959f0124abc04926f01247ef0491f781247cf0491f381247cd0491ef012467f04919f812457f04915f812457d01eaf3c07abce 0x4ada9252b68494ad69252b58494acdd252b36494acd5252a37494a8d52529784546ca125197825465e09117235645c8d15072314226f7bc7abcef1e2b3bc78acdf115f37837abcf0deaf38378aef0de2b78378acf0de2b38378acd0d26f78348bde0d1f3783467ef 0x63f366d8fbe9d63ef6798fbc9d63eaf798eac9b636b2697fce9b5bdeb796c7aab576f1a55d7a6953a366d4e8c9b535e9654d6a9b5356a6d4c7a69531e66d4c6a9b5316a6d4b8a5652de9a14b78694f5ed213d6c484f571213b5a484ae29652b8a494ade9252b7849 0x8f1d22e2ca49b8b1d6ae2c73ab8b0deae1dc247870deae1c378a870caae1c3257870c91e1c24578708eae1a7278869c9261a327885cc95a172456830915e0a734881cc55a07314581cc49a07312581c915a07214681c851607213581c44d58fde9b63f3a758fcd9e) (l 0x51f351b6834829c5a003457e532295e8fa9dea3aa6f67feabc9ffa2b27fd8ac9ff22ba7fc8ad9fb26f67dc8ac9bdeaf25f7abc939e6f63f7abc8fdd22a3ed78a8fb1e2a3e7abc8f9d2363e748c8f9d22a3dc78a8f7126a3dc48a8f5d2323d748a8f1daae3c749a 0x828c5e21ca28b87289e53b7845579eaf55f7ade86e89267fabde86e89612d6b5987289ad3b68458ed91613d7c6b4f5f16e7fa8de9fea3394c7a67579eb360c117a049e2bc1278ae870de2c127aef055a2be1dc78b83044e81278bc00d15f003457d931d6680157cd 0x871c92d2d4b59536f1a52b486952da9623ca46b4f1aa2d1b38258f2916d3c8a4557a2b360871340d59fbd3d6b48468d96034abde0da2f394dac68830491e1c32378f7122e1c726b8f9daf13d6b58468d920126ace9b9e2f12634454f5b1621ca2460de2f38123aef 0x428d51a3d75ab0d1a3380246af0091f3c348cde9ffa6f40138ae9fb66f56f7eac979dab67edacd8b1d26c249cde8f5d15812adef4f1e92d2c7aab46de8911b7a264b1e9a54d7b680d5a2f52dab594b5e9263e758a53a32f53c5a488f9e2f02467ef579f2b64e769d 0x8b215aa7fe8ad04a337a4dc56a8fb123412567e8f716ae3dc58b8770a28128ace8fb162e3ec4570d163394d7b580d16af14d7c588f1dead5f7eac53169ad3c8a4686dc9193d5b48468d0a25e76cd869d160125cde8b1526d2d5b49871c96e1b746815aaf7a0c735b 0x8f7115e5e769b0091ab26e78ad004d9fc0246bc5bebaf63ec46a93b1a764ec68b00933bd3b6a459771a2a4dc59b579b6ae1dc256935d66812367e87709e91978238f151a93d5a46831cd693d7a464f5e9155d7c8a5bdf2295facde57e2b7812567f531a26a6e79ad 0x531a16e3ed48c63f3a6e7fdace8fb1e2d1a3748464e0961c3568535f228346aef4ade1654d7c568f711597fde9b8f711ac3469ad870c9a01249bd870d22a1c34579ff22b05abdef8f9d1715fcebd57eb2f65f78ce979e6f55faebd8fb116a3dc45b936162c1248de 0x515f3c3569bc5ba2a6d4ecd69049337e3d746c4b1196d1934255bf36f96facbe5bab66d6eac9b0091f341246ac004d19d2c4a5b875c92a7fd8ce04923366f78cd874ca292c8a5b0d1a3352c685b868c9a03468ad8694918015acd975dab16f7dac9bdeb354c6a5b) (l 0x8b9d6b62ec7ad004aaf0037cef4f5e9267feabe0049f7a2ec3ab874c9615e8a9b539f26d5eac9b57ab66e3d745c4b115ad5facbe57f36f91978260d16b365f78cd535626e3dc45a579f6b12c586b869c9a61a32584b121ad5f7dac464d0982468ac57b35a4245cdf 0x4f6b1252b5a4800496b12b3859829c51801457e00515f11a254808d6af024567d008e2f0349bef09ef7bc27abcf57aada66f7abe4b5f22d9fbede871cd692d588b4f571252d5c68831c4960c712646899222c76ab4ad68e12b5a4697ddaf22dc7ab8b70daa1c236a 0x829c8e027acde8fdda28078aef8f9d5b12c3a46829cd610623144b0e9224d759b531a1652c3a684b0e9668ea9cd4b0e96d3c7a5b575aa6d3d5c69829c4da0c71364ada9212d3c48831cd623f758a8b70d623f75ac536b1663e75bc468d518027cdf8f9d2761c745a 0x8b70de22c737a575e9a22c35ab575e1a52d7b6893715ed2d7c6882e8de00abdef8b0d2ae2e368c0159ef22dc36881cc5180278bc08df37e2c337a008deb20871458b1ce2d3d5b498b28d6e5ea68c8b9d6f62e735a8b9daf22e76bd8b1da2e2c736b8b9ce2a2e7acd 0x8baa3361a246808d5a28238bde8708e2c278bce82884de2ca38b82085195e7a9d8aa0de23ca468004da283568af0048ebe3facde832848e3fe78a5be2b343568ae8b0de2e2e38bd8b8de2a0a31284b229592c7a568ffab363ecacd00eb37a3ea8bd0048eba0c213a 0x8f71eb14c586b8f5dab12d3a698fdeb792938458f5da311a23694a8dd222e358c4b0ea6c35acde0048e6a0ca78b8ae8d612d7c6b46c99220ca1265b5ea2e0ca36b08da2bc0238af83288e22ca3680ab37be2ca3568288de11b2a4682884e21a237846ce11a2c856b 0x8b70e2a2dc457579f5a62dc58b8bb16b62ec45797b1a2c145cef08df3bd2c389a971da695d8c6953631a401238c4ee29593b6a484689cd82368ac4b4f1a51924468f9e2b4078ade8fde2b0078acf8fde3392c389b01e33bc023acd08deb362d358c8b4d1f22d368c 0x491f801247d00491f0012467004915d2d7c4a8b0da694e8a9b4b4e95a3fcade5be2b7a3fc78a8b4d1615e8c9b4ade9a52b7a56539ea763ec49d8f71164369def008f37d0723150d15a31172346008f3be3dc4698bb0de94d7a688b70de91c23374f5f228037cdf) (l 0x24d76ac0049eb64f79de935da2c01247b831cd2a4f768a00492340378ce8ee9158037ade00de2b63d749b414d0492b4a68829c4924e7abd004922a07112481cc49001247f 0 0 0 0 0 0 0)) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x89bc1257278a78cd127a456b13783569347c5abc569b137a017a8abc7cde1357bcde9bde24692459128a01ac59bd238a02342456237a013478bd68ab68ac469d2357012412373456acdecdef01277acf023737ab48ab7abd568a237c78bc17ac7abc69bd7ace459b8acd7acd78ac3789469b4569378a178a013737ac01239bcd 0x46bd569a58ac035701461368156801366acd168a013a014c7cef37ce023a89bd357c689b235a258a34591245256968bd015749bc0156158a2367abcd34ac134637cd3479178b358a05691247bdef235878ceabde17cd138a78cf468a234513565689346917bc037a348a357b46898bde0135459dabce6abc07ac47ab1abc017c 0x58ad68bc127813ac9abd8abd58ab457c3abc3468278923461234146801470347567c014549bd4acf69bc136a167c17ad13456bcd156c016a016c356babcf078c18ac178c017857ac018c012a015a57ab1acd078d3acd347d357d17ab1347157a23ac12491246358b137c23cd23591235348c9acd248a237d9bdf368a56cd8bcd 0x34513481358035645bd458b78af168c056a036a16ac167a57ce16bc68cd156a679c678c037c12380378045b9abc08ac05ac018a01bc0abc01ab049d7adf7ade37ad017d014d2379024747cd02350458069b05680689048938ac9ade2378027a3acf246a245a236a7bef238c7bde568c13cd123c2acd156968ad56bd56ad58bd 0x235c236c7bce27cd568b8ade237b23ab257c127c689a235678ad456abcef2489013cadef5acd59bc8cde67cd234c6abd48cd457d458a569c37bc68af27ad35685abd348b68ae1589378b01258abe89ac79bc78ab69ab67ac67ab5bcd567f567e567b457b367e367c357e357a348d347e347b347a2abc249a247c2349078a134a 0x467e457e35cd35ac12cd89be89cd39bc349a368c468b028a456838af37af37ae027c3ace258b268bacef367f59cd468d38ab368b36ac9bef 0 0) z z z z z z z)

private def origWord (i : Nat) : Nat := (origPacked.get 6 (i >>> 5) >>> ((i &&& 31) * 26)) &&& 0x3FFFFFF
private def pktWord (i : Nat) : Nat := (pktPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 16)) &&& 0xFFFF

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def decodeOrig (w : Nat) : Clause :=
  let tag := w >>> 24
  let a := (w >>> 20) &&& 15; let b := (w >>> 16) &&& 15; let c := (w >>> 12) &&& 15
  let d := (w >>> 8) &&& 15; let e := (w >>> 4) &&& 15; let f := w &&& 15
  if tag == 0 then
    if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      (pt (tri a b c) ||| pt (tri b c d) ||| pt (tri c d e) ||| pt (tri d e f), 0)
    else tautClause
  else if tag == 1 then
    if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then
      (pt (tri a e f) ||| pt (tri e f b), pt (tri a c d) ||| pt (tri c d b))
    else tautClause
  else if tag == 2 then
    if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then
      (pt (tri a d e) ||| pt (tri d e f) ||| pt (tri e f b), pt (tri a c b))
    else tautClause
  else tautClause

private theorem decodeOrig_sound {g : Table} (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (w : Nat) : Holds (val g) (decodeOrig w) := by
  unfold decodeOrig; dsimp only
  let pa : P := ⟨(w >>> 20) &&& 15, and_15_lt _⟩
  let pb : P := ⟨(w >>> 16) &&& 15, and_15_lt _⟩
  let pc : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
  let pd : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
  let pe : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
  let pf : P := ⟨w &&& 15, and_15_lt _⟩
  split
  · split
    · rename_i hord; by_contra h
      have f1 : val g (tri pa.val pb.val pc.val) = false := by
        cases hv : val g (tri pa.val pb.val pc.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pb, pc], hv⟩⟩).elim
      have f2 : val g (tri pb.val pc.val pd.val) = false := by
        cases hv : val g (tri pb.val pc.val pd.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pb, pc, pd], hv⟩⟩).elim
      have f3 : val g (tri pc.val pd.val pe.val) = false := by
        cases hv : val g (tri pc.val pd.val pe.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pc, pd, pe], hv⟩⟩).elim
      have f4 : val g (tri pd.val pe.val pf.val) = false := by
        cases hv : val g (tri pd.val pe.val pf.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
      rw [val_tri g pa pb pc hord.1 hord.2.1] at f1
      rw [val_tri g pb pc pd hord.2.1 hord.2.2.1] at f2
      rw [val_tri g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
      rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
      exact hm6 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1, f2, f3, f4⟩
    · exact holds_taut _
  · split
    · split
      · rename_i hord; by_contra h
        have f1 : val g (tri pa.val pe.val pf.val) = false := by
          cases hv : val g (tri pa.val pe.val pf.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pe, pf], hv⟩⟩).elim
        have f2 : val g (tri pe.val pf.val pb.val) = false := by
          cases hv : val g (tri pe.val pf.val pb.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
        have t1 : val g (tri pa.val pc.val pd.val) = true := by
          cases hv : val g (tri pa.val pc.val pd.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pa, pc, pd], hv⟩⟩).elim
          · rfl
        have t2 : val g (tri pc.val pd.val pb.val) = true := by
          cases hv : val g (tri pc.val pd.val pb.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pc, pd, pb], hv⟩⟩).elim
          · rfl
        rw [val_tri g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
        rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
        rw [val_tri g pa pc pd hord.1 hord.2.1] at t1
        rw [val_tri g pc pd pb hord.2.1 hord.2.2.1] at t2
        exact hj44 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, t2, f1, f2⟩
      · exact holds_taut _
    · split
      · split
        · rename_i hord; by_contra h
          have f1 : val g (tri pa.val pd.val pe.val) = false := by
            cases hv : val g (tri pa.val pd.val pe.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pd, pe], hv⟩⟩).elim
          have f2 : val g (tri pd.val pe.val pf.val) = false := by
            cases hv : val g (tri pd.val pe.val pf.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
          have f3 : val g (tri pe.val pf.val pb.val) = false := by
            cases hv : val g (tri pe.val pf.val pb.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
          have t1 : val g (tri pa.val pc.val pb.val) = true := by
            cases hv : val g (tri pa.val pc.val pb.val)
            · exact (h ⟨_, Or.inr ⟨by simp [pa, pc, pb], hv⟩⟩).elim
            · rfl
          rw [val_tri g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
          rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
          rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
          rw [val_tri g pa pc pb hord.1 hord.2.1] at t1
          exact hj53 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, f1, f2, f3⟩
        · exact holds_taut _
      · exact holds_taut _

private def unpackClauseGo : Nat → Nat → Clause → Clause
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code == 0 then acc
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let s := (c &&& 1) == 1
      let acc' := if s then (acc.1 ||| pt v, acc.2) else (acc.1, acc.2 ||| pt v)
      unpackClauseGo fuel (code >>> 11) acc'

private def unpackClause (code : Nat) : Clause := unpackClauseGo 32 code (0, 0)

private theorem unpackClauseGo_mono {v : Nat → Bool} :
    ∀ f cd a, Holds v a → Holds v (unpackClauseGo f cd a) := by
  intro f; induction f with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro cd a ha; unfold unpackClauseGo; dsimp only; split
    · exact ha
    · apply ih; split
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩
        · exact ⟨j, Or.inr ⟨hj, hvv⟩⟩
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩

private def assumeNegGo : Nat → Nat → Clause → Option Clause
  | 0, _, s => some s
  | fuel + 1, code, s =>
    if code == 0 then some s
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      bindOpt (addLit s v (!sgn)) fun s' => assumeNegGo fuel (code >>> 11) s'

private theorem assumeNegGo_sound {g : Table} (hm : NoMono5 g) :
    ∀ fuel code acc s,
      Extends (val g) s → ¬ Holds (val g) (unpackClauseGo fuel code acc) →
      OptOk (val g) (assumeNegGo fuel code s) := by
  intro fuel; induction fuel with
  | zero => intro _ _ s hs _; exact hs
  | succ n ih =>
    intro code acc s hs hnh
    unfold assumeNegGo; dsimp only
    unfold unpackClauseGo at hnh; dsimp only at hnh
    split
    · exact hs
    · rename_i hne
      rw [if_neg hne] at hnh
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      have hneg : val g v = !sgn := by
        cases hv : val g v <;> cases hsgn : sgn
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_neg (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
        · rfl
        · rfl
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_pos (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
      exact bindOpt_sound (addLit_sound hm hs hneg) fun s' hs' => ih (code >>> 11) _ s' hs' hnh

private def initPktList : List Nat := [0x3457, 0x457a, 0x467a, 0x478a, 0x578a, 0x6789, 0x789a, 0x89ab, 0x4789, 0x479b, 0x49ab, 0x5789]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
  bindOpt (addLit s (tri 2 3 4) true) fun s =>
  bindOpt (addLit s (tri 11 12 13) true) fun s =>
  bindOpt (addLit s (tri 4 5 7) false) fun s =>
  bindOpt (addLit s (tri 8 10 11) true) fun s =>
  bindOpt (addLit s (tri 4 7 10) true) fun s =>
  bindOpt (addLit s (tri 4 9 11) false) fun s =>
  buildInit s initPktList

private def initState : Clause := rawInit.getD (0, 0)

private theorem buildInit_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) :
    ∀ qs s, Extends (val g) s → OptOk (val g) (buildInit s qs) := by
  intro qs; induction qs with
  | nil => intro s hs; exact hs
  | cons q qs ih =>
    intro s hs; unfold buildInit
    exact bindOpt_sound (applyPktQuad_sound hp hm hs q) fun s' hs' => ih s' hs'

private theorem initState_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) (ha : Anchors g) :
    Extends (val g) initState := by
  have hraw : OptOk (val g) rawInit := by
    unfold rawInit
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 2 3 4 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 11 12 13 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 7 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 9 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0x14a 0x1a4 0x212 0x296 0x332 0x68 0x6a 0x6c) (l 0x6e 0x70 0xe1 0xef 0x1b9 0x23c 0x138 0x127) (l 0x129 0xa5 0xdd 0xa7 0x5a 0x54 0x56 0x58) (l 0xeb 0x5c 0x5e 0x60 0x62 0xed 0x84 0x1a2) (l 0x142 0x4806146890640fd 0x100624228c3f086 0x11f2ea4d111a24 0x24d6ac1340715b92be 0x427c030db10e34cba8fc 0x12b04d037285071474abe 0x122f5ae9a05ac7145dabf) (l 0x109f00c284518f8 0xdd02909e89047ad6 0x90906e80304f18c64c3e847 0x88f806140288f38d3 0x47c5e9e735826cf738f12c6d55e28f 0x100444a34c50050 0x27d12ac13407f148abe 0x413e6e803a251a410422846) (l 0x100444a348238a3 0x13eb58f38d23d84c9381a0 0x9f6e50a100ac13fc67949abe 0x811807850 0x200847d1204634028c7e38d 0x10dd00708c4d4da923 0x423e890691a0 0x82303b0a21ec91b440f8af51138d) (l 0x46e803a2408c0ecf70510f628c3e2be 0x8e48e22851688ae4ff38d 0x401005048448684238a3 0x8f8974487a95f22313431db723b 0x27c4b97c3d4268639ae36a64dc438d 0x811c91222 0x413e6e84ba2408e23c2797c3d4c2911abe 0x427c03225)) (n (l 0x80200a090018690a3 0x4848374019120d208213cc984d0fa118f3a23 0x23e2351201f11caf9b71a0 0x27c46a241a67a80f980446238d82be 0x46a241a6488f526e03e27cba980 0x1004014120791ba00e890690a3 0x104fa241a411491046 0x423e25d121a13d411d11a3b) (l 0x40108f9ba00e34d120a3 0x9f1a4b58e49e73d84c8099a0 0x4010050160903c8a61ba 0x213e79c030d3 0x482944814c47ad6 0x4010050160906ed0b806 0x1122be18e631b9460 0x48040906ec038d20a6488be224) (l 0x847cdd92244a11c47a3a 0x2402048376724038d214448912847 0x827c229226e48042319f132b048db8d 0x200708a14c912d633ed748db8e 0x104f9bb08a48a1404626c67dc7c61 0x6ed0b8a344814630b8f 0x24689028b8e 0x4014120dda171a40085187c) (l 0x489f37685c0388d1a614c9101f2ea67cc0224 0x24020d32464d4229a1 0x100423e6ed0aa1700e34c51a24 0x9008120dd8071a414c91224 0x12981 0x1004014058240f2 0x401005016090348dd806 0x10240a242c5f014847) (l 0x24020481e63dc69041376724038a2 0x3ccdd8a34481455ea17 0x80200a0903cc691bb3ea11451a24 0x900812069041428858d422433ee3c148a2 0x47c69a16 0x1004014120798d3 0x20080280b048 0x123a08f006) (l 0x485317a7c1ba45e 0x90081245111e2445f11211311a11dc7ad6 0x4144479120c7 0x111284711aaf86311a36adb154460 0x3a2511a114f80bd26e8856801f 0x1263484f22502667a30abe 0x48040a611dc7029 0x100409224c6905313c89423b8e) (l 0x10248931a46ec5109e244804be00744a02423b8f 0x100409224c691bb144278912012f801d12847 0x121242983d17a79dba36d 0x8020493762884f00744a09c680990f8e315eb8f 0x204944811c9111f 0x9008124690a21e644d12047 0x4944826c1e92271e47cf7223 0x4988adbe2d09f) (l 0x248411360f48f8133fd1155cb8d 0x4971f1850a09f 0x2008124690413b61ec799094481189138f 0x2484144826cd0b8e 0x8020491a4104ed8a21e642489a24 0x8144dd8a30a43cdfd3444486d01c847 0x204908226cff03d71eb5d5cb43244afa2291f 0x1004014058150d2)) (n (l 0x900812469a2403ee3c8f09e00e4244b8d0 0x240204944814cbab8e 0x1234c29923 0x10248d3448e3c9111f 0x812469a2318c489c791f 0x24020491a6895c7812 0x10698a271c47803812 0x2008058248d3) (l 0x200812469041448289c791f 0x242485371e0f45e9b33e0dd15c9e7 0x2008224248d20820ad120a271e3411b8bd 0x20491a41041583944828c2923a 0x20080280b224 0x812420a251a0489c791f 0x249a171e7c160a936e50a0cf1e7 0x401005016) (l 0x24b8f23eb5cff2be88aae55a89f 0x40100ba2471e2886911f 0x5109e89051a3b 0x903e8944f0bd1a44796809b 0x4933ee3cf72c16e46815b9e7 0x480402e8946338f 0x80200a 0x802016) (l 0x4002 0x2401821 0x2401835 0xc2181b 0xcf781b 0xd8781b 0xde281b 0xc5084d) (l 0x1414813 0x14f6813 0x1499813 0x142281f 0x14f781f 0x158781f 0x15e281f 0x1588833) (l 0x1451851 0x14d68fb 0x2c23825 0x2400b 0x4000a 0x24017 0x44016 0x4f048) (l 0x1251289f 0x124da91f 0x6806 0x8806 0x1c109ef 0x1c51853 0x1cd68fd 0x341db11) (l 0x362ab0d 0x4100c 0x12d128a1 0x12d1d8d9 0x12c909b5 0x2701d 0x4b030 0x45c189b3)) (n (l 0x5104e 0x13c51a25 0x13c51b45 0x13c51bfb 0x13c919b5 0x8db69ef 0x8e119ef 0x8e2ab0f) (l 0x47022 0x8e09d 0x8944ead7 0x8944eb73 0x6d48eb75 0x6d48ec2b 0x980e 0x14008) (l 0x1e008 0x5e008 0x2422821 0x24d68fd 0x3c23827 0x3c139ef 0x3c13a73 0x3c13b0f) (l 0x3c13bc5 0x3cf883b 0x3c1da75 0x3c1db11 0x3c1dbc7 0x2600f 0x3d1b97f 0x3d689ed) (l 0x3db69ed 0x3e119ed 0x3dc2a71 0x3e2ab0d 0x4100e 0x3d1d8bb 0x3c819af 0x6c219f1) (l 0x2601b 0x4501a 0x6c859b1 0x4a02e 0xbcd9915 0x5004c 0x135128a1 0x2801f) (l 0x4601e 0x7c869b1 0x4b032 0x51050 0x95689ef 0x47024 0x4c038 0x4d040) (l 0x8f09f 0x10b1a9 0x13021 0x14027 0x23028 0x63028 0x1e03b 0x4c03c)) (n (l 0x6803c 0xb903c 0x5e0bb 0x1470bc 0xd7104 0x15a15e 0x29021 0x46020) (l 0x4b034 0x51052 0x89451853 0x28da2853 0xfec51853 0x14cda923 0x9807c 0x11c139f1) (l 0x11c13b11 0x11c13bc7 0x8dc13981 0x9db69ef 0x9e2ab0f 0x47026 0x4c03a 0xf69ca) (l 0x99082 0x9f103 0x11815c 0x4d042 0x9a08a 0xa20c2 0x9b094 0x11a16e) (l 0x738a0 0x738d8 0x900a1 0x6d490b75 0x16012e 0x10c1ab 0xa4239f1 0xa423b11) (l 0xa423bc7 0x8dc14981 0xa5689ef 0xa5b69ef 0xa6119ef 0xa62ab0f 0xf62ab11 0x4c896) (l 0x91904 0xbf97c 0xf69ea 0xe3d689ed 0x138a6e 0x186b0a 0x98904 0x99904) (l 0x99930 0xe355e98d 0x13fa7c 0x2f55fb8d 0x4d044 0x9190c 0xf79ea 0x187b0a)) (n (l 0xf89ea 0x188b0a 0x748a2 0x748da 0x910a3 0x98123 0x89451ad7 0x89451b73) (l 0x89451c29 0x28dc5aa9 0x28e2db45 0x48dba9b5 0x48e159b5 0x10d1ad 0x11721b 0x4d046) (l 0xc097e 0xf79d6 0xe3d689ef 0x9a08e 0xa20c6 0xcf0c6 0x119168 0x68898) (l 0x9b098 0xa30d0 0xb90d1 0xd00d0 0xd0172 0x11a172 0x15e192 0x1ac192) (l 0x169200 0xda17f 0xda1af 0x1601b4 0x16b222 0x11b17e 0xd7932 0x160132) (l 0x1ae132 0x11c18c 0x11da0a 0xc1980 0xf89ee 0x188b0e 0x1e3bc4 0x6989a) (l 0x9b09a 0xa30d2 0x11a174 0xda1b1 0x11b180 0xd8934 0xd898e 0x160134) (l 0x1ae134 0x11c18e 0x11d19e 0x11921f 0x15ba32 0x1c7232 0x222232 0x15e192)) (n (l 0x169200 0x1c3284 0x16a210 0xda1b3 0x111221 0xd0191 0xc8936 0xd9936) (l 0xd9990 0x160136 0x1ae136 0x11c190 0xd0946 0x11d1a0 0x1c7234 0xda992) (l 0x112a00 0x112a22 0xe3d12ad7 0x89622ad7 0x8962fb73 0x1185c5aa9 0x11da36 0x1111b5) (l 0x11b1b5 0x11b223 0x6d62fb75 0x1c7236 0x113a24 0x11da38 0x15fabc 0x11855fb8d) (l 0x11c225 0x1602bd 0x1c62c0 0x2212c0 0x1ae359 0x22e35c 0x169abc 0x1c7238) (l 0x15f2ab 0x15fa3a 0x16aa3a 0x16aabe 0x1c723a 0x22223a 0x16bac0 0x1bab72) (l 0x1c738d 0x23038e 0x81184c 0x1011850 0x2c03052 0x2012852 0x2029041 0x3c4f0bb) (l 0x6c4f0c3 0x6205c876 0x280138c7 0x28069843 0x805d90c 0x488290bb 0x805d966 0xd05d970)) (n (l 0x148be0bb 0x1f0c50bb 0x6b05d8fc 0x638450bb 0x6c05d90a 0x6405d894 0x6c88a0bb 0x280c90bb) (l 0x6d0900bb 0x970bb 0x67c970c3 0x288148c7 0x2881e8d1 0x28869845 0x1105e91a 0x2f44618e) (l 0x6c08618d 0x2f4d810c 0x2f4c8096 0x2f4d9116 0x288c90bd 0x488da18d 0x6d0910bd 0x980bd) (l 0xb313f9d4 0xb38ef27f 0x5f15d27f 0x69847 0x31cc919f 0x344d0992 0x6d023975 0x6d04798f) (l 0x6d06399f 0x6d04c991 0x684da0d1 0x4c823975 0x31c9919f 0x4c8689a1 0x8ec471fc 0x8ec8721e) (l 0x8ec4c1fe 0x8ec8c220 0x11da00 0x11da10 0x11d111e3 0x265111ff 0x3451120f 0x8d511173) (l 0x11da22 0x8ed12132 0x4395faa2 0xafc8c2a4 0x15fa84 0x31d53291 0x15faa6 0xafcf62d0) (l 0x4c9542bf 0xafd691fa 0xb595fa1c 0x7e9adb6e 0x9f9c335b 0xe29adaa0 0x68469992 0x6d04d991)))
open T8 in private def ml1 : T8 := (n (n (l 0x684da0d3 0x68469934 0x26d111ff 0x8d4baa22 0x8e51118f 0xa4c69aa6 0x34d19293 0x8e511191) (l 0x1111b3 0xa4da1389 0x8d5a1375 0xd095cb8d 0x8d5fc42b 0x1185fc383 0xe39adad0 0x1045b645e) (l 0x8916b2ab 0x8916b2bf 0x1ae389 0x891b935b 0x891b9389 0xaa1c535b 0xdd11c389 0xe396935b) (l 0x118609387 0x89214459 0x10a91c43f 0xaf221459 0xd622e43f 0x111208ad2 0x111169459 0xdba2f43f) (l 0x118208b86 0x140f848 0x140f84a 0x2c1284a 0x2c1c84a 0x12823823 0xc0d84e 0xc1784e) (l 0x2c1284e 0x5c2084e 0x449991c 0x8cde1ef 0x942384c 0x9c2800f 0x1400783b 0x1402181b) (l 0x9423850 0x134508fa 0x3c8f0bb 0x1345091e 0x3ecd69be 0x94f79be 0x3cf69c2 0x6cf79c2) (l 0x3dcd59c2 0x8944f9c2 0x47cda9c2 0x3dcf31ab 0x3d62271 0x14823827 0x8ec5d9c4 0x894509c4)) (n (l 0x484da9c4 0x7a0d68fd 0x7a0859b1 0x8ed0c0bb 0x894f5133 0x8e4f518d 0x2f4f5227 0x8ec5e9ea) (l 0x414f51af 0x7a8869b1 0x45cf51b3 0x8ec5ea1a 0x4cd372a9 0x9b9699fb 0x4cd642a9 0x2f5642ab) (l 0x2f55fac8 0x28d54ac8 0x4cda2b0a 0xc28fdb6f 0xe1d8527f 0xc29ba9ad 0x28da2b64 0x3a5c4b64) (l 0x28da2b7c 0x4cdfdbc0 0xf02159ad 0x11c9b89b 0xafd8638d 0x7b88d9b3 0xc39ba9b1 0xf12159b1) (l 0xc40d9b75 0xf18d9c2b 0x8956bad0 0xdb1c5aa9 0xdb15fb8d 0x895b9b84 0x108954c41 0x108a2db45) (l 0x89614c3a 0x89614c54 0x6d62a42b 0xd115fb8d 0x1185fd389 0x118612389 0x26125c7224 0x1004) (l 0x1120a309a2ed5f3725048e5b2460 0x15c7a240903484d84d1765f55f2d6 0x271e890240d0 0x8281231a234c129a1 0x1d1221b71aa49608fd 0x9120501a20950d93528ee35492c1 0x4e3d12048 0x4e3d1211f07a0a511922) (l 0x10c626e14029047 0x271e890692be23e3181ea23 0x38f092b5cf000f1367f9e2461 0x88a0f49109b3fcc3a2d137 0x138f4483491d11f 0x4e3c2485132277d1cad1 0x271e14c5d9f023423560c6154e0bd40ad0 0x138f448af88f22314411c0738c)) (n (l 0x891118bb3e0468dab8d05f181c5b6c 0x44888cbe08d71a23a30c22 0x138f44851d1d11e4462882380e 0x9c799f2444dc4d01210431d1c990 0x9c784933e4782880f719184410c74728d4c883b 0x271e124cf91e0a203d60c6126231d3f83b 0x138f4483491185301eb0630aa731e344459eb 0x271e8906923a44648823b8c) (l 0x71e12407ad61a27b081a93 0x94483491185301e4163038b1a230d601eb 0x8911197c71a20a30c22 0x2a3a24411c1338d614880879b4 0x4e3d120d247488c91047 0x12e3d120491a4479119221360f407bc43dc0bc8dc61 0x2a241a44789109b07a03d8710e2366c9c6ad6 0x9c7a241a48e911922) (l 0x2aaa24048c7b8bb8bee2160460 0x571eaf8919eb14603cc00991346d4c9b8c 0x2aaa2463dc63c5f186e2160460 0x271e8906923a 0x138f4483489100e 0x971e89024a230a6e304791f 0x1c7a3b01e4796b83b 0x21a48ec091221051815bad73d89b84c89a) (l 0x138f4483489138c 0x971e89024a23244e344791f 0x48906923b0a603dc6c60342e2c2183c 0x271e89069122 0x4e3d120d2 0x9c7a2401c4895f38c 0x4890698bb0a66d46801b71b181c59eb 0x144d98f71a260f5239) (l 0x29b50a23415f1ff12e8e160a92 0x9c7a2401c4895f2d6 0x271e89007122 0xd3246af96438c 0x71e0091200e 0x89024a2371aa496091f 0x9c7a24 0x944a2785e91e5a03489b89b) (l 0x5d8291a06d46981b31eb021108d21b181c5b64 0x6006836c6dc34e21c5e 0x4e3c9100e 0xf174afd68027 0x488da2bf02406d68043 0x1c789e01e8ed69827 0x1c7a2513c06d69843 0x8945100f57eb415403d) (l 0xa8945100f1a51815fab72cab41652a8 0xae3d128a201e348d946057eadcb2ad0 0x9c79221a4e30da460 0x151285113c03cd846105206d2d043 0x11289e01eb41c5027 0x48949100f1a46c0d946107a0a40dad0 0x2a255ac278079b28c20f4f71ea3c8479c5827 0x9c79223606ca30829036798f5047) (l 0x138f244349c61b4 0x4b8f44a27807a3b3d403569918 0x16b0a257e7a88c83d 0x138f244349c6460 0x5119f714b2023936 0x138f244349c62d0 0x271e4886938c 0x44a4884f00f71a0f5b6027)) (n (l 0x2a2513c03dc683d3d46c0d9027 0x244e34f502621e6d1b9029 0x71a7a8d902621edc88b029 0x24078d28c00f2111c57166d56010501a64461c5f 0x138f24434a302d0 0x1512ad614403dc6c603d49b9609fa07a6c8b902651e11c87abe 0x544a27807b8d3d4b041e827 0x1512ad614403dc6c603d49b9609fa07a11c87abe) (l 0x4e3c910d2 0x271e489c603d 0x271e489c6460 0x4e3c9138c 0x22501e26c14ac0 0x9c7922 0x12e3c5dabf 0x4e3c0738c) (l 0x9c780e 0x271eafc9b0d0 0x38f01eafc689a1 0x4e3dc6460 0x15c780f5a011c14a67 0x9c7b8c 0x2a01146dca300d257c4d94999e 0x138f) (l 0x434807224 0x86900e 0x11da243d84884799f 0x10d244814cfd9a0 0x869224 0x71c03c249ff78cb4441c45 0x869122 0x10d2) (l 0x8071a1 0x100e 0x11a1 0x912137 0x1224 0x1137 0x8912d6 0x891027) (l 0x1122 0x1445 0x2 0xdab8d6ba7c08d36c 0x912d626e0185e82911c0956846071ad74e2847 0x11193717ab423009b5260d4f481b 0x9b8bd36a2607dc6071ad744d843 0x489119370102f4060981f67fd6846071ad7469046) (l 0x9a8bd0fa3404c2d08b826c6981b 0x326e34f4abd 0x1122d617a0a4da9931023404c0fd04e095684606ba26c699e9 0x4464dc040bd5a1181499e9136110210d2 0x890912d60082f4050291a026168460 0x244b5a2280417a0a4128235a118560847 0x1c7aa836a26011ad08c2b044d921 0x137010b41c609b088480c78d2) (l 0x44888c474612f4e3445c22 0x36a2601dad08c26444d81b 0x38f244b58030bd0522387e9ff5a3181c6847 0x3e9b571a06cc5ac1 0x38f26a2f43e9b51303f568c6071a26e2e01b 0xe3c998bd36a2047dad18c0b011c1e9 0x1c793517a1f4da8981fab463038d1371758701b 0x922471e4896b004)) (n (l 0x8c02f43e8fd6e8b00c5807 0x1120535ad1805ead01a07fc22009 0x4dc029b51361100d0d2 0xe448684912d600b1805ead0 0x20d12053266e34f508e23488445809 0x8916b0091a4f01b7292 0x391238f3424896b460 0x1121225ad185e010d71034d410d0) (l 0x8915f0c7134261b9190 0x22471e4896b0058c2020139eb 0x722471e684912d6 0x1ce3cd09225ae0263009a 0x40c600c11c1c834 0xe448e3cd0922 0x1230126d4c8b89 0xe44868491ad61f826dc69b4) (l 0x44886cab08e8c222dc6c1a 0x11238f246b580409a 0x91935010118139b5 0x71a484c9abd 0x448039c79a1 0x1011803052 0x391238f 0x448e38049224dcf00f61ee320481101a1) (l 0x46154e025e02a8710680668d2 0x1c89004922 0x89111809246d64cf249 0x3912009 0x7224 0x201012c28819fe5ac685c7abf 0x225012c29e02c147666621b6f 0x44a025e0429) (l 0x12c2954b8b 0x1c28823809 0xbd2347c0da8318c0e2dc6b6c 0x3891047 0x44a025372d7 0x8947413138ae3ce1ac9 0x8944d8291a10a230b8d 0x44a26c69137) (l 0x3d318553b8b 0x7122 0x1c0a4238a2 0x3804460 0x7008 0xe8c009c699b5 0x746004e34cba8bd 0x1cd0c9b1c5) (l 0x1d181539c5 0x3a30046 0x7460 0x38230d3 0x7046 0x71c5 0xe 0x8) (l 0x4c 0x27 0x3b 0x1ed 0x271 0x30d 0x3c3 0x4e)) (n (l 0x4 0x21 0x8e 0x98 0x230225 0x89091046 0x1180912c0 0x460) (l 0x225 0x29bc1 0x88c91ad7 0x16b136 0x88dc7ad7 0xf00802f 0x4d91d9a1 0x15fad6) (l 0x214387 0xe3d69bfa 0x91046 0x122 0x1b5 0xa2 0x3fb 0x1a1) z z z z z) z z)

open T8 in private def multiLits : T8 := n ml0 ml1 z z z z z z

private structure BR where
  wi : Nat
  cur : Nat
  rem : Nat

private def BR.at (t : T8) (wi bit : Nat) : BR := ⟨wi, t.get 9 wi >>> bit, 1024 - bit⟩

private def BR.read (t : T8) (br : BR) (w : Nat) : Nat × BR :=
  if w ≤ br.rem then
    (br.cur &&& ((1 <<< w) - 1), ⟨br.wi, br.cur >>> w, br.rem - w⟩)
  else
    let got := br.rem; let need := w - got; let wi' := br.wi + 1
    let nw := t.get 9 wi'
    (br.cur ||| ((nw &&& ((1 <<< need) - 1)) <<< got), ⟨wi', nw >>> need, 1024 - need⟩)

private def readOrigIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (512 + x, br)
    else let (x, br) := br.read t 13; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (d0, br) := br.read t 1
  if d0 == 0 then br.read t 6
  else
    let (d1, br) := br.read t 1
    if d1 == 0 then let (x, br) := br.read t 10; (64 + x, br)
    else let (x, br) := br.read t 12; (1088 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (p0, br) := br.read t 1
  if p0 == 0 then br.read t 6
  else
    let (p1, br) := br.read t 1
    if p1 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 10; (192 + x, br)

private def runProof (t : T8) (ci : Nat) : Nat → Clause → BR → Option BR
  | 0, _, _ => none
  | fuel + 1, s, br =>
    let (b0, br) := br.read t 1
    if b0 == 0 then
      let (r, br) := readOrigIdx t br
      match applyClause s (decodeOrig (origWord r)) with
      | none => none
      | some none => some br
      | some (some s') => runProof t ci fuel s' br
    else
      let (b1, br) := br.read t 1
      if b1 == 0 then
        let (delta, br) := readDelta t br
        if delta < ci then
          match applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => none
          | some none => some br
          | some (some s') => runProof t ci fuel s' br
        else none
      else
        let (b2, br) := br.read t 1
        if b2 == 0 then
          let (r, br) := readPktIdx t br
          match applyPktQuad s (pktWord r) with
          | none => some br
          | some s' => runProof t ci fuel s' br
        else
          let (code, br) := br.read t 11
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          let subRes := match addLit s v (!sgn) with
            | none => some br
            | some sSub => runProof t ci fuel sSub br
          match subRes with
          | none => none
          | some br' =>
            match addLit s v sgn with
            | none => some br'
            | some s' => runProof t ci fuel s' br'

private theorem runProof_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) :
    ∀ fuel s br br', Extends (val g) s → runProof t ci fuel s br = some br' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro s br br' hs hrun
    unfold runProof at hrun
    generalize hr0 : br.read t 1 = p0 at hrun; rcases p0 with ⟨b0, br0⟩; dsimp only at hrun
    split at hrun
    · generalize hri : readOrigIdx t br0 = pi at hrun; rcases pi with ⟨r, br1⟩; dsimp only at hrun
      have ha := applyClause_sound hm hs (decodeOrig_sound hm6 hj44 hj53 (origWord r))
      cases hcl : applyClause s (decodeOrig (origWord r)) with
      | none => rw [hcl] at hrun; cases hrun
      | some o =>
        rw [hcl] at ha hrun
        cases o with | none => exact ha | some s' => exact ih s' br1 br' ha hrun
    · generalize hr1 : br0.read t 1 = p1 at hrun; rcases p1 with ⟨b1, br1⟩; dsimp only at hrun
      split at hrun
      · generalize hrd : readDelta t br1 = pd at hrun; rcases pd with ⟨delta, br2⟩; dsimp only at hrun
        split at hrun
        · rename_i hlt
          have ha := applyClause_sound hm hs (hprev (ci - 1 - delta) (by omega))
          cases hcl : applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => rw [hcl] at hrun; cases hrun
          | some o =>
            rw [hcl] at ha hrun
            cases o with | none => exact ha | some s' => exact ih s' br2 br' ha hrun
        · cases hrun
      · generalize hr2 : br1.read t 1 = p2 at hrun; rcases p2 with ⟨b2, br2⟩; dsimp only at hrun
        split at hrun
        · generalize hrp : readPktIdx t br2 = pp at hrun; rcases pp with ⟨r, br3⟩; dsimp only at hrun
          have hq := applyPktQuad_sound hp hm hs (pktWord r)
          cases hpq : applyPktQuad s (pktWord r) with
          | none => rw [hpq] at hq; exact hq
          | some s' => rw [hpq] at hq hrun; exact ih s' br3 br' hq hrun
        · generalize hrc : br2.read t 11 = pc at hrun; rcases pc with ⟨code, br3⟩; dsimp only at hrun
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          have hv : val g v = sgn := by
            by_contra hne
            have hflip : val g v = !sgn := by cases hv0 : val g v <;> cases hs0 : sgn <;> simp_all
            have hadd := addLit_sound hm hs hflip
            cases ha : addLit s v (!sgn) with
            | none => rw [ha] at hadd; exact hadd
            | some sSub =>
              rw [ha] at hadd hrun; dsimp only at hrun
              cases hsr : runProof t ci n sSub br3 with
              | none => rw [hsr] at hrun; cases hrun
              | some br4 => exact ih sSub br3 br4 hadd hsr
          cases hsr : (match addLit s v (!sgn) with | none => some br3 | some sSub => runProof t ci n sSub br3) with
          | none => rw [hsr] at hrun; cases hrun
          | some br4 =>
            rw [hsr] at hrun; dsimp only at hrun
            have hadd2 := addLit_sound hm hs hv
            cases ha2 : addLit s v sgn with
            | none => rw [ha2] at hadd2; exact hadd2
            | some s' => rw [ha2] at hadd2 hrun; exact ih s' br4 br' hadd2 hrun

private def checkOne (t : T8) (ci : Nat) (br : BR) : Option BR :=
  match assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => some br
  | some s => runProof t ci 5000 s br

private theorem checkOne_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j)))
    {br br' : BR} (hok : checkOne t ci br = some br') :
    Holds (val g) (unpackClause (multiLits.get 9 ci)) := by
  by_contra hnh
  have hass := assumeNegGo_sound hm 32 (multiLits.get 9 ci) (0, 0) initState (initState_sound hp hm ha) hnh
  unfold checkOne at hok
  cases h : assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => rw [h] at hass; exact hass
  | some s =>
    rw [h] at hass hok
    exact runProof_sound hp hm hm6 hj44 hj53 t ci hprev 5000 s br br' hass hok

private def checkRange (t : T8) : Nat → Nat → BR → Bool
  | 0, _, _ => true
  | k + 1, ci, br =>
    match checkOne t ci br with
    | none => false
    | some br' => checkRange t k (ci + 1) br'

private theorem checkRange_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) :
    ∀ k ci br,
      (∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) →
      checkRange t k ci br = true →
      ∀ j < ci + k, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
  intro k; induction k with
  | zero => intro ci _ hprev _ j hj; exact hprev j (by omega)
  | succ k ih =>
    intro ci br hprev hok
    unfold checkRange at hok
    cases hc : checkOne t ci br with
    | none => rw [hc] at hok; exact Bool.noConfusion hok
    | some br' =>
      rw [hc] at hok
      have hci := checkOne_sound hp hm hm6 hj44 hj53 ha t ci hprev hc
      have hnext : ∀ j < ci + 1, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
        intro j hj; by_cases hje : j < ci
        · exact hprev j hje
        · have : j = ci := by omega
          subst j; exact hci
      intro j hj; exact ih (ci + 1) br' hnext hok j (by omega)

open T8 in private def ad0 : T8 := (n (n (l 0xe4141df08c40608b5713bc38c23522c098020e3ef846203045ab89de1c60049c0c404914a147740181f0894218609cd1604cee0121140241490908213073976c0099c7353989cb4696442463c9a10ea731f5c820a42613f0ce1345d00aee737ce7c08ee041720a00536e520887a1c941e0820a426067bac667273078b927c0a0 0x3134824004024e300c289eba01090827742601808f46d73983c9f031f99c74d1087491e81506d6110c0347ba2a839ce7c3a0818d8fae69048008049c6018513d740212104ee84c08f467022180dac8e47a0d00061f0222280c00beccf721d112862e32e207c73d1e8f8d462ec020a2062223e6d60b6c63714ce60f27c07cfe9a 0x37049f848597502600838c9c1b824c9443987c850be05c1780c08d0681b4f007b0f61b4468080483aeb63ba02d0d63ac9cc2d5a987302d0d80907552f435849a090a61d4449200d1c7213c3c230a0b1ccd41a4339419060f14a0064c082005ca504520e42e610c70d781a42451208ce5060f00e5c80087c3d0696bb008288188 0x8d10f7514611e1bc740298643e0ed22204f186794748eca870031d85793c8130950048bb029184240018399341705e21a3a008cf30494511e0051c048bcd72c060958e629c282f1782ea04c01149a3425d29ca20e72ee0e62a3c628cbb05e0f43001404b28606d3c430446917fdd4a19420954352e430088c5c2fc10c62138 0x9c400d8068030f328113e8361407586d1ca5eca4b10d7a17c048501547e7b9dd85d0a802200c14801aa40e8a50024f2a30ea09a44eaf383621e00c3cc9c5e30bc5158485404da2693b88340d80488f2f4244265798a28e82ec2e85e0b53886887abce7a0500a6190f82e82204f152074528010181a0683b691c024869e628a2a 0xa286fc0842995ec5317d0a540016a7291706321e14f020676efa090019302087d16a7520ef272051a083ddd5e9df0069720432892264823394183c5c8291404900886b96087c3d0696041762885c8b98a0380419a43704e06203c0914711a2488cc122417a298f4036022ec0a14ba05ad42598a5a06b5388620154094bcf7371 0x951fc628f22f58f1a0900184488c140c621aa00182900330b1014f9317051255831944e221878018799f8bf855af50121e25e92e80a460b00c025520387170110c30535a21e2d2f30911011a2488ce2006c46853a1d06d1ca5ec717c482f45302d03c1528025422cd035a9c435eb29d2f42f8090062bbeb964c0820481a01b11 0x356f93ab74ca20ac20c93e9bc6f80d58783ab1cdd32886a0041c624052500848f6a260033da4fc2b50c5b15c25722e6f9b1814018050f1a3ca2013a3ce21bd89eb4f5206b6a71e957717239a443c07c2682e0bc2a0148998692108fa30183999ee298603f17f3d4048148597a13ce9547b07990805d05008a15884a044fcf737) (l 0xc33dc530c02878d1eee124018638811043b45cc062a1822508412a80a608a8b64148373f7035192d15609200c31c408931da367e0164bde07c899480c3f703505630070ca43e6042c54345f00e6c232c17c69195e81bdae6bb1ee4a20ae427f8601a3fc21266e09c0c4447f00200890e514a390521110e20066f01a00c3cc82 0x224394528e4148444388019bc068030f3208d5be4eadd32882b08324fa6f1be03561e0eac7374ca21a8010718a412140082424261ed27e15a98ae12b91737cc50060143c68f28804e0f6c1dda981b0cd70164b778120b201844c2bc0323522832410a6452297ee06a4506488c1421e03e3de96257a340a82aac522a61a046398 0x1725ba80c5400422dbe48847c8028c82906e635193596d12cd7847c51266e09c0c4447fe25e42d901c16833114043bc4c20d96a8b440fecfac52bd629635228324460095609200c31c408931b3833e0094f781f22652030c6a0ac88ca43e5245f0521441e5ac5c22e0bc6070d1803e0850facb2cd1264e062223e18068fc0080 0x995ec5317d01a14a81c2d4e522191853e6706e60863280a1412badc8444610030e26100705c21881ee21844e672832882b083308241e1a402c0e0380f17c073f4dd3350f9010718a412140082424261ed27e19c62b88ae45cdf3140590c0287886a606c335c0592dde0482c8061130af00c8d48a0c9042997709200c31c40882 0x3698701a01c10001827e391d8518481cb7dd3ec9f541a028004bb4c19a7153e81748b9439fcc343065028a84fa48e1c0a0eb0da45ee2417a525a98f403611c77d12e816b088a45a9d12bc082c110f002007cd024120a500326041002e5282390ed8431c35e1121c8444388e50de0343cd4a04800c981041a01b11a5f880e182 0xe961508b188284620ba94b21845c25903470db67368219848c1439030c71dc16ea2e7d440b15067fa487e545c7e17d830117e8be41410212e8bd4e37a15b9c210a994c8b0f004a17880e01410083056027f4a1da45cfa8f140b80c840a82e514c0a1160da61c1280d00e08041809f938370af380578086017800621265308405 0x4123d414700a8c00305230860b00e004ffa38b45179b061a22a265fe5890b21414a38de1e0061b40908963a0481b434c3c7d054a84a8461a38b2c966b53c5eeaf38861805c4c5803fa98402403451f2091c5f4786f1d03a87f17262e1560c6e18088629a22ea8006068f30fda0a0a50530a0c13103f4bc852cc385ea10e23585 0x8188698a0c9050768b1a1d001e6a34894ae219e7032b0b3cd2a3a4b2a14008a09a1041705e024046a80060a400c02642c0c3379a5081500831d18c89a40880301a1705e303a2b10846b538780186d024225e06e80021e04818aa527199ee11ad4f17b806af386014c9a0b82f0671d04fc0f0180fc5e4809790169e90c44070b6) (l 0x502124a3119860a1560c65924cdc138188096482838d0e800f212ee095042093611ef63fa3521f3e35f0521762883cba4de45c178c0d801b827031022c40535609200c31c408931da5c7067e4351f80730f9190931882114b30e283241588c05070c03d62962029c0e8aa7dcc408228610502124a311986bf1560c65924cdc13 0xc226499b827031323329290a6064a008d802bfd98a0c032c018096493880e1e2085117400a40a25cc100bc20a4a408302b288e940ec7f46a43e7c6be0a42ec51079749bc8b82f181b003704e062310088a6ac124018638811263b4b8e0cfc86a3f00e61f2321263104261b241588c0507008601eb6202914dc6154fb91710410 0x8e0cfc86a3f00e61f232126310c01c41c18511730c56230141d0032503a8c02410c03d62187801907240d961c4a60e1400652288a40c94198357f02207c0cb41920c505a00d9800cc58a910300a3c37859740ea3931702955831ce6b2218a628012514148593005114dc6154fb91710416502184d311986bf29a2ac18ce29501 0xbcb558a0445c5314a001cb45da59b9f756440f819683207483d330b4aa4c59461d47262e1563e759948a014c2236122006032e2ff8051b06b09f667233554671a706620c8a62940039b6b68bb4b373ecac26d870e01ccc8221fc7f47a43e7c6be0a42ec51079789dc8b82f181b003704e062538288a6ac124018638811263b4d 0x550aa4b86a2c6119008054570830842404202b1e453c120612144011b8010d3509a1911a0d24ad12e384443384182b10833404906250ac258078440d147c03a064660682a30ea05c2acac8a014c223600333d244fe179c0b33919aa12551db59c69c1988881a28f80640e8cc0d05461d40062e1564228cf431c20afaef2eb219 0x638418398c6f30de4970640dc020570584548e06ea371067fe05010bc03080130af1a1ac8db40d044014100831e6053b00d1c7189c0f73110da3697f83650a80590d28655fc86142e85402c030af2360e66c235d18812b859125935e9816a7fe8e701242153298456011283b04020c0586b20102a0a60c83490dcfa919082cd 0x2a03d40e070a1c0e91c615448c28004a2146278047a00b0832498488100412e19159c085402cff10fafe8e70230f20a0cf0015f60df50eabb8010be49810adce5283081331a1b6b2002c679018a8a4f1e2bcef322f7210a994c158970de4320080dc160570dd46e20a000210935865e02648a9160c26341280d0730e21100504 0xa448a2351c0e84b13fe00e92e658bd17e0064ca0881cea2f73992265100a0802183632a0159ca8c032c6107220190f012de3940e26100719306202a0115cc00d625c744b8ad32418c1c8018c8c8911211871a3005920cc3110ce12a1e7b92189601e0800000506371bca201241c044a46c080148712068d01341181e1b18c8b0) (l 0x8a500cb0c3b9144cb80304ef015654025180888cb184438379a1e503898401c64c0480463189067208c044018b00383d87483d12c1ac07802a899180059119c810da41da8160062549401201b0c870030329b1640341e04778c61d0ec475a0c8752058016890c0880643a5010812068000340520046809a08c2066f07800caf 0x156e2851d12e1e095a648318391880001900f00a57584580601322146230e34a9110e3788041811790c087f5318cc350b65a45df5a22eb94a8499e63160d7519deb331e1c83c6b141cdcf0cd82290290346883c00751d0881f01b01903a006032274a91036ca3cbd10f0f4544988a68d6ca1625048e0f63305402880b0e6476a 0xbab7ce82f12a2057b38152338318140298ec128540b2150c2156691e866c0680f0166185f8318348a910c1e05101e452902051c3158b934a5444c22f07085093c8c239176563b04a1502c85430855bd0cd8c401a03c0598617e0c669c8f341ac0085182c0887207a3a4cc81c1880043c5146b00225347b072076094cc8022b98 0xd4740157ce0d800c530f2a605dba8cf4235d05e25c8e4ea401698c0a014c9399c5c862f32008a2d401ac4b8e89715a0e4c90320f34630461a6ab300d2c2a4003658940784310205040386ce0634a8a13cca200a85bb0b3641920e283845e88b805b305811623c91103e115a0c81d003018a9316015a06e94786f01291012c085 0xe943cc150794c00b33adec03c7a19815320f1a01aa364850e0330580792a60441961f00c8018747cef2ea6548ce028053cf0062c907f33a46aa34519a0780b18a1c810c0319200ce2065b3d532cccb6eb0c7795611141ea35801c1ec3a41e8960d603c058720ef5998f0f993341e8830d90648a8c5460a130c85fb88c5e86301 0x308e91ac0cf62104c3d41e99f2a03344887c00815639bd0cd86a01e6468c1d201088ac0c04990670033d0861026008041a01360658040681e1a026840c7806030c040906809a01026c148010c02060d03c3c478060ccc060780719304a0ec420460a3480c30162b43591ca120082a8004cd1b1c7085a1afe3d23759f19a07c1c 0x80d42d00e4d30a626c00be40c55457862342c0e49b1b30681e1032303c08efd0861026008150083400040591f28f501a832c4c34cc7853136025c6f30c422b08342870093b0d47f188ae75118c0a0188a848b480d31082458c4a2cd403c021e3c51da7c88619108a75330c5623020c50764d1170c019b34cf81f0738b06a04a2 0x346882183231c20c70c22cf65a967934980d2b40cf2fa48092045005e402084801e9381f0bd3a21ee4683dd484a41443022dcafe60c83d936586fb0db79169563c38869512c24594583c471cf3068e17a1c448330df2091ce9e0dc58804249c400d96665b759eaa4041aef2ad221652208ae661a6e82c78554310060aad5e47e) (l 0x26494017a56c611e1bc3cbc11544c90aa391d635c3c34b18e4dd2dc2d1ac22f00f385487cd2254404b78829866f2002cd0640901c91a08648c8d33e97d05687200e09408922ad6b8c01c1d2488960071b7b07a2390e567904952404101e8483344e1e97b9a2022c646a59f2b1c33850822822f1e86b3340d5bc812121a3e1006 0xd0a1c024c22ed6791c86741c8061026008a4d32004c80610260083ed0d8100bf1e02646780b0a64060101a3404d0818f024d0a0e75102d2a4479533f300b181402507621028c8c2400187204002c04de64d50910c32e378a0e19bb59844329660b024c54c08832c3e01903a20725a92930c220cc0f80640e8b02982a440f165 0x19181e0477a00b62cff47f2d180a24c009a00a659081012017e47c8f109c06a9b3c3f51f881663c298f20520021904d6392344462a4644a3a5bc04c843052f20640e48d1ff2231974b780431e6615ca0803471de2ce10649e80a3642a6183906902277080400b0ab30de866c1580d01e385a5444f239c82408771bc730712722 0x33281c4c200e1014d10320744116980580140d30c00e1c00c590d1241ea0012b30038cb80d0a20bbe812d28e60de105a4420834b998f00eb4eb860940e947624053440c81d008475a5a3e36108310060aad5e0804c0bf3482a6cf01540b0a61c82a1162022501a010f395502000c46c578612945188d0b6780aa058531b30688 0x3d11778b4ebdcb0eb189840981501452b2dab95568c4c009a00877b567d32d022a0630580c21300ba7ab0eb6a997484034c05926c2994184c864a8812010781a47a00d01e1e483021f234289d60e0e03c58759266198409929ad00012ac1ac1303d1cc3d8c081695223ca99f9b180581d002441034c3252405660039db088700 0xb1e8812d28e619a07c1cca2cd403c20df2c087d4cc310c56245321807ad0a484a97169c96d08c2392d242120e8426985680d200d202a6201a602c41902c9362109654841c882ad8c641acc283d34a3989611059c09cac3dd9652af937107fc1e1062eff0631832ab22188468771bd2aca24161e6d220780cbe6f10500a72ba14 0xf15f0587db90c03550c40182ab5782a13002cd48261536980724d8530f2111d83c0d20940680f08307049810f39009872f24287004a0ec42051918480031094fd72235069c43502c1184707a1e7b18a80f02119a034803480a9b4c41902c936210a48092045004975020431474120ad000550b4c841c882a42d6c6320d6614de 0x6a6a534a9a14cea66532a9914c6a36188030556af1306901ce62530a12b739c9739211aa10a1c0420462604442445d5343d5e72faa5129e4b150256802d8b3fd1fcb460289300268832023e478f600b19e1fa8fc5018e78f132c67710360e12a10854d13799aa10a1c024f23b0d44108d8388f023bd0e488bbc6e3787fb3cee5) (l 0x65530a9754b2a5564ca51526a924f9885be8b22b22b02b10e91461ac0d765208935f1d1ea8e546aa31516a8a544aa2150e8d2e86542a3611aea84541aa091c280f467086735d02a8053fa9f9083b9f54f8a7b4f13385483813d278b9e54f08ae53ba9d918ca7559f2739cc782144ebe2b9d14e6a72538a9c14dea6e536a9b14d 0x13cc24c9315b62aee2388e235cb153629ec52dec7e57e576163d628ec50def589fb4cb54c12c12c731cc7312b30eab5e16276fbafbaeaa554aaa154eaa6552aa910a6299064189bb133625ed7ac4add46849dd4485ac5ac5ac48dd45d42b7311f6236fb2ea054faa7953a8c454e23e563841822ee9b5e9f55f55889b10f74d2a 0x679cb3913c8e4566aa99662f6165af482a08459492259286c5e8879642f40182c75632b1503c068712288322fa1acb11540f988c0d40acb0d584ac15602afd57cabd55e2a48e92bb55d2ae5570ab74492ad956aab4559aac9562ab042e0b0579855a2580601807ed70162cefd2f23abd305fe62c6eae4799e6798afbfe956aab 0xbf55f8afb4a208a47a2fa479abe55f0af757b2bd55e8af35792bc55e089d577af190a2ee576abb15d6aea574aba15ceae6572ab915c6ae2570ab815beade56eab71176adb57f2fc5e41216d23510a4b655b08c156ba39511039d444b5900cad556a202530c8701f03c1bc2a57f8b4d5a4a9468c739771845a29da5a0acf49000 0x847108483ad30ed60b102c420a800f1c4882c6d24054d08388a21b56ad62b3aa4778a0e872445dc6f0eb16b6cbaf0584cec1ac86cc2a102301e287aa002c69632b1858bac5962ab1446d2c4d1beb12588ad1188242d614c3d2e8c3961ab0c446ac2d614b095842c1d60c9c660ab04581ac09130c051548a142530057faa417f2 0xd7e2d12411a07a18669c2b06a07ae489115ab012036b550c40182ab578983521b2ad332347b7e44938f18d4535e0c495e8b067f21420013fd202632047b7e3e8f5f058cf0f7f055273e0ef832861f1d9754131ebf2adaa0154cd6f43d18be4562b0840329995d50850e0346a9568164169103c3e6f119c514029a14b1e58ea11 0x6ab3008578428204142a2cb2841903a03e81e4352980075355eb0c9d1d491244d78d2a192934a68002442b08a8e38e2a0228fea00aae6098d0f9d6eaa82406d040a0e25884612022082a2828a2a0e26214242c64d29b3e01ae857304d865045cd650417430cc229ca8d2a8aac990500d0020023e11445c258c1864a91340da61 0xab1f64ea527549e515551c7e08c6b98263439b6a19d0d3d50cd8a518932a02020544d036b5c00ebad002098a40403ea63a31500abae35a312aafaac618a8a0a53286506516869a74ab80ea8f85e9177960060b1ee4e65269431500840a12041508504091641d1f0000b95a7f3f2a4d0f83e86a55200f2ca50301a96aac005f8b) (l 0x88220e0e029d04a065a8e2a8aa9181403400820a2887c03045d0e0a05a872a0152541c1cc04e589a026824b26c3a844085b0dc3d170156155895345038302b0aa9a002042eb8d68c62ac4ab1804e309142309022a847a31696ae3501f0580215060698b7bfcaaaa29a8b0a45024555d42413ea22ab50ab810a9601f0bd0182ae 0x198258919b8ae272e5e9130bd431502833ae503899512a30ca3eaa72bf104cda5cb91efeb4ab86033898a27aa26a2ea970aa12845e1221787f35e07000b88ad1218060a093395635591439508d04485e344d7996a681e0ac4f54515675321422f0e153954652309640caa5c2920e600222da8b2b99b14a6114924a1934c0000e 0xa64d427ff10172ac446d04c81d43a2e60fab70942849422ff1b1539536973e48d2e7a99324545cf0dd43950f14fe344475060a06281aac9a814cf167695af65013a64d40c5131d1c59d26ffd6204c91b40629d04a117f868a2e2d86b3ae7285cf09506cce166e91a59b2cd53e417142550d1594060a1a2e68a8e666b32598a88 0x4a7404628697aa5ab590765ecd9c1d43c94aa15202d59320ad8ae1a86a9020a02c06a0fc1dd6200dc04ce250360058008691c0ca32e1dc83850c151f5a120b95620262ffca813a099326ab1a81cb782b00529aa6829131d17eac2141020c97404d103203e87951d151e59733f43db8109a1f07909de3daba614a6501928cea13 0x6573d42b52c9091ed492573d746490a227c1216255542d557015138158199a2a46fe2f7d883e2be87c8faa9663cad66b7aad4e1120152c05a86a56709faa4482a55913054c55325d1103aea32bc64c2f6690a81cac9964ea244a850950682b8c185895350ad55c05434f43240785d8090a0b001003a1a0ad2858f2afa1f23e 0x5c94428129443341920c506082c50a055058306351231f809ac50f5119097d1d80160020dc1ad5b01d0180b42ad6aa91a946215a1b8a16d80e80c04952ceab52830d316969637f4ed02d000366264fe5d293e446976c0ad42f5a4a491104a3913c35c6b03728bc008590c608c28c935d21246b4741b372330ec006021727d9b2 0x793a883ab84b254a92528225b612841ba0d949408d01c0289128881a950651bd43415c60d6250d53f00d122c0d14d348cac004ad15b36a56800818aa39f100968d3900045d412217016aef866832493a0c105aa140180b060f4d46e3820ab2a96849900008867f2da41267fba37ea18cca401a45050882bf4a231728127554c5 0xf5073c06500d4ec024b154b13ec68d2b4c9a858b092c543150d55f83ac00d42295a64d42c593058ac3586aa190c52d6ba820a8affacaa1aa7e01a20dd51605434d232b1a7a01951bf4497681680008e295857001a8709d606ea9c0b2565b00c05bd57255c141cf2895a9505059c5ee37a8d6a4011557fd56a710aa2abba92552) (l 0x82792739240113519d40a0704910e4d65278d6149cd5d6ac8375aaa311d2a494a0896d81776942687c234072c36c03016f50000a09af0195535b4c7f506551bf077c03211ae218af70b26a8808f5a145e6a6987f46142c0046094c608c28c8e13aafc00006aba9248d06cd45002a2e6c4370e506ea92aa8a7008b465c2e43016 0x1a856a954acfa0284cc46766e2b91aa96077553152e506d593019c63089d44295f252aaaca912d547d50486403c4303701000000a0020768680e8a1a12f4300803e80000a16608c0b14b15d8106abafad796ba917770dcb47069a14aa782019512517b6573a5c8b46dc4f1b435c462bc9c20089a874866518096ad6d6b4b6e27 0x8271299da6bca9dc1c00e2aecabbaa6a82949a2d8d26682f54d08f51c83d07b51f54b21904f0d73624c3fa74a2f00218c11851940a9920d81f230809aec2b6407aa2f70e1442262872112a641645bce0763461c7b57d03eae247a350ad4ab54aa567d01426659f6759ad4e9820ed570009fd6392ac0bfb1ed5f40faab33123d 0xb298f44554067accd00469ead0c325cac64aa52a5532507d510fecd62c9b847c032b2836842e2a7881a56c80c2333285807c02eb283646ce9fa5341f953b47f18a2749fa6dc4d1278279270666cc8e2c60d843e1220e099dc89cad9527093749b2d911f9fa72440c07e87200002826bc42237ed705e058321210c6146470a050 0x4160ace86e292a55f9422f88b1877b826ce2ff7ebdbd2329185192a555a519176e46a7eda8635db16d68a85241d3f44528e4a672976a1b3746d49a83f800b542d8090f950c046ab1a0ca83a8eca392ee5a2812848a12aae8a9f20d8fe0225b01b51a00c0ca16010b715e546d288d57d01f2a1852b948832a0ea492914aa0282a 0x406850cacdcd1e6e01a954055583715cd30b540ea3f0ac6288cb0315c243ad67b92041551555555858ab78c132dd4b653a546351895325661593749d443d6425ea8050853f8c511d4d1199423509553d5a184885e1fcd789da0e04f1384301394b90004d79caa3817a55ed4505d78ef20ac7295aafca332dc5a1de117b057a51 0x28c63bc0e9403502943f52c14041130478402096d0baac9c4917744470a336d44651854138bdc8025808b06a5d28daa362a3eadaa8ccb4144d422f848ceab9286442631de072a012812a1b287ea581142d0000139c8cca8929b4a362bdc180bd28e8b042886a121a3567d4420284ca458157c8a2288870c7d508bc1233ea3401 0x72c8010afea39280000fe422164aaf3a44b17b90004b0cb211a54ea22ca622845e1118d64bd51a947215102bcaa4ea3ba9142d034aa44adba8d0b51829404418aa2220d4243404d0d3a978a8a28c8a303754514cd43400202112d360958155fd580518d125a1425ba12554ca875d1542847758eb395fc3ad705a88cad204628)) (n (l 0x2230aac1a8c69c17e5df10c5b001bb0121140554ec6f68f5f2ed502231a3960a02de91f9e1121303543d5960010c800fcb70a4d798cde5441eda1a25de12f4a212cbddd382ff1bcec4495f6b57dc384232ab834cac02aa5ca80ea5f05e27093106282aad825a1640a8aff8bc01d77645f2bc27083147a52154d97180bf2b02b 0xaad2cc45b52415185579402d40ae12447534cb62f4abda8f2a450be218da0091225dd1bea077c800241e9534354a4779447f51ed5c570b140058ca16a16a85cabeac8c25142859505502d51118c1d55152baa0f2bc609ad8a033d66252896a599a008c1c1cc00a74ad028d4a62a8d6a5f2906c2c9ca442613b8692a660023221 0x288432ec05e080b260c5586b125644372a21066240aa4228543d4d4aae6a0807422c12542a1a6919581d809dc4c654c1570598ff1b65df009a930aa3a1c8006c900042254107e44048f2a8c8985de9bf2281712086ad42850160c18201a83f0760267a78003602b288c50ee3b4902af198aa47291ea4cab6cde0d02b26d5a90c 0xc02dfd6f82400ba8201d02d28e4129403504a44a9d04c52b8698fc2b07a798cafb1a3178ec36220a88cbbe1bb505d65c0e8523cc651294255009b2010386e011474080d80049c5d295f0c802ea6bfabfe091c846a806a912846b350142d52e14b38bdc0062604578c85524949352755b66f06915936bd48a55796a24a2a38ab1 0xb03abc6442946addabc2a39d0abce091894b00054a58a38640f2f0a8e87e11706a5c0b6a09e09006866146a3d09052ed4721904f0472a9294d517801033c0a50cc608c28db32cd402212e1722652926a4a2bc6502a5822949e56d8302a38f59a82bbc02e54195a556c1495522d51d564eb22958d55f526143626480150f9374b 0xe368a66a99ca3228caac9930ba98c9b2e951c7579d1052695215241c12452926f3b1010282b404d06807351494ba54e95711609ea69b3ca2d1225c3a69d5b25b89c631a9b2e012a868018509547354cbf82d8162820060650b038ae9d2b313d5435431bc030569d5b254614cc5c08c6a6ba934a31ecbb5471c1331d593b4ac2 0x8c8e16ebc524c506c531040a0e29d86c87c82c03aa081f8291e28ad5091003280ea641685800004aa8243201e2dc020a1800e79d4a403894e2ab1aa042b20af96b53ea07f846aa9881c5ae04802c001bab0b42c00684bd11aaff041430090020000f9633ba968ea5200b30465c6c6ab20ae2bf108ee31caa2a866a192adaa750 0xc2311807551514bc51455b2698fc2b0102988a5f2a8024a1028a2a2f25a4980a8fb15ff1f94ee1006d141251785f38e5542bc0241f94ee10000920a6cb9c62d0184c82b1aac728fea070ea4601d14cf51d54c854f03336e0f4939c6a4e971892d41c1364314dd12aba71fadfa075f16841425bda76014942f02c19050e4218c2) (l 0x8e8970a47a90b955ca261bdd352906807551514bc56d8d51b453594be218e4d0246d80138c655365cd0370b083aa8f6a642f248363f8145474584431c8a35fdb630ea32edaa16c6d156346551a53354ce5191467519551c76c9c828cdb61940bd5436d178f47a38301914675195422e2babcf31870adeabc6a3f2c843b8c7281 0x9d8acbe4ac8ad2cc030bacb04aa6a050daaa4094d451a8dc1087ea9ece522be852b2c540cf0216205828719944bcba0a00cac20e5429a42495c576e55ad51a1c1a52eb060fba80400b2e95b85801c0396449aa1ca502acea4a219fd6b55b943314b2ffcea2266ca992aa4ab5eab9a4aa09f44329d0495df92f04b515543d4bea 0xa3c289c65578426444d4a2584e40734987fe0843283087032aa87aac84c85a1845d008aab2ab61a742b9e104c5ee3e00256a935b6aa3f04c04aa1537a28c8a551397995cc22b54584c46d55a3504014143b8c195715ca656d80406852b94fa509515c14542c4ae22f715d44258c17d57c95915a565d4223f00804aa150024122 0x92713f9d43c29e05450869b431ea16ad68e0189a7ca160020064ae42d50543032211e14f005aa9f2858008072f08e7102ca2918f0c64555a51e956772e94c8553d019e3ba9c2a6fab82a19aa2adbaae696a8260129647287a9dcaa7265d7ec00280d500830e181d2b20aaca8f2a3e39b4d8b8c0a27ad8c0087e9460eeac7a872 0x9280ea8130b04ead7549fe75283844c1110981151dc1c0ceab42af000a29ca04002c110e23e8ec75095442c21070e02221308428e067d59c5028091f82c11c5d3a4b3dc4f7114334c14055e990981c0cf2b3ea7620274aba45d1a0211f19e5e893c5ec5af04e854800e0cb2d90a21196dd2d90e8173e94e2a6b3a73ca1ff778a 0xa25d5dc608028592fd40cfeb5076b89028030b102c06a082acb2a8aa6120141374cc0571d483520554f55d10ac7d5395515559dc7e511d3fc119003b55d070598093b83819f51300199081920c4c2c0045590464ac975a584aa9cabd62167dc754114f45579da40a4e754486699a810a69d80aaa640193a00514e5110e328669 0x1524b0b146e1e6a5124f5e95454c80baa3ea592b96c6168075cc2566959852fd273e7930d40cf061c30445765563520d56772014d1504cea53a15ca50cd36502d54281a188f2a1c2b54381e2b09c803c14a0382bd72067d87f36143353c0160027100a547b51896c62b0ac80f6bc419e54c814a822a8e290564156a7a283be9f 0x46e558121278a9f2a94a37073d8a6c1d825510c0361d95513810a80482140aa0b01a8918fc3d3cc45033d5c570957372d41dfb8d5e704cc5548b98a19a87199daa213a89c281aa899b8ad2012762ac49750b540a3bcce8a9253944002095451850e1e4b4315a4aca98c66da71e1039a48153c08a2b30a1b2d68c4d4750b0011a) (l 0xcd5d570d5734e541303957299e20172900a33ad8cec9100b2f3882aca9902e54854d258283be14018588160352ba08cacdaa94b1d672ba2485520d432419a49d0c2aa122d1c90854304010a00c0584c41a95d14628aa232bb6acdaa94bb99cae4bad6c18f72272c40b00b947e0305181c2c003c512ee4c2964b25761aa5c858e 0x6adc01c22602e9eac4c0e06a15ab55055640540e14f04c224ad4ab54a002aaa8f55288c4e820ea05155556d08e9fe070119003b55d7669335987707034aad4a825e346c62ae241d555526955b499840a391c0d4a825e75aaac9c4f2cd4995261484519f678049462264072a99ae00483130b001002d2022e628a4dd53b55cd50 0xaaa8a8e2b8c03954f3ba4301aa5fcb13909810518151d250717b944f3b8427116354a131f5528d402dd3c928aea94aa09fc06b20ad54014d307d5833c94d97109f49231f8560f4f2dd5d350cc1df5494ea27ea0a2a2679a9c6ae9648a65e0cca38286a99c5edd3f0523c345db2459daa1a76723894bb450104a5252022d44388 0x54c50a853293ca50a9b6a0fa975a463f0ac0c67a789a85e098a4c13ea77a8145a88704e4cce28780263eaa24227d41301960b3419047c8f03003834ead429e2be1839ee928bc135034a262575146a77a8145a88704e4cce28780263eaa24228d4231f23c07069d5a85f0c1cf80cad5365c4b45028646e5581ab646287eaa1aa8 0x10327aa86717b9255653a8a1a830a899eea73ac25d21fa944a090287fa824b352c9341df564109935e0175943312d146a2128a4b21904615ae517826a06d44c4aea3c156a375940a872c80140e1c526604c3ed36008f78a3c4d0eed3c5eeea925b2084cb2c9af75143310149e523143f55455a80c8bbf0025a028557928c785 0x54b54bc5761433065622f1d4d3352f54ad5511402d401a52b84d63f043528956a21c0e07ba8f8c809af590021f6164565443566b3b02126b946f5ef509c84d4615aa020ae307083826eba86679a83be742b46d22e740ad48e528954e1c6b41a48e52354de500a24bc6012ebab68c4f802ceae6aae609a42a0ef9e010d55450b0 0x9e9e7b2b4868c02093e964219836b014d54bf52bd422a32a26be0af013846bd920a4729e000845092580822aaaea27a0995b409c9145021dfa4e3caa3c5232b03b0d25d4cf4f57d1c0a6567babb2a19834b197ca68a5f295ca095154021da89823a0b0010100701192ccb8c02d898ba1df26cd5b256c15b1552d21aa041eac87 0x68255458b1a0992502a2c488b5feb020b026dd432cb65d08150100983d9c2953914aa050a69a463f0ac0ec04cf4f3e9537530562f704962a8ea88622ee2866a4283ab316d944c0103c0fb2922b4994aa232a98ab0a13d048a8aaab0020b02f090b0b10f9a4c9452595622c00828644a914a67fe240a05506a2463f0761a6aed2) (l 0x801230c755b95a053716541dcac4298aa343994b8ce603ea11bc628a838049fab4100dc413d43d539158b52c888870368a0979d8f2d420fe52010fb0027c2b462f3c9411af90bc747c289486ddabea0222ea040f0184999a13c6413017471f8a9f2381b456d5412f0cb10108aa366ca7502045aa62a3130141df12154e5f1178 0xfea802d47ce42e78053a0faa9c2ac884e148010fe0cac7c4c6725d6e4ab94a9c28981393000879a8ee59a5450428a91ea5b15ff4453e0d581ca8f80988ba6a863a990a5b1a1500f66ea948950a328d0e102aa4a6914a5625548578ce7504c5ee0133d59155f5452544cff53bd54757495ce5070113f9693e620400c2b20da830 0x1c0cea21398390955035b88baa0c3d45e9a06020a8a284e4b2a0206ba96ead92936a41a9f58f8061000434a4ad106c17560c6be92705c72500886a00292a31a830f457a089c49c28244e0c8a74a83be11ae4a4f28d0edc01c204ad22b6aa32a844e60a42354056c2bd2f0c229630e850601faf9eb84208b4d3550855b80380c9 0x54194f65c084ebec21f17803f5ac0f8026009ba4c4350602f297027549e524d408172aad21382c28fea1404351bf60c05e52e04ea93ca0c05e52c15b0b25f5d0bca0c0b816050cb052d15820a486553296000306082921957d64376fd55230435020b1b8054c55d15a656dd50d504ff7409c3d141dfb8d5e719946873280908c 0xde51450baa3e0b65f652c683f51015b17ac01314f5579d624a6a96596c2554081b6a5daa4ea29539651b65511064ad40775df8996e8d502a175972a5a28ceaa31b556d9492eca09c0ed46755a8292081ec32d94025a2970a5b10f5269cee559955e753d46875992a2b17b8257656a146851a55b856e5462a729cc0704944d05 0x6007db7c34544756a94e65290d9ca854945b564941c62572579d4a80ece4cc2555159d5145566460ab2ca48380406d8b4a14a950a093417db48b066547072aca8b30de05a5f69350bad252c76058209ac005d94653282614294eaf18b2a2a28a0a262b2aa016a05da908b5707c2c89631380420000832b68d5acbc4ada96cb0b 0xa04e5b39f12e29c80fc0e3b13d66410cb1b1acf5717c28a85f810c06fd5c15f7d280a00072ef36e7c54515942c18659b9d6a0ef8287e5480154a972685412e3a845f2c38200422346a400aa5269c8c066aba920ede2946162956a386c72f6d942221f797ba9b676f1ee288b2d509aa41a90ea09856a5528640e2a88c0b3ae380 0x68462264070b671685f7236521ae59ab70e512fdab8226ea5028b2b6514e210a161be52cc8f521954655094cf77b543356542e518884127815e7d8beb5f52e396606c52194885fa51f8fa17ce88651b17e64aa2d3101423522811126467feb01b546e52e029a08c1c48abf2af91164a000b45f8d1dc71562054cc63228019605) (l 0x3ff4bf95670355fe17eebf65322c8070bfaafd1359e852a1c12d0aca1614e4df15840603755907625ac8f52a01daacee842f082a1f9a59fcbd55506778140e08b28928c4142b1b00c004b9580815a4a1403d8b2bc602c37cad98e5bd211e3f24e0ab86ae22b84a2721326bc985f8a023c1df2cd4ed56fd5a35725422ffc17de9 0xb0c0c0debca1505f21bf50305f2b7c1a157852414a809aab3ba2eab5220179237c2c1e19502f146856fd6ca09c3b95c051c149af04cb451c54e605ead9073da82ed999feac283800844525728e50e070d488b2858130381c8571d4635a97241fd4825ff12d2bfb4df221f051310545e195019d5bc56f958652ed48a180bd9625 0x8abba8b42814b152898ca1100cf2aad2800b2382082aad986f1de123704c3155714b05445cd455255455008c4acf2b44a7829256c5c9081521140039694000cdf006d8c2aa72cc4ffd421e77a8e9bff93d6a09860a270a32bd454450ac43fe19506ad54542d09f52d5576520bc6622805bf524154e286ade16b4232bb8ff52a8 0xc57d43452cd4b25241c028a023d1a8ea642884ad5049e6a6100465b91f8003e230fba91aab6ad7161000db580eaa29a2e011c98a2aad9c002e00263f1c8000788d51150348b052ed4ee10050d0b6a2ea9187315ca50b01981c57960252c54a3241c75d944e19a964a5629e4b31da6a3ab7aa09451d1a8ca0131d4325902051b9 0x4beca19ac4a1ba8440297ad8431024aaa854a818006620a6ea5fac43f5c001793f71c0e7ab9aa210c9eaa015414da57d5433185412f80816161400acdf00c07eb2513253b12d6543a24bab80a210c9eaad98056770d94e26528c5615020e7aa66260c951486402b6a1d94b849aa2bacc81150027162a5e29dc230e6ab96a1981 0x7301c024422998cb55b4d4e51cb88a413394a25ca9f2a910e94514df39417cb31da6a6ab86a2ba9702c94627c28641c0101ed4e60043952e151239335492212d1084a27a00a6009e0096b38011c1fa8043003f003b02de297dd43345144041604556b1c01b9325038014494b304aa4a6e2ac6a09870a8133148219d48381d051 0xd4554862ae29c2314a7d033e03203801a0a02c08331082b88a1125544b53615102d8b4091c0800ec43655c0420af7a888e58cdab38b318fea4329aaafca9c0ab3a82718054e38017c28aab000b65c11e2a382adeb8e00fb1f05fa8b0a5c0b3564b00ae6d5dca526d45852e059aacee11811b5b9124a7078180081058d5b20f8a 0x9baa6fac02b16b96651a944a8d2ae481328b5c54e855bd40e12453c1b3ca210d326d49d5819bf07c56194102741ca91eb8a708c72adc00c63d90309d50a8698edb81039097c02c42a30a502c0815d2bc8636a1ea126a702985820b49092c26a293a95120a0af12930a210dc5f002b21a009845612500f060a0d851e54f640c25) (l 0x4ae15a08869152e402a1178b480bd813b1710f3b9b1d9adc00f681801dc3d780730e4a3fa8f1b44001bc7b0b2ca150ab6e3c9d51088ca928a2da3e94106e410a201ca46056c5a53516e30cbcc18755d1006b0b2a5e402a6eab5bef62892b6a099525d56c2e68e450402c21df67b7824320a0427d7116019c3921d409db14a117 0xb60f61641657621cca73ada01590f0b0f2af084472c6a566325160753b957553c809322416540479eb50d821068434b0e28f7b388ba83415c60c42c683d48695c07067d068114a3d6e082ee8045943160021d352d65a0010638546e088e58d2aa5c221602504ce955c15433794a201fcbb29b8e12c2ea3a010004fa0287d1575 0x477acac3b553e2dc17938457fe6e0450316b828108fbbc4d2558bdd6c53a1572409945af8a070b350acfe000f2590d7a52b55122f2859455a9ec088849107728f8a6172b2d243eaeaaad6a993d8532910accaf385b83e6f9a245120baaf7a94aa7b002212d44883b147a530b9596921e574d5695448097224320b821d540946a 0xb0bf20d8bea5f10fdb0146013e0136227c5d52a94eb54e1680e8446a2239635ab31c18a79a845e056f98035a48a482d823468c9f54914a851d07b07c55ed0faa091088eaa48a4fa950a6c16c2f48ef595876aa7c5b8811793842cb57fe6e00772322a05edf751516d4148a5128e81f14122111d56456d449828961acd82e697a 0xfc82aa2048e6a2dce60c92ae885952f1adf3b557f42fade96b058112ac92cdc040711c9dea9f0820a092a1901b017632b8b5d24568cb35f14e8565552553cd40e418a09a85ac7289b0016e3b54a851f156c4dc1081b0059905517d6b81daa02bcb5602ac3fed66224014eb49102819f050ef50336bf23ad46155ed0284ccef55 0x4fa85c839060a152b14103b0440c1292824810226589d56254a9ec01ae8254cac069a2dfb8cae324a9d01027c83600cf00cb429e2aa28d1f4083c52031c2fa2956d64dc60c89588959251a03920885b8ae0a0362d81814d4188bab11acd8248886b5663249422f2b151a53e957948922050405428843e8030c49110d6a845e02 0x626589d40cf0a92d123440e1b8c48b153b943ff048284cd5c4b43554702c15621198b1b83129dea31a9a0782b801894e02b9461488248124081142807e9f0fadb443eb032c30a221c36c9406d939f6cd49d56014b152c9422f0007b2a00a1706d57d94ac5198880e8449020452ab4072c1d70387ba96609fafca762b060553e8 0x49229564a00a1706d57d94ac528001201e64403dac7054b9c849020450a33aab5b8ea03bcfb28788ac52b95233ca20040e1b8847a879aa7c3e903293ea03acc3780e71edefaa950afd02353c54f352014584810400101c63c55fa0c8afb2958a11a9feb69242e255033d104b46bd4d32b94b05df0037c42fc3ca3a010004101e) (l 0x2994b154486c04202401f619900f721de067800250c32b0086771f16be1248b1403f1a1414267316292c832aec43c94f352cda07003129c00988962a53312b21b5110e18146d5663265422f0387d2b06ab9a8040cc13f1f547e5195044ef518beea2efb02a59968ac7ab642e41c83052a960ad119135825809081d8c28795920 0xb082775258d606748627e1b5072c1d700bb02504922b51a94ea556bdc8cc294ca2daa56a55a95ea132a48a9f1fa3845c0affa7c709b80741b0523cf4528d4087808587c5179106a6bfac586472498a140cfa0c001f2a81a85c1c15f952bd40838d801030ccb00b402e41c830532cb82c546440909635819900ff0e8360e1bc18 0xa0248ab81f952f94b18246cbc18237c61458ac209dd42e0ce9ac2e0395408b9d6526a3fbb054b1a95ca560505c1c140899f952bd662c662d080c66024840170664d61701b01d03e2d7c523cc5505009111152898e070fa504fc7d59204a0920408ad62c58401707057e54af5e784b1ac0208394eb147f0bd105b281b30001f2 0x68e44062d4c9559dc144e8240c328801a18542222e5131c0e1fca402d7c04fc5d51fd7a001234902501022f58c159357c807ed1864a25c2966fdab0aa047d1228d00507aa8dc9a0817006626c4e0110dca938b16aa5ea263868820c1b088ec19461140e000049b3034011b1b00005013c0e0a41ecc472f8c1ab686abc1c82817 0x886e149d589944c762d40297a9eaa79a8003f540e1fcac420d1b5084d8001a106c1bd60a420025e2800912de0e05c025606b9d04806f50d96d0a00260e4140b81b1fc5280c1204c18237d8540003456ca38cbaacee3729dca1b186437ac2044806ec665805a0111a130e82e0127035ce82401706f57f15f606c10b198f516804 0x6147f0c80718b41ba0d9014730286b41708e06c98b4050c1924a3149335441f22013f2eaa220ff58c54942faa3527b8c4ab67b6013f8bd630566142035c1a532aa491865808ac809d9663fc88d409b81ac584482d80207a87d2a05894391a1d6770a952c459adc6e1f9eca3628284cc9001334705f516aa9c13e3803a0662700 0x1c9c80a13384ba6b4e3dc431aa4d78144054200d49b304fc12bfab5c1a532ea1166c7bdc62d49245ee436de2f251192c66a01fa3ca1162958858881634e03a94da54cd48e05c000712bb0229331834842815f2faa3eb87480074402b602ae02a6c08053c1720a11c03b6472441c38442ed965710bea8d49ee312ad9814b2d3fb 0xb29eaa80287402ee029eb0ec533158a46e2a6aa74046744c084f20a05c1e940edae03a15b01d8a91a84454b1c54f157454f231c80b984df3f8c53d60188cc55c04709a196ab406302de3f843ec0c4c72279a83a273c02d663541cf6351e40b901a91ae331235088a32f944f0b43a20cc61d318a10016705cd40471355ba06628) (l 0x819047fa81ee7ea81af2d8278a3281ab01a74b831953252b54b65521c0d180cfa02d68f2276b60fd503364f87d0000284cc9af0285b2e58032e03262236063c7d2b8003160080067080a898e8920a2d5819b3ed4f95030e03063205905a4cfab3cabc2318912a46ab1f3002fe80d5aa52054235fd4a323805ec2318f49aad067 0x29940aea830daa3aa4d11c5711563820ca20396038e099c427f28c68f0526d0080d03822b14ef5038636d4123268c052f1592517b9e2a522998037e70d46f52981bb01b7354a8d297ea11b2283474c03f6092dc2382a14cf53b14ce5949212e9d206e45ba976ac1294cb04ac645b436a89006ccf811419093e0b686d54106c4f 0x2332c0a2297eee2b954a562ac707ab0eb6d0b2562b2e9985082958b6d00ef9974076dbb11c3f8e79a9e2a6cba183295d1a32e92800eb8e173795d60a5aa16c5117aa01d332c8be578e905d0ac5655218b705fad2679a9e8a59946a73013365cc358bdc965039e303e2ad0ada35131fa812c080612a74ac2a807e11d256a7188e 0xfe01275c1812dc24d5b275850119860aa22b8ae55a95aab1c1eac3a8681c90d047056ac6ea78a9a6a6cba18328d197403e6385e500e83394525fa81ef291e456f56174b78a1663bac595aad50b641eaa22884c358bdd685268d52ca41e140f5a6c06c66574824d5423f8669068e9807ee0c7048079dd700f1999449ab64eb0a0 0xb075020712c9c8c729a8a3ef996ae2f9a2a4b2dc08e952a5a4807e79aa52a78a9a6a71aa78a681b30710203240a340b05ec0542917b67941003fe820cea6511fea2838080d06606f52981fb23ca65206338bb0336873407dca078242fd5934c923308f2ca62130d4c258bdcd453c54d35048f0a111754d80d8b72de126aa1032 0xe88e012589af048e2b573c0e883a18ca090c476c8ddb1cafbbb12a08fc142029250ea8cfa0476895cfe02373448ad58455895278d0a0c856aa3894808cc4d7990a682f3c619411781159a0468293c044e687c6d4088cd02043e30dc10d98953f8c5166f67d4a42ad4ad5ea85d062c10b810981078d45433cd05f28082c642919 0x97c3904b670fe761c8a53ac68a4f012b896772161e53d542a447ec7850284b2845e6a28649d8642825315ea086c774391d9190b3b03276487950b7049e90ca758d15c8504767fa80501533172c17aa3b23254c851d50e2810d94eb380ae53d151b739158f5299eaa88201fd1d5131d8e54a957258bdc3a6788414ad56893140 0xe9a4485f828734ca34506fcd057c0c509e34e9a642e2050604fe3294c856954ec0c9d93f662804f604ee6250d8a434cc04f4114cf57ad63453214d059d819091d896e68a935e09cd102b90a08ec7350f2c484d5026f026b0267738ecc77402eda446528e2a24346813190b7341542c03a19feac8a8a0f29a3ca3b21d56582436)) (n (l 0x883ca1e102c714eaf20f450b917aa0b0cb1015f87943c2057629d62955f11e8a2160adcaef9d0715ccc505664054720abc0aaccc20e839054e054624b67329fdec82b5084af3256761eaad5ac70a8eab1cad72898f299700a1014928029f029b0ea9e45052e1e5e2b51b1156b21b4e9a542e20526fd8d72a40a0a3c0a2c13f8e 0x985f1804070c153e94e33114b32503316a79cb6ad3a6b35641ab40a44a91ca282248e2020326ac8aaf2ab5ac55ce46756be478a483c5ee0b3c752927b27dd9e53916b201f9caabd2aa0a094e5520547d43a76471d4ff56a918cab107943c26a502cb3468c8f30b6415a848f2874ec8e3a814259422f4114cf53514360c08c755 0x515925b0d781cd0de80230a86417187a538c426229a064548a54255425bc1495ea3da26809096218b8011eec1f146612808007016fa3c5241cfa5ea04a6cc45118d1a82baa02db32c8be578b785d0af5655218b704d0c153e94e33114b3258680230382723bd7a31ad0d4a7d2a2405ae1e901bb0b8772b5c2380b4c1720e4189 0x95b15661b04d7abc85c1e935a9ac47e0c152576b4f956817d80e228e8cfd500cd58a097c55f54123628fea0bdc4629981985019a569949438874c2032caca2946742ce468163f59211f29cea11b882f305c05de6b9184b690b835a6b53588fc7872256405d604bcbf58ed41738ee50500005a114088732c7ab3919e539563c56 0x544159758354ea56c54a3251490724140275a8a4fc18aa0c2c3eae4063ab62acc3609af491fca4168110cff3d149a460b0db051f5004c5525b6d5bea6de0183923759d1143f551c1f8315418187d401d98792896e3fa84404e845e9059a93ab700cff3fd422fb784e2968aa00961701f10a6817f823049d2a519d4a21c0f2031 0xaf3958950591d4cff5e9672dde526556a73f17047c8028d62b202715ae5250491c404091944282aec4f2032f032b09bfa93c80c9c0c8c26fe8426031f36a818d8f204c062e84954d5137f32da23c8d9a2011c4a823224d11403130c422100a802845e92aa4ca0c3c2aa2bd47f4001f351681107e521f346015b241612341d50f 0x6cb21c08968014c800a19520ea7a7b76ac3aa2cb17ba20a0cecb113923ab7ca9c37a9bc4dda43150b56f140a08845d4130a2a84a3168159e5e0aeaa22533d55c6c4f2374a1659d00cdc483a0025b00cd59d0a74ad105380cccc2abb8030dca6e136e9b44060e452091029a653c8db20f7d534d9864e65410762de008808a4c12 0x8e202049cb27aa90aac2b26a8eafc403f14b4cad22985c559a8bba161e992944c4c0f0a741e14ae135c92adca898980021bc544d5555157b2dfae712960c3a2791ba50caf26432d942c73426d6d3342c20343114e3706356c1a371bc5d465295c1094d49b05b281001089aa4ae2f833f21eb021c216400a72b1964da938a4f29) (l 0x40a6b94f236c83df06ae16942042412cfc36a50e8b02e74120f10c12841cea933a034871bc0442c28835324c6cd027b85851069e3bd48051d67e79e4069663543df9cb7997e0142ba9b20b9e2d4258daa04f6b521d5068e2e7cf21a40f7dac5082ca06a73aaaca67fc5ee046dcf52c97bc581582589849280522b50ad5292824 0x8c0871942a3844fd4a152914262c4ba99805209af0fd42a175b7aa2d068f33165e4b83595f755d90e870dc1b781b5986f58b06ce818e0a06c62cd64c56f15975131300a409c0201501afa2efdc930a4ca8665ac654dfaa26ac2a90b41b8093956ed1e9f17bb7c9bd4de2451512544551c5560061b94dc26dd035b0183b14824 0xcb0daab0a6900fe6d8144a0e1c3fa1f90186c903837342a0dfa61133ca0838de7a7837f2c4a095b17243296d6037b2c4e66aab281bb9387139313c3151150c4cb356f15be5168096c995de8bfa335517506e617d41058b2f55195988e0a9315bc50408dad076c148f1c13809c6f02073ab1ab19afaadfaa26ac2a90a34780543 0x1d580270eb074e2ad44e0108b54ad54d15d3074606fd3556e0d1ac52af028050f5073e24d426039b16295ef63d4aa1d2a55aaf82914e152e9a6aaf22b46af02b368e15671039740c0982ba0726503c9a5071e0c99814f383ad4ea563d65307162657608996dc22ca8f2b50a11ab2a283b4aa113ab4a710497aa6624394ce623 0x1602d873a9b4b2806e45d3b47a5aa7eafb98cb15ab70571420004230cab6a8100947040edcb8207662b1404d95ca9aaba68d60cfb4aaf0a825105ef8061bc03af4a5936a020ea52b157c14858ba69b2bcaad1ab4aaf0a8fe87e406097ddac6751983b145329f6089d47c439245d51f5569422283844e013ca14a0a296041055 0x4a865abcecdaab5847a36514f050c8d1e652c5eadc16050802108c72afaa840659404f297450010032118c55e54c80aa41a2615421740801108c52aeaa440459e0dd1654a009d56c96164f00cb4cd4af56e8572a56a0eed64a97425870fd6009871b4ca76a8055e731d62c56e0aea840048462157151201aa4c9e161b7407954 0x441a290742be06315b4ee088a8dc8df53f149b504a842e84b2585387c136a94b45579d16500b705854cb532963050802908c82b02aa4075211005041f4a0f0c6616a3868b15c0872af700497425870f96c6a55695717c933c1ba005261f4b3c1ba025c2432220d134b662a842e80427a2664b0c9526be1603bf340f580261c6d 0x40956f00f3cb7a5600f2c0639424c9e0cea9e2a9c2b742cd67a7c45291baae2a9184ceca15508a0098db6aaaa29703f14e1f6c87f28083c55ba4f43695c44041915d300409eaa11407506914e1f6a955e75894136b14cc532d63150803108c92b0aac4020429809a852111f2bda27a024fb5078e06d4cc16c4357b4164b3d1c2) (l 0x4864ce56b55af58d14201242330ac8ac902d7e21beae2a2e1230fe55595145451404358aaf39602906e2b349c45d33a834ca66ac66a263a32b2daabee51aa84500112dd402100821196563560814bd63ae0e89aa4651823868b4507be07b607ae07a67f3ca25508a00961c3eb6298402d6ab56a66ac64a10072119456255c82 0x318e55c56425e30b92ae6a690c9441953088482091c9048333a82ca4904c155208407028a41080604d4720ffc0928c41fd81151483f7020a2107e603d4320fbc0728461a504f35807ae03eb7583280f9c7c2b785ad13aaee01f19a17031ca1042caa099088cf56c880a99fe5229703f54ff501088ab1ebda0b659e8012e151a5 0x432050000524d79b8a5a290a820ba3d508264091ae590c804000937b61fc9adb0deaf3a56a09248da1c25248c4a2483844726134864420e29e40051f54b252f5400040f39ea59a25ad5e1009212870552a500824e2102c11b9e4a21106d42a540d5395038e02924b290a878a942884ab810a5201470b1d2b8c88545fa8406d07 0xdc42a8c986ae2020300b652465e30bba8041d544a04d2611090452191a1410cc7dac3045d4217906549951954596dc024479220a10ac3da084e54fe44549d642518bb80110000e5868a4324083ae3d20b86e291c6ad35c45551650846177cf555754220f6a0010e248ab81c74e42083e1a501463513c19d024721041b38e83a4 0x285387f6a1202c9e3fd00b2b1f8c6b62e5677228b9473d2452994b2e1fbb8a0a0001e41df0876509e5fcf84b9e142856c894e4bba2421759d49af579c92e21b2142a6de9ba805ce5309243a12434104727ea8c4220a486411288c108447c4512508907940c244a85a904881487289aa89a81441952350114125071579dc6410 0x87959fc724b984fc2338b8ceb538043226384652558806e03a42a504c9eaa1009d0ad72237c527eaa8cbd16c8cbedbaf64a2d95cf85ae4f6f33fc22996287f98ca4967922dc62113cd10a148ff089650965c3f088e3cac4c7f4854a24c3a44a1947176ad4675d156953cc221828570a34e9928c40a08472342088a588410fd3a 0xd22149d4028e3a20e41dd881048f6982114e15521946dd5d700abceb53e785c8a5281e509f0082482592ed5d2113a2ca294a55327f7a4ca614f1265b23132 0) z z z z z) z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 46 64 (BR.at allData 5 493) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 40 110 (BR.at allData 21 132) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 150 (BR.at allData 36 947) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 214 (BR.at allData 40 527) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 278 (BR.at allData 41 17) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 342 (BR.at allData 41 668) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 64 406 (BR.at allData 42 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 64 470 (BR.at allData 42 709) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 64 534 (BR.at allData 43 451) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 62 598 (BR.at allData 44 239) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 36 660 (BR.at allData 61 494) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 32 696 (BR.at allData 77 120) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 40 728 (BR.at allData 93 212) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 21 768 (BR.at allData 109 778) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 34 789 (BR.at allData 129 382) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c16_ok : checkRange allData 34 823 (BR.at allData 145 446) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 46 64 5 493 h c1_ok
  have h := step 40 110 21 132 h c2_ok
  have h := step 64 150 36 947 h c3_ok
  have h := step 64 214 40 527 h c4_ok
  have h := step 64 278 41 17 h c5_ok
  have h := step 64 342 41 668 h c6_ok
  have h := step 64 406 42 32 h c7_ok
  have h := step 64 470 42 709 h c8_ok
  have h := step 64 534 43 451 h c9_ok
  have h := step 62 598 44 239 h c10_ok
  have h := step 36 660 61 494 h c11_ok
  have h := step 32 696 77 120 h c12_ok
  have h := step 40 728 93 212 h c13_ok
  have h := step 21 768 109 778 h c14_ok
  have h := step 34 789 129 382 h c15_ok
  have h := step 34 823 145 446 h c16_ok
  have hlast := h 856 (by omega)
  have hzero : multiLits.get 9 856 = 0 := by decide +kernel
  rw [hzero] at hlast
  exact not_holds_empty (val g) hlast

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

end OMA.E107S95H2

open OMA.E107S95H2 in
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2]
  intro g hp hno5 _ hno6 hy0 hy1 hy2 hy3
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hanc : Anchors g := ⟨hy0.1, hy0.2, hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2, hy2.1, hy2.2, hy3.1, hy3.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc


end OMACombCase2


namespace OMACombCase3


/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H3.
The case split it closes is the reduction by skhakim.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S95H3

private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true ∧ g 4 7 10 = false ∧ g 6 9 11 = true

private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def maskL (a b : Nat) : Nat := ((1 <<< a) - 1) <<< (c3 b + c2 a)

private def maskRGo (b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc => maskRGo b c k (d + 1) (acc ||| pt (tri b c d))

private def maskR (b c : Nat) : Nat := maskRGo b c (15 - c) (c + 1) 0

private def maskL2Val : Nat → Nat
  | 2 => 0x1
  | 3 => 0xe
  | 4 => 0x3f0
  | 5 => 0xffc00
  | 6 => 0x7fff00000
  | 7 => 0xfffff800000000
  | 8 => 0xfffffff00000000000000
  | 9 => 0xfffffffff000000000000000000000
  | 10 => 0x1fffffffffff000000000000000000000000000000
  | 11 => 0xfffffffffffffe00000000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
  | 13 => 0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def maskR2Val : Nat → Nat
  | 0 => 0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
  | 1 => 0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
  | 2 => 0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
  | 3 => 0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
  | 4 => 0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
  | 5 => 0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
  | 6 => 0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
  | 7 => 0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
  | 8 => 0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
  | 9 => 0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
  | 10 => 0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem testBit_maskL_imp {a b j : Nat} (ha : a < b) (hb : b < 16)
    (hj : (maskL a b).testBit j = true) :
    ∃ x : P, x.val < a ∧ j = tri x.val a b := by
  unfold maskL at hj
  rw [Nat.testBit_shiftLeft] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hlt : j - (c3 b + c2 a) < a := by
    have h2 := hj.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact h2
  exact ⟨⟨j - (c3 b + c2 a), by omega⟩, hlt, by dsimp only; unfold tri; omega⟩

private theorem testBit_maskRGo_imp {b c j : Nat} :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) →
      (acc.testBit j = true → ∃ e : P, c < e.val ∧ j = tri b c e.val) →
      (maskRGo b c k d acc).testBit j = true →
      ∃ e : P, c < e.val ∧ j = tri b c e.val := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc hj; exact hacc hj
  | succ k ih =>
    intro d acc hd hle hacc hj
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega) _ hj
    intro h
    rw [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact hacc h
    · have := hle (by omega); exact ⟨⟨d, by omega⟩, hd, rfl⟩

private theorem testBit_maskR_imp {b c j : Nat} (hc : c < 16)
    (hj : (maskR b c).testBit j = true) :
    ∃ d : P, c < d.val ∧ j = tri b c d.val :=
  testBit_maskRGo_imp (15 - c) (c + 1) 0 (by omega) (by intro _; omega) (by simp) hj

private theorem mono5_forbid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h2 : val g (tri b c d) = true) :
    val g (tri c d e) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pb pc pd hbc hcd] at h2
  rw [val_tri g pc pd pe hcd hde]
  cases h3 : g pc pd pe; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_left {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h2 : val g (tri b c d) = true) (h3 : val g (tri c d e) = true) :
    val g (tri a b c) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pb pc pd hbc hcd] at h2; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pa pb pc hab hbc]
  cases h1 : g pa pb pc; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_mid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h3 : val g (tri c d e) = true) :
    val g (tri b c d) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pb pc pd hbc hcd]
  cases h2 : g pb pc pd; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private def m3Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos.testBit (tri b c d) then acc ||| maskR c d else acc
    m3Loop pos b c k (d + 1) acc'

private def m4Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos.testBit (tri x a b) then acc ||| maskL x a else acc
    m4Loop pos a b k (x + 1) acc'

private def m5Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos &&& maskR c d != 0 then acc ||| pt (tri b c d) else acc
    m5Loop pos b c k (d + 1) acc'

private def m6Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos &&& maskL x a != 0 then acc ||| pt (tri x a b) else acc
    m6Loop pos a b k (x + 1) acc'

private def mono5Mask (pos a b c : Nat) : Nat :=
  let mL := maskL a b
  let mR := maskR b c
  let lab := pos &&& mL
  let rbc := pos &&& mR
  let acc := if lab != 0 then mR else 0
  let acc := if rbc != 0 then acc ||| mL else acc
  let acc := if rbc != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc
  let acc := if lab != 0 then m4Loop pos a b a 0 acc else acc
  let acc := if pos &&& maskR2Val c != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc
  if pos &&& maskL2Val a != 0 then m6Loop pos a b (a - 1) 1 acc else acc

private theorem m3Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m3Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd16 : d < 16 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp hd16 hj
        exact mono5_forbid hm hab hbc hd hde e.isLt hv (hp _ hbit)
    · exact hacc j hj

private theorem m4Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m4Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hj
        exact mono5_forbid_left hm hyx hxa hab hbc hc (hp _ hbit) hv
    · exact hacc j hj

private theorem m5Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 15) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m5Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd15 : d < 15 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp (by omega) hmk
        exact mono5_forbid_mid hm hab hbc hd hde e.isLt hv (hp _ hpk)
    · exact hacc j hj

private theorem m6Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m6Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hmk
        exact mono5_forbid_mid hm hyx hxa hab hbc hc (hp _ hpk) hv
    · exact hacc j hj

private theorem mono5Mask_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ j, (mono5Mask pos a b c).testBit j = true → val g j = false := by
  unfold mono5Mask; dsimp only
  have h1 : ∀ j, (if (pos &&& maskL a b) != 0 then maskR b c else 0).testBit j = true → val g j = false := by
    intro j hj; split at hj
    · rename_i hne
      obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
      obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hmk
      obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hj
      exact mono5_forbid hm hxa hab hbc hcd d.isLt (hp _ hpk) hv
    · simp at hj
  have h2 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then acc ||| maskL a b else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hmk
        obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hj
        exact mono5_forbid_left hm hxa hab hbc hcd d.isLt hv (hp _ hpk)
    · exact hacc j hj
  have h3 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m3Loop_sound hm hp hab hbc hv (15 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h4 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL a b) != 0 then m4Loop pos a b a 0 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m4Loop_sound hm hp hab hbc hc hv a 0 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h5 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR2Val c) != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m5Loop_sound hm hp hab hbc hv (14 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h6 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL2Val a) != 0 then m6Loop pos a b (a - 1) 1 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m6Loop_sound hm hp hab hbc hc hv (a - 1) 1 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))

private def addLit (s : Clause) (v : Nat) (sign : Bool) : Option Clause :=
  if v < 560 then
    let b := pt v
    if sign then
      if s.2 &&& b != 0 then none
      else if s.1 &&& b != 0 then some s
      else
        let p' := s.1 ||| b
        let n' := s.2 ||| mono5Mask s.1 (triA v) (triB v) (triC v)
        if p' &&& n' != 0 then none else some (p', n')
    else
      if s.1 &&& b != 0 then none
      else some (s.1, s.2 ||| b)
  else some s

private theorem addLit_sound {g : Table} (hm : NoMono5 g) {s : Clause} {v : Nat} {sign : Bool}
    (hs : Extends (val g) s) (hv : val g v = sign) : OptOk (val g) (addLit s v sign) := by
  unfold addLit; dsimp only
  split
  · rename_i hlt
    cases sign
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.1 v h1; rw [hv] at this; exact Bool.noConfusion this
      · exact extends_or_neg hs hv
    · simp only [ite_true]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.2 v h1; rw [hv] at this; exact Bool.noConfusion this
      · split
        · exact hs
        · have hc := triCoord_valid ⟨v, hlt⟩
          have hv' : val g (tri (triA v) (triB v) (triC v)) = true := by rw [hc.2.2.2]; exact hv
          have hs1 := extends_or_pos hs hv
          have hs2 := extends_or_neg_mask hs1 (mono5Mask_sound hm hs.1 hc.1 hc.2.1 hc.2.2.1 hv')
          split
          · rename_i hne; exact extends_disjoint hs2 (bne_zero_iff hne)
          · exact hs2
  · exact hs

open T8 in
private def pktTabPacked : T8 := (l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def pktTabGet (idx : Nat) : Nat := (pktTabPacked.get 0 (idx >>> 5) >>> ((idx &&& 31) * 8)) &&& 0xFF

private def pktMaskOf (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private theorem pktTab_valid :
    ∀ m : Fin 16,
      (m.val = 0 ∨ m.val = 1 ∨ m.val = 3 ∨ m.val = 7 ∨ m.val = 15 ∨ m.val = 14 ∨ m.val = 12 ∨ m.val = 8) →
      ∀ p4 n4 : Fin 16,
        (m.val &&& p4.val = p4.val) → (((15 ^^^ m.val) &&& n4.val) = n4.val) →
        let r := pktTabGet (p4.val * 16 + n4.val)
        r ≠ 255 ∧ (m.val &&& (r &&& 15) = (r &&& 15)) ∧ (((15 ^^^ m.val) &&& (r >>> 4)) = (r >>> 4)) := by
  decide +kernel

private theorem pktTab_monotone :
    ∀ p4 n4 : Fin 16,
      let r := pktTabGet (p4.val * 16 + n4.val)
      r ≠ 255 → ((r &&& 15) &&& p4.val = p4.val) ∧ ((r >>> 4) &&& n4.val = n4.val) ∧ r >>> 4 < 16 := by
  decide +kernel

private theorem packet_mask_allowed {g : Table} (hp : Packet g) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    let m := pktMaskOf (g a b c) (g a b d) (g a c d) (g b c d)
    m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 14 ∨ m = 12 ∨ m = 8 := by
  have h := hp a b c d ab bc cd
  cases e0 : g a b c <;> cases e1 : g a b d <;> cases e2 : g a c d <;> cases e3 : g b c d <;> simp_all [pktMaskOf]

private def addBitIf (s : Clause) (mask bit i : Nat) (sign : Bool) : Option Clause :=
  if mask &&& bit != 0 then addLit s i sign else some s

private theorem addBitIf_sound {g : Table} (hm : NoMono5 g) {s : Clause} {mask bit i : Nat} {sign : Bool}
    (hs : Extends (val g) s) (himp : mask &&& bit ≠ 0 → val g i = sign) :
    OptOk (val g) (addBitIf s mask bit i sign) := by
  unfold addBitIf; split
  · rename_i hne; exact addLit_sound hm hs (himp (bne_zero_iff hne))
  · exact hs

private def applyPktQuad (s : Clause) (w : Nat) : Option Clause :=
  let a := (w >>> 12) &&& 15; let b := (w >>> 8) &&& 15
  let c := (w >>> 4) &&& 15; let d := w &&& 15
  if a < b ∧ b < c ∧ c < d then
    let i0 := tri a b c; let i1 := tri a b d; let i2 := tri a c d; let i3 := tri b c d
    let p4 := pktMaskOf (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
    let n4 := pktMaskOf (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
    let r := pktTabGet (p4 * 16 + n4)
    if r == 255 then none
    else
      let np := (r &&& 15) ^^^ p4
      let nn := (r >>> 4) ^^^ n4
      bindOpt (addBitIf s np 1 i0 true) fun s =>
      bindOpt (addBitIf s np 2 i1 true) fun s =>
      bindOpt (addBitIf s np 4 i2 true) fun s =>
      bindOpt (addBitIf s np 8 i3 true) fun s =>
      bindOpt (addBitIf s nn 1 i0 false) fun s =>
      bindOpt (addBitIf s nn 2 i1 false) fun s =>
      bindOpt (addBitIf s nn 4 i2 false) fun s =>
      addBitIf s nn 8 i3 false
  else some s

private theorem pktMask_agree {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = true) (h1 : q1 = true → b1 = true)
    (h2 : q2 = true → b2 = true) (h3 : q3 = true → b3 = true) :
    (pktMaskOf b0 b1 b2 b3 &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_agree_neg {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = false) (h1 : q1 = true → b1 = false)
    (h2 : q2 = true → b2 = false) (h3 : q3 = true → b3 = false) :
    ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_lt16 (b0 b1 b2 b3 : Bool) : pktMaskOf b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem mask_bit_imp :
    ∀ m x : Fin 16, m.val &&& x.val = x.val →
      (x.val &&& 1 ≠ 0 → m.val &&& 1 ≠ 0) ∧ (x.val &&& 2 ≠ 0 → m.val &&& 2 ≠ 0) ∧
      (x.val &&& 4 ≠ 0 → m.val &&& 4 ≠ 0) ∧ (x.val &&& 8 ≠ 0 → m.val &&& 8 ≠ 0) := by
  decide +kernel

private theorem pktMask_bits (b0 b1 b2 b3 : Bool) :
    ((pktMaskOf b0 b1 b2 b3 &&& 1 ≠ 0 → b0 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 2 ≠ 0 → b1 = true) ∧
     (pktMaskOf b0 b1 b2 b3 &&& 4 ≠ 0 → b2 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 8 ≠ 0 → b3 = true)) ∧
    (((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 1 ≠ 0 → b0 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 2 ≠ 0 → b1 = false) ∧
     ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 4 ≠ 0 → b2 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 8 ≠ 0 → b3 = false)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem xor_bit_imp {a b bit : Nat} (hsub : a &&& b = b) (h : (a ^^^ b) &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  intro h0
  have hb : b &&& bit = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm b bit, ← Nat.and_assoc, h0, Nat.zero_and]
  rw [Nat.and_xor_distrib_right, h0, hb] at h; exact h rfl

private theorem applyPktQuad_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    {s : Clause} (hs : Extends (val g) s) (w : Nat) : OptOk (val g) (applyPktQuad s w) := by
  unfold applyPktQuad; dsimp only
  split
  · rename_i hord
    let pa : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
    let pb : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
    let pc : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
    let pd : P := ⟨w &&& 15, and_15_lt _⟩
    have ab : pa < pb := hord.1; have bc : pb < pc := hord.2.1; have cd : pc < pd := hord.2.2
    have e0 := val_tri g pa pb pc ab bc
    have e1 := val_tri g pa pb pd ab (bc.trans cd)
    have e2 := val_tri g pa pc pd (ab.trans bc) cd
    have e3 := val_tri g pb pc pd bc cd
    let p4 := pktMaskOf (s.1.testBit (tri pa.val pb.val pc.val)) (s.1.testBit (tri pa.val pb.val pd.val))
        (s.1.testBit (tri pa.val pc.val pd.val)) (s.1.testBit (tri pb.val pc.val pd.val))
    let n4 := pktMaskOf (s.2.testBit (tri pa.val pb.val pc.val)) (s.2.testBit (tri pa.val pb.val pd.val))
        (s.2.testBit (tri pa.val pc.val pd.val)) (s.2.testBit (tri pb.val pc.val pd.val))
    let m := pktMaskOf (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
    have hmAllow := packet_mask_allowed hp ab bc cd
    have hmp : (m &&& p4) = p4 := pktMask_agree (fun h => e0 ▸ hs.1 _ h) (fun h => e1 ▸ hs.1 _ h) (fun h => e2 ▸ hs.1 _ h) (fun h => e3 ▸ hs.1 _ h)
    have hmn : ((15 ^^^ m) &&& n4) = n4 := pktMask_agree_neg (fun h => e0 ▸ hs.2 _ h) (fun h => e1 ▸ hs.2 _ h) (fun h => e2 ▸ hs.2 _ h) (fun h => e3 ▸ hs.2 _ h)
    have htv := pktTab_valid ⟨m, pktMask_lt16 _ _ _ _⟩ hmAllow ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ hmp hmn
    have htm := pktTab_monotone ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ htv.1
    have hpb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
    have hnb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
    have hmp2 := mask_bit_imp ⟨m, pktMask_lt16 _ _ _ _⟩ ⟨pktTabGet (p4 * 16 + n4) &&& 15, and_15_lt _⟩ htv.2.1
    have hmn16 : 15 ^^^ m < 16 := Nat.xor_lt_two_pow (n := 4) (by decide) (pktMask_lt16 _ _ _ _)
    have hmn2 := mask_bit_imp ⟨15 ^^^ m, hmn16⟩ ⟨pktTabGet (p4 * 16 + n4) >>> 4, htm.2.2⟩ htv.2.2
    split
    · rename_i h255; exact htv.1 (beq_iff_eq.mp h255)
    · refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hpb.1 (hmp2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hpb.2.1 (hmp2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hpb.2.2.1 (hmp2.2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e3.trans (hpb.2.2.2 (hmp2.2.2.2 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hnb.1 (hmn2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hnb.2.1 (hmn2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hnb.2.2.1 (hmn2.2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      exact addBitIf_sound hm hs fun h => e3.trans (hnb.2.2.2 (hmn2.2.2.2 (xor_bit_imp htm.2.1 h)))
  · exact hs

private def applyClause (s c : Clause) : Option (Option Clause) :=
  let r := rem c s
  if r.1 == 0 && r.2 == 0 then some none
  else if r.2 == 0 then
    let i := bitIndex10 r.1
    if r.1 == pt i then some (addLit s i true) else none
  else if r.1 == 0 then
    let i := bitIndex10 r.2
    if r.2 == pt i then some (addLit s i false) else none
  else none

private theorem applyClause_sound {g : Table} (hm : NoMono5 g) {s c : Clause}
    (hs : Extends (val g) s) (hc : Holds (val g) c) : AppOk (val g) (applyClause s c) := by
  have hr := rem_sound hc hs
  unfold applyClause; dsimp only
  generalize hrem : rem c s = r at hr ⊢
  rcases r with ⟨p', n'⟩; dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, h0.2] at hr; exact not_holds_empty _ hr
  · split
    · rename_i hn0; have hn0' : n' = 0 := beq_iff_eq.mp hn0
      split
      · rename_i hp; have hp' : p' = pt (bitIndex10 p') := beq_iff_eq.mp hp
        rw [hp', hn0'] at hr
        have ha := addLit_sound hm hs (pos_unit hr)
        cases hadd : addLit s (bitIndex10 p') true <;> rw [hadd] at ha <;> exact ha
      · trivial
    · split
      · rename_i hp0; have hp0' : p' = 0 := beq_iff_eq.mp hp0
        split
        · rename_i hn; have hn' : n' = pt (bitIndex10 n') := beq_iff_eq.mp hn
          rw [hp0', hn'] at hr
          have ha := addLit_sound hm hs (neg_unit hr)
          cases hadd : addLit s (bitIndex10 n') false <;> rw [hadd] at ha <;> exact ha
        · trivial
      · trivial

open T8 in
private def origPacked : T8 := (n (n (l 0x45cd0940acdef048deb98eac9d8f2a26c03adef571e9a54c785b04eb37a27345663ab2f401adef63f3af6afcbde41cd0498ecd9b8f29e6e4ca56b048de29273456006b37a8fa9dea3eb37834578a0d2b3795c7a6b571e1ae8ea9cd525e15a8ea9bd63ab66d8dac9b 0x932a26c12478aa3eaf795c8a6b81cc4940123ae868c91c37acde11626f21ca3788e915e23ca45885cc958013ade575e9a41237ad4a4e11a0a1238828491e3ca4788e61158013aef004de28013acd048deb23ca78b85cc9164ca79b8f2916d8fcdbe0d1e2f001238a 0x571ea6d2a346804d337813478a04de2b90713250d1e3355d8c6b0de337813adef0d226f03478ad0d1e2b001257a63eba6e7facde4a4dd19397845048debc3acdef868d1e01378af0d2b7bc3478ce8f291ac3478af004ab340123ef0d2b3bc03acde115e6f1071345 0xd1e2b9053412575e9ac01478a868c9e11938269fea37a7ea8cd83285e01247ae4f6ad58123abc0d162f12938564a4e11412acde0d1eb363da78c535e16d0714254a5215907135604eb3be3ca56b048eb340123ac0048f3402acde828c4900123af4e5e1184acdef 0x4d2b3d2c346b868c9222ca3784b0e9e1071245004d3361a325785cc91804acde004d229197834571e26c123cde04de2f24dc89b8f11e284578ac828515e1a43780d1e6f21ca34804d15e9afcebd8f691a41378ad63f7a6c4578ad8f291a62a34588a8d15c347abc 0x41c8d140123cf0048f3823adef08eb37a3feacd868c8dd297846868d5e04568ac4a51d591734268f1226c378acf0de2b36387456571e1a53c784b005e3341235678f295a412357a4e5e15801acef41c4c901238ac04e26f1afcdbe93295e414acde04d2b354dab79 0xd159c1247af5b5ea300378bc00de2b80378af5b9eb351978358728de55d7c6b8f2915e3dc89b0491eb0347ade93b626c1378ac4288d1c489bde82851e0378cefa3aa6f089bdef0d15af034567a115e2b81348af06b37bc1348ae8690d60134abc8e5d15813458a 0x464a1150634120049eba0a312781d04940137af4a5e15a2ca569868d15e173456004eb3e4ca5678fa9e318faebd464dc94013ace0d2b37c04adef87289e14c78694a8d15c01347a4b5e16d2937568f291e64ca56945cd49a0a413801226f15d8a6b93695ac014acd) (l 0xa3ea6f95d7c9b8768de41378cd4a4dd141457ae04915e8123def8b0d1e907145687288e01238ae8284de0479bce8f2926e4ec89d93695e44578af052b7bd2a3458051e6f207124683051e8023acd868d1603458af0d15eb0123ace0049eb02378cd828c4a1072314 0x4f378378ace464dd152c694b8fa9f358facde004eaf18fadbe576326e0a31474b1e16e3da47c4b11d6e3d47ac115e2f00138ad8f11e2e2ca89b0051ebc378ade8fa9e3507125682104d52a346993295ed4d8c5b8768da40189bc4204cde1983564f1e1661ca237 0xd15a2834579a004ab78012cde004ab3a3fcade00d33bd4dac560048f7d3c694b0049eb5192846464e11a0a213808de3395e7c9d4b0e9642acdef4b0e9a438cdef8feb37a0ca12341cd44a0a4358115ab361a35699fea3356e7a8d8a8d5a59facde67ab2f63dc47a 0x491a2a3ed89b8fb227607124582848dc1238af04d37bc134cdf04d22b03568ac05e2b3c178ace05e2b3414acef42851a23c479b04eaf7a3ba4564284d1e1a24784f6b11a0d147a05226f0134ace41c50981379bc049162a0c123a04eb37c023ace0d162ba2a3478 0xd2af23c456b00de2b003478a8f2959c1247ad4a8d11d3c684b00de2b506132404e3378134567465e0954d8c9b005f3791978364184d14017def579f5ae3da4578728d661da5698728da61da78c8728d60178cde8f295e50713260515eb61ca39b8b29e6c1378ce 0x4b5e52e3ca47b464dd593dab78004eb7d5e8cbd531e26e4dc78a0051eb44578cd004d37e4da89b828c9223da4798e915a1194725932966c0134ce535f1ac0178de468d0a1197826470e9e11a3478828c5211948268fa91f52d475b4651c99193856122737a0a1245 0x575e1ae4ca56857a35ae7fabde8fa91715fcebd9fea3397faebd41849162ca4564f5f1254d7c9b458d0940457cd971da6a1da2798f69e70347ace4b5a52c3569ac4f6ade58eab9da3b26f61c348a8b0de6d297845049e2be3da569575e5ad9faecd0de2bbe3ea79d 0x8b4de322da56904ab7bc02adef0deb7bd2d38698fea37a3da4784b529a52d3a690915af00123ad008f37a2e378c004abbd1927464148c500128ae8fe9f391927458328de10623144b0e1a52c4a6908de37a3ea8cd4b0e1e63fe8cd00d337a0ca348424dc4a3ca578) (l 0xe26f7a0a12498b2926d5e8c6d04d33be0a157804d22b61a33478284d2107342504de37834569a051eb3c147ace051eb360714565762da4123acf41c8d58012def8748dea7fa9de095a6b22dc37a8708de91928364f5a52d1623450049ebc23acef9371e6c4568af 0x4b0d52d5ecd6b008eb7d7fad9b81c48da0712359369e721da47b53631ad3c786904d2b790b264a04df37c137cde4244c921ca49b9faa6f1071346048f37c123cef4284d5d3d8b45048e2f10d45ac8f6a26d4dab56049eb353d8c7b4acdd1909374553631590c1a56 0x1159e812368a048d9ea1da46b465e11a1da479428491c1589bc42054dd0a14478f211a401acdf4144c912c385b87688e13e8d6b4184c961872364f1a16e1da68c8768e313c785b471e1a54d6c5b872891802367a4f5f16d3b7845005e2f21ca2364f5b16e1d735c 0x52bbd1c4a69936959e0a4257004d1e20a13478284d158fac9d12337be1ca5790052b78178ade1226f38178aef87295e23a45798660d140347ac00d15e905133481ccd1607134553a366e1da34893a9734034aef86611590913350115e290a14454284d161da359 0x4b229ad5c9a6b004d378017acd93f62fa4ed56b00537be1d47ac57a32743459bc0051eb11a3468115e3384abdef004d2b14dac8993695a4348cef8e915a519382593b22f60ca14752de1592c3a5b828c5e00178af005e2b80147ae0d1e3792d8a6b82905e24ea78d 0x515eb22ca56b8f215ad2c596b0d67378389cde868c9661ca4578b291ad19384583284e21ca45887209e4018cef8fa9e718faecd87291e03569ae004e2ba1ca27987291a61ca2478f6959e1ca4790deb3bc3458ad464dc923da4590d633bd2c586b86909621a4259 0x11ab37845acde0d15ebc3457ae0d15eb4248ace09159e82378bc08de2bc2378ae08de2b42378ac049159c0348ae00d22b002378a004def001278a004959c01247a004915e1a32694b1e56c1278ad4b1e52c0138af464dc98347acf868c8e23dc569004e2b02468ac 0x93295e23ea48a8fa122a2e348a8b2966e2c389b8b0de2e2c378a8a8d5e22a3378868915e1a237885c915a0a4378828d1e20a3378828915e0a214781cc4998fcd9b63ab26d2c3a9b4b0ea252a34784a5e0d91a23474688d1519782445c915917235645c8d1489cdef) (l 0x57a366e3da4588f2962d2d584b8fa96361ca258a3ea6f61ca25987689a12c684b04919e94c685b861c9192c485b87689214e8d6b8f692313d7c594b5a12e1ca268535a16c12567a861c9592d485b871c9214d7c5b8fa92368fe9cda3f277a5ca89b93b226e4ca78b 0xd22be2e378a4b0e9e62e379c4b1ea6e0a41274b4f1e63e478d8f91e280134ef93fab352d3a684b0e9a20741264b1e1ae4fd89b82844e208313553b35ae0a11344a0d158348cde460d1592a34565feb3793d7b450d16b7a1d72584b1612e3da58c8f691715fcdbe 0x57a71b5092314a3ea7394c78598f2966c237cef8f291a0123aef08df37801238f45c8d1a3f848a4b4f1a61a3378a3ea7363fe48a8b28da52c3a49536716d2c78694651d5a2e347a8b8de352c7a694b0e92107241500492292c389b424d0494d9b564b12a6d094712 0x8a60d580289bc81c85162da36982885196d7a9c8f291662a3567011e3363ca56808df37c04abef8f695e401578a8fe9f360a31454288d152c4a588ba9e753d794b8b28de62ca356575e1a40123574b0e1640128af83288e12d3c590df37bc289bce4f66d1a2ca39b 0x4b0d1aa3dc78a93715aa3ec4ad00d2b7a4ec79b8ff92b8034ace115a2ba2d347a0e277bc2389bc4608d598fce9b8ff6b3a3ed78c004f7be2d348a874d22a3fdade091e33423acdf4688d5c03acdf4b129a04568ad00d2b362d358a8fb52b13c794b8b69e722da379 0x48de8023acf008eaf002acef4688da61c347a4ace9655e7a9d8fb2af63ec47a8b711ea1c247a4b4e9655d7a9b00eb3be3dc48a8fb1e34034cdf4b4ede23fcbde00d2b3c0123bc4ace9e64ec79d8ff2afa3fc4ce009e2b0034def00d22b434cdef4b4e9e62a3568 0x8b715a4248acf579e9ae2ed37a004b37c248acd8bb5e315d7a6c4f1592e2da58c4f1612e2da358575f1a62ca45709233be2dc89b004deb00128ac095a6b80137ae0922bbc289bde09e33793d584b8b28d622ea58d4b5f1660ca1278b68da12d78598b28da13d684b 0) z z z z) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x2478015a01450157047a357889bd1378138a5bcd345638ac123a0137237a3789012a014a2457456834ac034a2456247a469b178a125778cd017a04560147567bbcef347978adbcde378c01340124256b135769be456b145778af4acd23578acd3acd0123013a5789234578ac569b347a234778aeacde69bd6bcd378a34783457 0x134a8ace13ac347c3abc248a89cd69bf69cd0127012634adacef037a2379238a015d568912370347268b068b345934681478348a356b38cf38ce38af016a17ac16ac347b9abd23ac235659bc48ac02470135045a0178037823672346459b45794689035769de023a57bd478c478904573678456934cd1347268989ac02342378 0x15ac57de5acd79ad89be58ce58be58cd234b9bce89ce89ad789c56ab568b567c4bcd457b345a245a1267123479ac6abe1245013812389bcd245b2589147a1278016702560156348c578a0578015813581345023701460136178c579b67bd134614ac145923cd01ac8abd056d03456bde04590479137a127a9bde578c146738ef 0x9abe469c789d14563acfbdef6acd34ce4ace3ace256725683adf027837ac8abe01250478128acdef14792479457813678cde246846782467234a567a038a467b69ac145a8bcd 0 0 0 0) z z z z z z z)

private def origWord (i : Nat) : Nat := (origPacked.get 6 (i >>> 5) >>> ((i &&& 31) * 26)) &&& 0x3FFFFFF
private def pktWord (i : Nat) : Nat := (pktPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 16)) &&& 0xFFFF

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def decodeOrig (w : Nat) : Clause :=
  let tag := w >>> 24
  let a := (w >>> 20) &&& 15; let b := (w >>> 16) &&& 15; let c := (w >>> 12) &&& 15
  let d := (w >>> 8) &&& 15; let e := (w >>> 4) &&& 15; let f := w &&& 15
  if tag == 0 then
    if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      (pt (tri a b c) ||| pt (tri b c d) ||| pt (tri c d e) ||| pt (tri d e f), 0)
    else tautClause
  else if tag == 1 then
    if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then
      (pt (tri a e f) ||| pt (tri e f b), pt (tri a c d) ||| pt (tri c d b))
    else tautClause
  else if tag == 2 then
    if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then
      (pt (tri a d e) ||| pt (tri d e f) ||| pt (tri e f b), pt (tri a c b))
    else tautClause
  else tautClause

private theorem decodeOrig_sound {g : Table} (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (w : Nat) : Holds (val g) (decodeOrig w) := by
  unfold decodeOrig; dsimp only
  let pa : P := ⟨(w >>> 20) &&& 15, and_15_lt _⟩
  let pb : P := ⟨(w >>> 16) &&& 15, and_15_lt _⟩
  let pc : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
  let pd : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
  let pe : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
  let pf : P := ⟨w &&& 15, and_15_lt _⟩
  split
  · split
    · rename_i hord; by_contra h
      have f1 : val g (tri pa.val pb.val pc.val) = false := by
        cases hv : val g (tri pa.val pb.val pc.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pb, pc], hv⟩⟩).elim
      have f2 : val g (tri pb.val pc.val pd.val) = false := by
        cases hv : val g (tri pb.val pc.val pd.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pb, pc, pd], hv⟩⟩).elim
      have f3 : val g (tri pc.val pd.val pe.val) = false := by
        cases hv : val g (tri pc.val pd.val pe.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pc, pd, pe], hv⟩⟩).elim
      have f4 : val g (tri pd.val pe.val pf.val) = false := by
        cases hv : val g (tri pd.val pe.val pf.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
      rw [val_tri g pa pb pc hord.1 hord.2.1] at f1
      rw [val_tri g pb pc pd hord.2.1 hord.2.2.1] at f2
      rw [val_tri g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
      rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
      exact hm6 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1, f2, f3, f4⟩
    · exact holds_taut _
  · split
    · split
      · rename_i hord; by_contra h
        have f1 : val g (tri pa.val pe.val pf.val) = false := by
          cases hv : val g (tri pa.val pe.val pf.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pe, pf], hv⟩⟩).elim
        have f2 : val g (tri pe.val pf.val pb.val) = false := by
          cases hv : val g (tri pe.val pf.val pb.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
        have t1 : val g (tri pa.val pc.val pd.val) = true := by
          cases hv : val g (tri pa.val pc.val pd.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pa, pc, pd], hv⟩⟩).elim
          · rfl
        have t2 : val g (tri pc.val pd.val pb.val) = true := by
          cases hv : val g (tri pc.val pd.val pb.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pc, pd, pb], hv⟩⟩).elim
          · rfl
        rw [val_tri g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
        rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
        rw [val_tri g pa pc pd hord.1 hord.2.1] at t1
        rw [val_tri g pc pd pb hord.2.1 hord.2.2.1] at t2
        exact hj44 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, t2, f1, f2⟩
      · exact holds_taut _
    · split
      · split
        · rename_i hord; by_contra h
          have f1 : val g (tri pa.val pd.val pe.val) = false := by
            cases hv : val g (tri pa.val pd.val pe.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pd, pe], hv⟩⟩).elim
          have f2 : val g (tri pd.val pe.val pf.val) = false := by
            cases hv : val g (tri pd.val pe.val pf.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
          have f3 : val g (tri pe.val pf.val pb.val) = false := by
            cases hv : val g (tri pe.val pf.val pb.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
          have t1 : val g (tri pa.val pc.val pb.val) = true := by
            cases hv : val g (tri pa.val pc.val pb.val)
            · exact (h ⟨_, Or.inr ⟨by simp [pa, pc, pb], hv⟩⟩).elim
            · rfl
          rw [val_tri g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
          rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
          rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
          rw [val_tri g pa pc pb hord.1 hord.2.1] at t1
          exact hj53 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, f1, f2, f3⟩
        · exact holds_taut _
      · exact holds_taut _

private def unpackClauseGo : Nat → Nat → Clause → Clause
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code == 0 then acc
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let s := (c &&& 1) == 1
      let acc' := if s then (acc.1 ||| pt v, acc.2) else (acc.1, acc.2 ||| pt v)
      unpackClauseGo fuel (code >>> 11) acc'

private def unpackClause (code : Nat) : Clause := unpackClauseGo 32 code (0, 0)

private theorem unpackClauseGo_mono {v : Nat → Bool} :
    ∀ f cd a, Holds v a → Holds v (unpackClauseGo f cd a) := by
  intro f; induction f with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro cd a ha; unfold unpackClauseGo; dsimp only; split
    · exact ha
    · apply ih; split
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩
        · exact ⟨j, Or.inr ⟨hj, hvv⟩⟩
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩

private def assumeNegGo : Nat → Nat → Clause → Option Clause
  | 0, _, s => some s
  | fuel + 1, code, s =>
    if code == 0 then some s
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      bindOpt (addLit s v (!sgn)) fun s' => assumeNegGo fuel (code >>> 11) s'

private theorem assumeNegGo_sound {g : Table} (hm : NoMono5 g) :
    ∀ fuel code acc s,
      Extends (val g) s → ¬ Holds (val g) (unpackClauseGo fuel code acc) →
      OptOk (val g) (assumeNegGo fuel code s) := by
  intro fuel; induction fuel with
  | zero => intro _ _ s hs _; exact hs
  | succ n ih =>
    intro code acc s hs hnh
    unfold assumeNegGo; dsimp only
    unfold unpackClauseGo at hnh; dsimp only at hnh
    split
    · exact hs
    · rename_i hne
      rw [if_neg hne] at hnh
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      have hneg : val g v = !sgn := by
        cases hv : val g v <;> cases hsgn : sgn
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_neg (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
        · rfl
        · rfl
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_pos (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
      exact bindOpt_sound (addLit_sound hm hs hneg) fun s' hs' => ih (code >>> 11) _ s' hs' hnh

private def initPktList : List Nat := [0x457a, 0x467a, 0x478a, 0x489a, 0x6789, 0x679b, 0x689b, 0x68ab, 0x789a, 0x89ab]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
  bindOpt (addLit s (tri 2 3 4) true) fun s =>
  bindOpt (addLit s (tri 11 12 13) true) fun s =>
  bindOpt (addLit s (tri 4 5 7) false) fun s =>
  bindOpt (addLit s (tri 8 10 11) true) fun s =>
  bindOpt (addLit s (tri 4 7 10) false) fun s =>
  bindOpt (addLit s (tri 6 9 11) true) fun s =>
  buildInit s initPktList

private def initState : Clause := rawInit.getD (0, 0)

private theorem buildInit_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) :
    ∀ qs s, Extends (val g) s → OptOk (val g) (buildInit s qs) := by
  intro qs; induction qs with
  | nil => intro s hs; exact hs
  | cons q qs ih =>
    intro s hs; unfold buildInit
    exact bindOpt_sound (applyPktQuad_sound hp hm hs q) fun s' hs' => ih s' hs'

private theorem initState_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) (ha : Anchors g) :
    Extends (val g) initState := by
  have hraw : OptOk (val g) rawInit := by
    unfold rawInit
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 2 3 4 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 11 12 13 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 7 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 9 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0x14a 0x1a4 0x212 0x296 0x68 0x6a 0x6c 0x6e) (l 0x70 0xe1 0xef 0x1b9 0x23c 0x138 0x148 0x132) (l 0x118 0x10e 0x191 0x1b3 0x23a 0x183 0x238 0x236) (l 0x9448af47ea1b 0x4018290a5 0x246998e1fa89160a1b 0x120630d2 0x5215d12223 0xf200e28d1a8462ea0d847a241f60f493c60 0x2d8a64023ed6b8a5 0x10040143c8dd0071460891a846) (l 0x8e89014ad6 0x408e0a4ba2be 0x108f80f2e8184750fa 0x204814611c130295aeafc7dc60 0x100509f2628d423a240263b046975 0x8e04cba2be 0x28c23969026afe3005b 0x509f1e41680c861) (l 0x51ad78c2145fd38f 0x28c23969026b5e3085b 0x4f8f214611cb48132e802831ad7 0x8028240f247c25c51a3508e09807a24 0xdca141cd026b0475abe 0x1051a240520953383646823db9ad6 0x8020f20f80882305771eaf96b8bd 0x4052071110bc) (l 0x16c5338f5af1847d8a5 0x468afd6b8e9 0x107907c44811d1a2bf 0x50472eae34d1829 0x1051b8f34604d0ead7 0x80200a0903c91f0970a41f112047 0xa30a2b5dc6234 0x20f209caf911023) (l 0x10040143c8dd23444828d5f046 0x827cdd225 0x1e428d1a2bf5ae3ec2300f 0x48a3468afd6b83b 0x90903c9120a2 0x10040144b4791ba44828c23234 0x20080287922414694c23a34 0x204814611c1300f46aafd6b829)) (n (l 0x10050481e48905184704c03d1aabf 0x408e8d55f029 0x80200a02c120791ba 0x4010050481e485512046 0x80200a02c12079224 0x12d66e50a11187c1a2b05ae859 0x8022255acdca140a3 0x40104fa25) (l 0x8907dabe0b6299008a5 0x20080284f8f3146af82fa35 0x24022241e628d5f05f46811812ad6 0x240200a02c890798f7146af91a046 0x80200a02c12051abe 0x24020fb146afd6ba3508c0942c975 0x1f6b5dc5a1b 0x1e61496b8516880ed0738f) (l 0x28d5fad708e5a40985b 0x828c0caa9 0x41fe04c318192dce2d0d050 0x1e6404292d71ba145a238f 0x3ed5fad7570e3c148a5 0x83ec51abf5ae8d007846 0x8289112be 0x9f1e6b5c0f9754022355cb8f) (l 0x480413e3cc512d74341191a975 0x1228823174 0x284f8f3144d116b8d257204c67b8f 0x20080280b048 0x24020491e62882309f 0x10040923cc51046 0x120105104713ce3d0b029 0x80200a0922884fb8f) (l 0x1004014124150a2 0x20e408c0801d174 0x144798a36b2b5dc7201 0x40a23ec808f31461483dbfa68811dc7ad7 0x20080280b0a3 0x401005016 0x4010050a2 0x80200a) (l 0x8020a2 0x120100781102628c7d846 0x10518521e611dc7849 0x44340646f050 0x802c5184711a8d56b975 0x402204cb70190c6e2d0d050 0x1004 0x113111ab5dc7a2257e0a852813) (l 0x429409345 0x4048ba05a 0x411c2b21c5a85d06e042 0x20248706f05a 0x428c23ad771e15852858024415c60fb 0x8058475aee3c2b21c5a816cba042 0x428c058475aee3d5f848 0x22622356bb8f444afc24813) (l 0x202416908a1c 0x4b5dc7aa80eeafc0905a 0x85180b08eb5dc7abf0b628230344 0x2c2db45 0x38f0b71850d0a5 0x214602c23ad771e8583babf 0x2262b5dc7a2257c18d5e813 0x10c757c1582c21c)) (n (l 0x8798a301611d6bb8f 0x29318c226c69aa12083a017845 0x2d7449185ba05b10a41452a1d 0x402c23c610b641475056550e20ba042 0xd8c216c7505855010d4f8d3 0xb5ae89230b740b621482a1d 0x5146b59c7813 0x12d60244150885a) (l 0x25ace3c0905a 0x2c2da25 0x2ea16c5301b5aee3dc60a5 0x5197514ce3cfe2b9 0x2c2d8a6036b5d5f0a5 0x145182605206da222457c8047db89 0x43cc5180b 0xab5d0b0a50b08446d857) (l 0x500f1d4294218fa 0x10a30144156b84771e8582dabf 0x4140051055ae8902380f71c16c428a5 0x21e628d6b847 0x285271e858268fb57e0ecaec1141d181c4b44 0x10a31a63a01d95d08a83817b45 0x21e628d6bb8f 0x2c611f6d655429f) (l 0x55ac16c7d8a5 0x5014b582d8a5 0x20a4b5852047 0x10a35ace3c2d8810b2094baabf 0x21460296b38f 0x8798a3 0x4002 0xc1380f) (l 0xc2c80f 0xc2181b 0xc5084d 0x142d813 0x1442813 0x1451851 0x14be851 0x2c52857) (l 0x4f048 0x8806 0x14006 0x2d006 0x1c51853 0x16c52811 0x89442811 0x21408b45) (l 0x5104e 0x28c27a25 0x28c27b45 0x28c27bfb 0x68036 0x7f055 0x7808 0x14008) (l 0x1e008 0x2d008 0xaf008 0x2451853 0x11c07827 0x49c07827 0x2602f 0x4a02e)) (n (l 0x6602e 0x5004c 0x51050 0x2b025 0x2f025 0x68038 0x52056 0x69040) (l 0x5305e 0x15f0ca 0x13021 0x14021 0x14027 0x23028 0xb4028 0x1e03b) (l 0x2c053 0x2d053 0x5205a 0x6e05a 0x75084 0xce0bc 0x10e104 0x51052) (l 0x89451853 0x28d54853 0x28da2853 0x28dfd853 0x28cc9853 0x11c13929 0x2c027 0x30027) (l 0x81027 0x6803a 0x52058 0x81059 0x90059 0x97103 0x20db9a25 0x4d042) (l 0x69042 0x53060 0x66894 0x1ad0cc 0x11c14929 0x2d029 0x31029 0x3105b) (l 0x53829 0x88c14927 0xa553927 0xa5a1927 0xa5fc927 0x82029 0x8942d8a5 0x16c52aa9) (l 0x16c52b45 0x16c52bfb 0x16c52993 0x16cd18dd 0x8205b 0x9105b 0xda85b 0x16d6ba23)) (n (l 0x16db9a23 0x16dc5aa7 0x75885 0x82085 0x6d8a2 0x910a3 0x980a3 0x28d6ba25) (l 0x28db9a25 0x28e14a25 0x28dc5aa9 0x10d1ad 0x69046 0x1128a7 0x1548a7 0x6f8dc) (l 0xd18df 0xc097e 0x7688f 0xb5dc7a1f 0xa30d0 0xa30d0 0xb98d0 0x15f0d0) (l 0x1ad0d0 0x2080d0 0xb5dc7a21 0x758dc 0x3ad5fb8d 0x15aa30 0x1c7230 0xc0974) (l 0xf89ee 0x6989a 0xba89a 0xba8d2 0xcf8d2 0x15f0d2 0x1ad0d2 0x2080d2) (l 0xba91a 0x768de 0x11919f 0x11920d 0x15ba32 0x1c7232 0x222232 0x15e192) (l 0x1ac192 0x169200 0x1b7200 0x1c3284 0x15f1a2 0x1ad1a2 0x16a210 0x1c4294) (l 0x160136 0x15f293 0x15f2b9 0x1c62be 0x2212be 0x1ad355 0x22e35a 0x15ca34)) (n (l 0x1c7234 0x222234 0x108201 0x112a22 0x154aa6 0x1a2b42 0x1fdbf8 0x113a24) (l 0x155aa8 0x16aad2 0xe3e30ad5 0x1b8b6e 0x1bab5a 0x1c7375 0x1c738d 0x23038e) (l 0x826023 0x82603f 0x1028023 0x2012852 0x2029041 0x10407058 0x482d02f 0x3c4f0bb) (l 0x20128fc 0x202b8fc 0x488209f 0x2d043 0x28067835 0x2801d8d1 0x34c218a0 0x41030927) (l 0x4109a88b 0x25482137 0x33482147 0x820a1 0x8d4b79cc 0x3f10d0e7 0x3f10d199 0x288148c7) (l 0x2886883d 0x28869845 0x290238d3 0x2910019d 0x2990019f 0x8889319f 0x8916b2bf 0x891b935b) (l 0x891b9389 0xaa1c535b 0xd6dc72d2 0xd1208c5a 0x104569444 0x104630386 0xc1784e 0x2c2b8f4) (l 0x8c7a127 0x15c058f8 0x28c278f8 0x2942a8f8 0x28c278fe 0x11c1284c 0x1400783b 0x14023825)) (n (l 0x28c288f6 0x94938f6 0x164078fa 0x1347d0a1 0x94938fa 0x2942b8fa 0x14823827 0x28c7e053) (l 0x9c938fc 0x164528fc 0x1847e0a7 0x165119c4 0x894509c4 0x284c99c4 0x739c4 0x860cf8c3) (l 0x860d18d9 0x10c0e7 0x20da2ae4 0x41053863 0x28d129cc 0x749cc 0x868149ef 0x16d0d17f) (l 0x8685e99d 0x28d0d193 0x68d0d0db 0x10d0e9 0xafd640e9 0x215a2b18 0x215a2b3a 0x8050e0a7) (l 0x871088df 0x87052993 0x8706e9a3 0x10e0eb 0x29554aca 0x3adadb66 0x10f0ed 0x1bab44) (l 0xd115fb8d 0xd11c7ad5 0xafdb738d 0xfe9adc5d 0xfea30b89 0x1185c4c24 0xb5622c56 0x43cd6b847) (l 0x889533442eb18061126 0x10a243434c1497571e85807c60 0x879ad7 0x10f3 0x428d6bb8f08e8055fa1a 0x428d6bb8f08eafc3ba16 0x851ad771e11d5fa1a 0x2146b5dc7847) (l 0x428d6bb8f 0x16bb8e402875100a7 0x898b8e1a65d02285a 0x823127 0x851ad7 0x851b8f 0x2 0x146b5dc78470b4804ba8fb)) (n (l 0x8895408d2ea4107f2b9 0x28d6bb8f0b45d63021d 0x2d771e06c31a1d 0xa35aee3c2385a 0x16bb8f4382955f21b 0xa35aee3c23975 0x8e3a8ba05f1f83e0218d3 0x51ad771e11e30201) (l 0x988472e834c080e8 0x262b5dc78470b63a8ba0d3 0x13171e11c2d8d28c08010d0a5 0x146b5dc7847 0x28d6bb8f4345d6300a5 0x51ad771e868bac60 0xa35aee3d0d461 0x988464345d16a009) (l 0xa35aee3d0d201 0x51b8f08c868ba009 0x146b5dc7a1a 0x28d6bb8f 0x28dc7359402b447e809 0x4610aed6d4f80b 0x514a1680d861 0x1318c2868ba04700a18c5285a) (l 0x466800130a4 0x51c611d05d0698610be0ec9087c 0x28d6ba1a 0xa35ae8745285b 0x28d6b975 0x2e80143085a 0x51ad708e8042d8a5 0xa35ae11c04a01) (l 0x146b5c23809 0x28d6b847 0x51ad7 0xa300a2940921a 0xb5804847136d6d0d85a40287482a24 0x14601452a1a 0xa301211cbab5b 0x2d66b4e250ea24) (l 0xa301211cbab89 0xd69c4460 0x5ac014ba05a 0x28c04847 0x14602630224 0x51809 0x51847 0x2da018863f5b98a5) (l 0xa3 0x50 0x52 0xdb 0x58 0x5a 0xdd 0x60) (l 0x120 0xf 0x62 0x122 0x56 0xdf 0x12e 0xa7)))
open T8 in private def ml1 : T8 := (n (n (l 0x5e 0x9 0xed 0x82 0x28 0x15e 0xc7 0xd1) (l 0x26 0x146 0x173 0x2be 0x35a 0x410 0x234 0x23c60) (l 0x47 0xd2 0x24 0x45 0x20 0x230224 0x460 0x2b8) (l 0x112175 0x11238f 0x224 0x222 0x2d7 0x1be 0x42 0x227) z z z z) z z z z z z z)

open T8 in private def multiLits : T8 := n ml0 ml1 z z z z z z

private structure BR where
  wi : Nat
  cur : Nat
  rem : Nat

private def BR.at (t : T8) (wi bit : Nat) : BR := ⟨wi, t.get 9 wi >>> bit, 1024 - bit⟩

private def BR.read (t : T8) (br : BR) (w : Nat) : Nat × BR :=
  if w ≤ br.rem then
    (br.cur &&& ((1 <<< w) - 1), ⟨br.wi, br.cur >>> w, br.rem - w⟩)
  else
    let got := br.rem; let need := w - got; let wi' := br.wi + 1
    let nw := t.get 9 wi'
    (br.cur ||| ((nw &&& ((1 <<< need) - 1)) <<< got), ⟨wi', nw >>> need, 1024 - need⟩)

private def readOrigIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (512 + x, br)
    else let (x, br) := br.read t 13; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (d0, br) := br.read t 1
  if d0 == 0 then br.read t 6
  else
    let (d1, br) := br.read t 1
    if d1 == 0 then let (x, br) := br.read t 10; (64 + x, br)
    else let (x, br) := br.read t 12; (1088 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (p0, br) := br.read t 1
  if p0 == 0 then br.read t 6
  else
    let (p1, br) := br.read t 1
    if p1 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 10; (192 + x, br)

private def runProof (t : T8) (ci : Nat) : Nat → Clause → BR → Option BR
  | 0, _, _ => none
  | fuel + 1, s, br =>
    let (b0, br) := br.read t 1
    if b0 == 0 then
      let (r, br) := readOrigIdx t br
      match applyClause s (decodeOrig (origWord r)) with
      | none => none
      | some none => some br
      | some (some s') => runProof t ci fuel s' br
    else
      let (b1, br) := br.read t 1
      if b1 == 0 then
        let (delta, br) := readDelta t br
        if delta < ci then
          match applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => none
          | some none => some br
          | some (some s') => runProof t ci fuel s' br
        else none
      else
        let (b2, br) := br.read t 1
        if b2 == 0 then
          let (r, br) := readPktIdx t br
          match applyPktQuad s (pktWord r) with
          | none => some br
          | some s' => runProof t ci fuel s' br
        else
          let (code, br) := br.read t 11
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          let subRes := match addLit s v (!sgn) with
            | none => some br
            | some sSub => runProof t ci fuel sSub br
          match subRes with
          | none => none
          | some br' =>
            match addLit s v sgn with
            | none => some br'
            | some s' => runProof t ci fuel s' br'

private theorem runProof_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) :
    ∀ fuel s br br', Extends (val g) s → runProof t ci fuel s br = some br' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro s br br' hs hrun
    unfold runProof at hrun
    generalize hr0 : br.read t 1 = p0 at hrun; rcases p0 with ⟨b0, br0⟩; dsimp only at hrun
    split at hrun
    · generalize hri : readOrigIdx t br0 = pi at hrun; rcases pi with ⟨r, br1⟩; dsimp only at hrun
      have ha := applyClause_sound hm hs (decodeOrig_sound hm6 hj44 hj53 (origWord r))
      cases hcl : applyClause s (decodeOrig (origWord r)) with
      | none => rw [hcl] at hrun; cases hrun
      | some o =>
        rw [hcl] at ha hrun
        cases o with | none => exact ha | some s' => exact ih s' br1 br' ha hrun
    · generalize hr1 : br0.read t 1 = p1 at hrun; rcases p1 with ⟨b1, br1⟩; dsimp only at hrun
      split at hrun
      · generalize hrd : readDelta t br1 = pd at hrun; rcases pd with ⟨delta, br2⟩; dsimp only at hrun
        split at hrun
        · rename_i hlt
          have ha := applyClause_sound hm hs (hprev (ci - 1 - delta) (by omega))
          cases hcl : applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => rw [hcl] at hrun; cases hrun
          | some o =>
            rw [hcl] at ha hrun
            cases o with | none => exact ha | some s' => exact ih s' br2 br' ha hrun
        · cases hrun
      · generalize hr2 : br1.read t 1 = p2 at hrun; rcases p2 with ⟨b2, br2⟩; dsimp only at hrun
        split at hrun
        · generalize hrp : readPktIdx t br2 = pp at hrun; rcases pp with ⟨r, br3⟩; dsimp only at hrun
          have hq := applyPktQuad_sound hp hm hs (pktWord r)
          cases hpq : applyPktQuad s (pktWord r) with
          | none => rw [hpq] at hq; exact hq
          | some s' => rw [hpq] at hq hrun; exact ih s' br3 br' hq hrun
        · generalize hrc : br2.read t 11 = pc at hrun; rcases pc with ⟨code, br3⟩; dsimp only at hrun
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          have hv : val g v = sgn := by
            by_contra hne
            have hflip : val g v = !sgn := by cases hv0 : val g v <;> cases hs0 : sgn <;> simp_all
            have hadd := addLit_sound hm hs hflip
            cases ha : addLit s v (!sgn) with
            | none => rw [ha] at hadd; exact hadd
            | some sSub =>
              rw [ha] at hadd hrun; dsimp only at hrun
              cases hsr : runProof t ci n sSub br3 with
              | none => rw [hsr] at hrun; cases hrun
              | some br4 => exact ih sSub br3 br4 hadd hsr
          cases hsr : (match addLit s v (!sgn) with | none => some br3 | some sSub => runProof t ci n sSub br3) with
          | none => rw [hsr] at hrun; cases hrun
          | some br4 =>
            rw [hsr] at hrun; dsimp only at hrun
            have hadd2 := addLit_sound hm hs hv
            cases ha2 : addLit s v sgn with
            | none => rw [ha2] at hadd2; exact hadd2
            | some s' => rw [ha2] at hadd2 hrun; exact ih s' br4 br' hadd2 hrun

private def checkOne (t : T8) (ci : Nat) (br : BR) : Option BR :=
  match assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => some br
  | some s => runProof t ci 5000 s br

private theorem checkOne_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j)))
    {br br' : BR} (hok : checkOne t ci br = some br') :
    Holds (val g) (unpackClause (multiLits.get 9 ci)) := by
  by_contra hnh
  have hass := assumeNegGo_sound hm 32 (multiLits.get 9 ci) (0, 0) initState (initState_sound hp hm ha) hnh
  unfold checkOne at hok
  cases h : assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => rw [h] at hass; exact hass
  | some s =>
    rw [h] at hass hok
    exact runProof_sound hp hm hm6 hj44 hj53 t ci hprev 5000 s br br' hass hok

private def checkRange (t : T8) : Nat → Nat → BR → Bool
  | 0, _, _ => true
  | k + 1, ci, br =>
    match checkOne t ci br with
    | none => false
    | some br' => checkRange t k (ci + 1) br'

private theorem checkRange_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) :
    ∀ k ci br,
      (∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) →
      checkRange t k ci br = true →
      ∀ j < ci + k, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
  intro k; induction k with
  | zero => intro ci _ hprev _ j hj; exact hprev j (by omega)
  | succ k ih =>
    intro ci br hprev hok
    unfold checkRange at hok
    cases hc : checkOne t ci br with
    | none => rw [hc] at hok; exact Bool.noConfusion hok
    | some br' =>
      rw [hc] at hok
      have hci := checkOne_sound hp hm hm6 hj44 hj53 ha t ci hprev hc
      have hnext : ∀ j < ci + 1, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
        intro j hj; by_cases hje : j < ci
        · exact hprev j hje
        · have : j = ci := by omega
          subst j; exact hci
      intro j hj; exact ih (ci + 1) br' hnext hok j (by omega)

open T8 in private def ad0 : T8 := (n (n (l 0x20c0f017011a8605111730c10007118880816302e164160210b00d00b80200004c2402105a204b106908e07010c03579cae0140416107804810c3800082809a04902290000608224c2401e8380240e5040040240cc1e1a016001b01699580b89d0f30d81605657c2a806a2a01178842307f0a6015d785f8898200a80020819c 0x100318817008b04c1817001821c34510c306a2102f06c2ce275da4860996a1123000a00240704f96818417848cba278b380d70b1c310d5e72e00307803824e1408c419b18100105b0d40ac0d8173533586a0b42748ab351661820860a2000097090a61461b05e4204116505a004000b44096404211c1e821abce0903011838c 0x80014c06311b83618a0241190a10e158050010942183502b0361500096a1f32b0690f3378867b86ca0724124944aa285b2464008003d4e6304fc232ce1e090248a10140041a90e1082c61106001120a31420101a80d2638110601910c5ee6e030040009580080318c03281845c022c131b0c50125a44eb05d1b005902a8da214 0x70048440608649ab5aa5866490b1701181745109192cb788b1005b86400180c24d8833801010a0488a18c0fc081485980628ca22ff3902b0020003324c9803e83606609112460be22452b0b91109603c85a4759c48881b02e5b40751c08cbb603e19a42c147ed304bc10038ad60d06606919641c601611038800da4401204300 0x630102d04a06492ca01045fe1980639ac5c2468979148055de02e8900c3772ec14c350b9c24478d011c5d4ba173050f28cea3a4e833c078f13982d1025901096b02a300288d592492510e009b87e2e02388c430cc101064ac02f00b651350c038980d0c32081122f96611a100348664a1400480e0c213e5c82f171003120481 0x4306a0ac04e8a857c15803172c031a3db2e12a8a16c90106a7318758480990704f8c22e4178b89296498b11204842c2e0512c8b89080c10c9356b54b0cc2306811dcc1259000210500406206446911865c049c266319340e8302f604a800107418e6b577b0831ccc20cfe1228a80918a008bd11405e04682306819ce6493b07f 0x42e222e252a1805e2130d1304001cc6113af59d43a139678730d05057e16c200040140bc168a9a9418806032128e0ed433446840042c5c342f1194a860179868982000d621603ac22fa08b801861248b8158611c8c7734080098d5ef24c3ad197479c1a0462920be5922a6036c8dc0080008cb38502310e1e6560142c402128 0x5a447210ad23402806078173e2e02300bc00726898060d15ef079510a90b860b0a505094275282741040b45cd22084130151527316a788cb241dcc7289000af78460d13239601a32f3130d4304131c4c18ba5c20130c8202432598583a874272cf0e61a0a0afc0500406234817801163168a9a940301909416c431c1b3446840) (l 0x8478d002328d1c5f88c0a426ac2d4921a85f40b122009021abce2f22e34c7cbc4c3208110c8b8a89c4062f5926290eb465cb30b001068118e662c1329b79511e92d675282741040b45cd2208439864791c838c020c0181e11196443a8b3c341495f80a0080c46902f0022940c84a0b6218e0ef8234200b1aa61b05e420411650 0x1986410030416950e43192cc721605e4542381b01605c3a9713a0820e629c200b9a441303561503803c8204f10204c3498012211c5397f2320f580dedc78f026bc028900c36761028a182000cd310dc3089c121183430c821a4098150421201604189c1cc0251dd4ba1731a25e4520157780ba24064ddc29801bb06a02e4b9a9 0x681aa11c13022238244538010ac20433879d8c0b886780818dd34491a3063660600a020378018485009f1840702f0a827ad73120481706080c008441ac8238621de7718e44218a0c146c9cb4998206c31583cc080b02e1c00082034c1a1045403602a03c130752f2741041cc53840173488356150381a4433c2f4098d0819a62 0x6270600c61d133268418e6a931005008001008470c22a84480600a74601986416f1e06e98c0010091383187420c735485830e6180585f09c224018610131cd4e0947880818cec00433011193f8018206b82400802c5100a00843c0d5614870c703440f0b46102d086108526624f1ae010058560f30b82202006683251c1736b0 0x9052c04228620c60060ac148fc058a20937cd24338786c03941c20510d0280e49416c20aac3080424ac7456c183028c07b11b8d92cc2c784d20509e6288e81401416556184021282d8862f810058d5344cb9704001844e11834467c001c4d3b8c50f58a643754178631206c91402c020256f1e063982802061062064550a980 0x8900c014e8c0318061905bc781a6600032d8152233e016a84e09a00818c3a008bc98c713a0ca3138418e6770120780cc3299934000020630e801af2629c4e8328c4e10639847100600a0100021da270013f24980c0e962c8f0500c202c021398661104b54270a9003268113804a020007262118dd30e83004e62609907418e6 0xce03022098e719f67099dc0481e048423a6c8496232109679104554d72131608889c086813f9000b0082664d0001460204e0c61d0835604980c04c67d982639884b20082b1e115b64270c800409c18c3a106d8158126030131cc8ad28478280612730cc4041fac701f22c1870f002c71bf1a6308c81ea8f949878a92c8e18455 0xd023f0eda0ac992f238cfb384c825c05600c48e58c482aa118c135304ff63010af7e546b8363a20b0f21714a1358580202205441006c47014d48854f28060570ad02000452593051428213d64013909a8f209884b521894828040c908a128024f009281601012b78c630e8000a3138e37b60c0c023a63015847c4cc9a1064989) (l 0x24d3318dd30184d03a0c0138099075575163988472018cfb384c92010282c62d2061f94ce58439250460680a0a90082b35304fda20a002a802a0d86880040db832c5a9cb30b04f23a6280a001163088140482838b040a04542af06c02c16538ded1648005a9d1304001b709205565161138b094a135f06db32e36815d48c6800 0xc6b83601601071bdd2e1000a1f06b53c8844c634dc02279205564d6516db32e368918d001a007e31cbf0c62430a200596217e99758249c0601812b40a00a0200c5b02b024d330184d060026418be87320975f86217f1965fa601568940300bcb302c0ca009fb741754e72505c4140140404a1398c45b40b052000a371bc02008 0x94cc881bd4902ab2f851689e701b95758da86c435a1a90060d0694940f20d095a48618028040d8c120603b81e128498c90780fff45033a058021c6fcd833203d4a2004001c9b7c74ca3018998c651c4e1312bcd0d307c3783b02d332506616f18e759781b46056c98064a050050190080006558f00a087040081916058ac0a24 0x31c1c9343f9507145a203cf0b10ccb9faccc03381f88a052c6c02c3ffc180a6af7a88619272daed2c72ecafc32eb02bec2c3605c1b8df0b30b0b57825cc562e130cb8de2134c1a0f1e118a40ada364c62382a8c12d11a85a186230860e01420381e0371be346b10b403c5401302a0d8c000010318a306d8dc1b448cce9919a6d 0x7203dcd3c027b2b30ba0a7c998d2371bcbc4c46e61006059e468c2a31703d21e568089971ce5640a71d0483800508c094004283e4023856360e0304830748dc6f8598585abdc3090a00380f0ad027ccf824250086000487258c0ee8123451804476501b0c1d51a0710e10332e7c040100583a28bdf3c0e68b42e7716cd65b188 0x3500c4c2efae131b961a5c2cc4a3262907238023d384234c39c7301160c7e024161a5054690288331d00241e39c7082901a0faa2f768b190280522991800a8c020190381f048030d18e618360d680300f80c0fe31c1f1064bcb1a87a1ca5d5e884f0b30337205d0c025803929120338d083f1c60304a83da008d42d101824021 0x11cb014c120b02304223f831cac7482a0a2214198390061069d22141986b043f99f0147c1c066020080a42cb265501303841846412d586000e0040401020ad0518210c8eb3540d42053944b007252355e841f8e30720c12a3a820ea40484c1d210087f47b07e4850a24a81986b0020e0331f89d22f70491808a8c0100405207 0x208119700b0e00e0bcc232cc4a065a5c64c52227602d4121af0be3ac2312cc7203535c25803845a1200c12a3a83ceb44185008a52d0894030022603c1300880802009c0b3b80903c3a4769ac1d8214198030885998cc208e47c1f0d8c1c06607083147c0810821d45ee02086442a13bc32296cb188dcb0d2e16625193148711c) (l 0x6adfb4814c954530a32512380087c020d56b95a00c02610c24d05400081cc44701f0e20c09252811e6b88805e01ac438bdcba23c4800015ef24512092a615845c00040d08b3662d43581a36469cd19a608f4490022c6c19642390887cc0212477891995950108ee1c84c03d046ad892f0ba0243e0301a841a46070023e0f800c 0x96163b44d504ea98e6413880c1849b44d2da84ca9904c2030ee1c84c0d11b10b97f0e3308ddd60d47289e1664bc4c8a1252240da03f1c60304a8ea008f70cd2b106e58659ad5e19697022f128c9846291f24ba7984b2150f21e203c1a0261e0070148618204c016a97c499b00f81bc4585700a1600ccd24c02b54c0050fa06 0xa10c098712402107c1f001800103109061678603718d632002040198e98e4db8030f64d41905900204024cd0998330a20a08c1501f07c051f070f4082d967b26a0c82c8010204a824cd0998330a20e1e8164141182a061709846e5508304f6c1468443e6010923bcd5931108144b12ca145027009193e83e0f027903870ad006 0x112cde0122743d41303d0033907214e82a26009802a92010828f88706000207380026ec0d06e06809834c502602990180283c37408c798697b90543c878852a0783404c1081c936012522c987726e0280481e022340641084cc724d896909864040a6af7b8de6f16af30c429104001d269937007c5b08f11c0a6291cb8de0c02 0x48cc360b70966c8078320500f9e01163de81038387a1270141e48c1501f119f4dec386552766b46cdd81568540080205106324caa47607200c151a50a26905a854a50b9c19028002330dad426916e06631070b70d838413bd0b97939e9bd8658103808021011f0d1966298fc03828fa5c0b00d0524462c1ac2589d01e0a02a 0xc28608051f058702f31480d1a39c84473c20ae53c0f40bc2b5450e093108f806fc278562150510040101906e00204074f340e40c003002099045b8011080a086959a461f01c42418058ef116a0647c00c459916094cb2422c730b1f5e4b8960070161c014ef371bfd37b016052034a8ee368c4321588010d21a2686f8998698a 0xe08609048ed38a2e002001e20ab1c2d839d8d605414401031ae08d0ed1b3030050b845cf96e81a52d916a9b39b80903c144041688634ccec3781286180de320530d8af7898140b10100f9f29a866f11300c2074d059adf9c30b2402332f2acb140f3800bc2783e27a0c6d30adc541609bac362bc49812a8a002057a2592900eb 0x4fc2fd72053051ac89f0000eaec211a0000051b4c0181611612c00001298f005805400081884299380026ec0d069834a5f2e389a0e2cf6666094d0090bd4d9834b152f4450391c401e06c1902802314cdad1300dd00941f3df23e0a4c025e20305da0205d20694b94b838c0642f87b1ee0e4208f418d333b0de04a24c278f101) (l 0x1a183128002ca920c451739c0e47b861adcf33e687a284504e60c19c80595a8184b42e7e72030529828d644f8008003abe5812016530129828c387281eb70fdea3c00784f0439c8af3ef00913a1ea0981e87110c0020631a66519d86f0d333ac4a0a49c80378f9e090895444d0002601a6423068d1da598220e49399f4055680 0x43280153a56a60a359029b8601329306b81f24f03d89a0720180c84b1ee740325050e780a0020a78a1909d03e460fa018e82873c050010526329807a0c540b7cf0128ab1342c62974cdc60c028060b9f1284968306804072b30d6871301b0500a4040898f9e31378a1806495abea3b8da33883408ee3cd2845043d1cc1836a00 0xb9b9641082d0823876b960b227c2c408c23c0d32caa348e706f10010641a2c108460fe150299b566ea3711b6a0a02000c0300d900359b49d2e83a0f62ed3b4cd946c235d1ac8d546a21cc7324b2ccb32cd4350f5ae321a681a6a5f66da1b66743491a2b381a080acf819e8522547506723351988cb521f48081d122305d60a04 0x60963dc3d8390f547a27b0970f347923c51e0a6c1de8ee476a428762288100020703ad0002f89337200c5486109c1d48e949e0e85280bc430758f91701ce8186a03991ca8e44b40e347123851009509a1c370fb2faace04e57d16096998c6e9947cd619ac621887b19a59a5987c9649927c56b97c1701ef5b3812b37d4e66f21 0x996a29abc63528c4547657245ee03a964b91bc580df200520b0e05e6142852a1d15801fee37fa44a57a07bf808a09be840142a518038a93ab5999cc4c8a5cc840b93ca68aa0890340a23e724020021962049015b807e09040128c3fd1fc8fd4d403603c1311137c3545988f06a1f8a5c6043ed1f48f947c28b87bab00810f641 0x4ae1ba2c001d7bacae72454a256e88aa24fd14489a019512488a44174c075cf2486ad03000ea592e4665a86428512d50f429abc63528c85c8037850f0a1c8a00450d544392318bdd0c54524275c6c8b000752457ac144a0baf543b9d40121400887842d5fca20032a14893f42574c42120ea4c1e0c89ac03020c8da084a82ae4 0xcdc6f1455b2052810a8c2844ce6478991aa50af4641289c5c82428c4af18daa15abe840d42d5180510b143a0e8a5029a8a410c540a008b213b6768151d93b06e8f0b9b82d6340b3500a3081257687816ac5f53cb3295f4204a270602e411d461578c6c511822a9fffd1902a390ad43a0e6a4fa812a393e80129e445d75c90d16 0x29aaa822a48b1c246bba634c609c7a448da5fc8c7dadab723804a944a5a2fa5a42bb22409f347d23ca8a1b4be5634046024e8ea31bcdacf22a890c0a018471236bc25011a4d60b02a83c02a1f0064579f124a32a20f16d409528945afb8168a022f5022bea80d29dc048500521e0023029e5996af172004608ca037904161c0b) (l 0x2432f43c1c09a61934550852ed402082bd58c59a61138d07538d47853ed5a33dd50651a94533d96130397523d58c59c6cd029fc4da4b8534d05500a4e9ea7e588c4990b5f70151db3b076816b54009118f03eac0254952a1e1d3e2d54f1801ca870b17b890a5aa816a51a810a052808a010bd57209c7d030a8263aa9e5942a66 0x67d609a0a483cc022e28d8a29a0463557bc00dabae3d281c4154f755454d81cca3a2adc14bd294802a0ebf1c66857fd68167d609a0a483cc222e2a0463515d55ef9787c2a640f9194a1041e3d2a460706653dd4375070070e20e2a0ca83ac668568167d609a0a483cc222e2a0463557bc4e52e7cfff1c14700e2a562899f17be 0x875ae4693d4f2487501bd520d2d18d084ebf1818007641ba78b7964cf276a8feb49ea44a025fc9229487501bc62ce31c0392abde070825009a62134950952f14027ba9303007e29f6b9906d62c008e12a8aaa1f12b41079f0b191e952a4070cacfc71994f753600e1621ba9cca991ed4e2690387eaa0ca0e2a00a83ac6685681 0x4c11e8da9320175988184c86baa600f81028eca97a0b1c2291d1c07029a973e2d29ffe3a285ca9d040fd8a5c8695b0fd258a809b1d5468fe4ea4d65301422f0c9a641435693c8a6018b34c7271a18a452c85321f0a96a4b130601ecb8742141e542d4622c2bbc059444005b01942f5db0b47cc4323d2471c385cf3d0ba41a527 0xf714c2f5008245c0eea718a1e699450f52181502612020940e540ee300d4f352014e053d14f6534c928728041e5e0d18f8f4000be15a965904ea9818008f8a472cd42c9c1025466019e102854a7c29ac3c8f2a74a904a4228263fa8240a57cc9210c72898aa0830a40b8daa918140705cfbe5f783e54b20263fa824f9504c7f5 0xb643c1804d81107419eb0158b8470b65a2c0e78490ac692520f00e23be2b7e9c24dd343e9b24d5268933499205bc02532541854b0fd60da80db1f7c7452cd4915608d6a57081719029c5ee28078538c52c02402958ac9721f4859fc0b5e8911a70a43a8fea02ec93f241422c94c81f16c044a43a9c6a612d2470508bc74528cf 0x2007c5089e213d5017c878260601741104d89e2088cc0d3560b4443580838731de1f2092b917be6619101452cfff2e7ce32dd4275255442fb0cc5b8a5803819f097006cf1914029da32ffc6274822008a0ea8faa91a580383807b51d94532d54935688daa11b0d24081690018710202838a094e5246962259884d8113c452870 0x8305d9802fa8a806ff09ac06d472842930708e8f300f2a888fb750d585424e80401b0a7e2dc544580f2a011f94d7518abce46288aa0d283818540e110a0950518c501010bd1210bb21229c28c90f8420d353796a380be4027e06350889fa01ffca024a60d164f9450f9080b2209f25c5c221a6b29687c435808387c824c021be) (l 0x200fc0ac24802ab42a9681c590898af15d09b0880e804943257e8a525c5ca250714ac5a091ca20a82641687cda7a549418a910318fc1747a0521022a092864a011d8082800a062fe4842ec1d12b14746d24c000a19281ea04a990368722a70f38016147822a732838a2c10c71c040a908a0987aa4156be725700e114a1904a8c 0x9bca180744ac5391b4535008a1b2850e2f2bb088c240ad83ead0b9d4a01431c320708e58bdc12292214131c908a6182b38950608cf31e907408000fc0c539d54c404eff341873abf832d408d896e0b7a0c7f003ec1cf00169a0fae2eac26026e2922a5908fc49857d87e0a206781aa421765a403417c9b6a48283ca0708c5390 0x480a2aac955401b9aea57aaa89e67a60091d82a69e34b112cc4534a501b2828a9c3d61ffe872d380f04c0405e091088f901794301d4a08afa03181aac24015249451f051436502d410500d552413f9085d8173435455340c0a827f3c74110051436502d78287a9b0a58296c09fec205ed4f4640e55f5009ab4606a9d0a70a805 0x523da7a41f5098451e646ccccc42b08d1500fc7ac4b7c8bc890886a47872a3a2762ae8683582c0adfd3c709c4011582f123eb90ca380875988f2a45aec732d9886a571a172a14fff29d4ec52a540229938a4528264fa824e3d9f60450e95b603d39c8bf981db03779952b8cb9c40141f5888d016049a819b119c9e526d40269f 0x7810d48751c0442940a4ea844f2f180ba78ff0880e85890e5e1ca8ec66be8fb84454da52c96e379e09167914f0818bec27a2c2960466799057d2bc8155045d5d4dbf962a7029d4a2023671813dce22b8b23219490cb890855a1740540a040b0963a136072afd11152c96e223aab6a7a2e75000c505555a4450c8270a88acaa80 0x528175291a995203d50c807a82ea0c29143209c03c50088ca5708951c0452e85533314220910a25560bc5a1080281732a99dea8159d0807f81d28ec968027acc8da52c94475a60090215800b2a0e963c2c887a4269622598808169e00aa3eb9c4a5020003f1d8212ac69387ac660d9e4773a103f676a9ffe542954be144569c0 0x4900a3e57070122a2985cb08fea7ff81c275490504ca552605cf8ec0614841e6bb0025128e5421fa822b5208a190f88b6a0436b62aa0b5a00150b7f81531735a91903b17de034ad199ca7429caadd6027ad281e5a4d04ef5f385ba80587ca01578092b141c52c55c2e07715d553108676245a942a314c8ec379672720122008a 0x96ce21daf6582e3011d9e2afb03e2e434046a282836bb7152f11010aae28dc188fa0d9aa6a84040114ad5f99431704027964ab7a009d530e95fe54400501148819400fe023a592cec99c6a20caa2ea027ae841d40a04cb0961cafc8221417f802299400fd741f409540c4040395f815aa57295ea0caadc8c61602d168204a9c) (l 0x3a6c14e6c3dfccf504d4de50014fff00fc8e524ccef08bc4404eabaa810898a41153e54583660500352a54ac50a15744ee19245a86aa1d290ea67ad6691d87f501c045e6800c096a0a6c13db5ae002973ff1251493518b66c2310e55aa8520764a62f0e4344f750c0c95cd6843454759d442555c905de01ac387f3c885008b2a 0x507144553dd402c460ac2b57f47e436d7f01883dd50250417f30515136925d5933b14a05289402504ff47e47f0873f0188fa1f702353180fa8687f0873ec29ce0828fae49028544da4ec52814a2500949d582b06fcf25013c220933d41351006f29c60028f4a1a1f855437013aaf0893f2d542f5160bba7d8bb20f97c00f4a16 0xe07851e01178f2a4a289ca413cc12e94614132794935135473fd0185ff0310475a900caff0fe8c1260530094d7f8153067f5fd2fc872f5cc15d9e8bef17d4123b46782809ffb15e5a42858105f2980a76aca62329eea20002c025aa84ea7d2976a2e2952a55aaa7fc17c4bda1e5fd45585e921c5e1fb1795690a14be53014ed 0x8189472ab108c608861d052a593a28b29f6a0ba826a280ce1c601f82fb15d4a952900600a1863af938a0994ca55a95ca4303957cc2a5a494800850e15dc124713c5352355f2c0a55cff80b6c444e003958641108630a9de076a297cd844152c60248c1a0ed45214a858ad67c468e0e6a719ffe0132844a9a2a91862b61b24fa8 0x594a35275413cc94cae278aea542844e31c8045273554195338722984f314900a1984ca7f34701221ab249914c82ab8c7a639246ec6a489c2d5ff9571f8318834389e490b142f53f94ba50d14024e28264ba9e6210b3cb21138e02e602b51514b2044a2311054444082fd60008862d74451f45941a50a948a17aabc0e2d8a50 0x65482650ce08026d4c2537550252f54c352f14c15309bcaa9c6403f191402293cc72716513268560fea31a85ea63aaf0069447520b444c50656530d0bc0fe50bd7f32a54b052794ea5147c4c50d9604044fff0b94d2798c5acf008843405cb518c4a7e018d841e06282aa57a922b4306250b94c67dc1295923b0295095434124 0xb93aa09acd10112b590115275422000ae204551094a25205eb0126b61894a063a064dab89e27a8faa163a3eb17b864835d0c9f5330010ed482538e728f282422443e43328263c80594222f466110c06b60ced9741a286ab290016b30d15fad0a5d0c9c500860a642af01394495aa1010340c46592a5f182fc37aecaa70fc1350 0x46841f0880ca99414c2ada24d0ae0d6848b5f00ca8443dd401490074f00556470b1c242d804549c5e4c358008375445c86560098481a047e0365615437540cf852ad4af52a5422032be33e633e8e576792c6e81b3a81cd888a0901949853c832abd02233899b5d9669235837b5e80ca844441590005da0af79eea03fb845b0a7)) (n (l 0xacf86b780fe3d0495001078ad5276b459d117021488514980a163824222110148752e7c2b529148282a9c7610ed49c51bd4c22728deb0d60eeeb02d43f00161d4ac53e94b156a53509a74d325f00dab4a824f089102b21f2a03f826a010155f316d79435ae1638a41e53301138c3d504d248608aa1b2be62d2978a57ab446913 0x9866090162a3138cb65147ca4156a1da960ad98e4a1eaa064910052a97ca5da806d35a3ec072ad8254ffd2650da35e83558bdc00546b48b5e8be01f51014cc068a90a968ba19f2a33ad1844944051c143c518d511704c023d03c52c54b052d141e5088651ae415600a5201216c02ca50ab5aa7435881edaf8075422048500d5 0xc02156d11bcec99981d85daa46a5b2e867da8d2a572973e016cd568389f96c9020b40152f48b328be024042ac99981d85daa46a5b2e867da946a34a826a3d0cc0cca122970a862b20a3d0b352c9451f0f94a288b95cb17f978a5fa824401c6532dc6a0038bed0261c4ad8f301550494105cccc40e833011aa16a630863628225 0xd75091cb1be4dea357e000b8a69a96aa0b28c43f510142a04ca8869ac000b96b60048e2ec4070a172b78ab604c4e151015505950c70095ea81b71edda105468534a22e090884c0091201605a2886a2ca96ea6aab1aa5900820b3f0e43748e071c947616ca7da8d2adca388dc2be839fb6e80251887d1b64d07a35b6a952f5e95 0x458ad106c82caac001100682652255fa7582291170305152a95821c4af1048c562416c864d219148843259a8441271048bcab11483ae2f2aa4121908924a75308e9e4c2885bf40129c452b99c453d19c4426c29b4a49201cad518845944625ea8a4ca510a30bd1109a6a19b4c22f18042271a844e350495ca11048045c54994 0x42997cab3e956e4271d38c8b07c418542c52287808f514d4a41c2a0600a0bea014884462a92e7db851994f26950b8416540b2632b14492412c148804695888241fd9441b704805ba6601755c54e222801e20638dee1a3c8e1208d4035d089588baa801a4b54044292a5ca55ad26b01821c6a1924ae4e2397c965c3451c14ae1c 0x492d9309859416402e2f80aa8200c80949567d1d148802b532b3f1cead5f72cab6e311d04397810a53ae1030e4501d39e9ce477a924a0140944c21168c65520baba513215ca478439aaac00ca530c8fd0e157317b872d459e47ab94872f0b14a40c40150eca3c29901715f006422d653725264a21041c4ff5705ba9a6a29ba6 0x52396ac043b0c9fe2ba0d0a052255458529072a9cea106d49790c6751cc4492f75d2b800a55825bd50cbc52231a4b0552e9290f803253823946a56f14020d2c24728908b8542697593aa8655751140ee8e9aae8e923dbc2c519948a122a49a8148f20aca520e3539578677c03034ab76a910c82462690654f281548a532d100b) (l 0x1df40938d7008842a1900b8ceb17b06843bc9c22984fc920170fd4870251a5520194dd30301f59484425f7752907713b680c404202d1f44c9d8ac908925e116d12d6b826235907d40239b08c4b9f01d5661209769304124ba8040c405a7653b087d 0 0 0 0 0 0 0) z z z z z z) z z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 53 64 (BR.at allData 6 96) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 64 117 (BR.at allData 21 779) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 181 (BR.at allData 34 289) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 245 (BR.at allData 34 709) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 309 (BR.at allData 35 197) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 373 (BR.at allData 35 813) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 38 437 (BR.at allData 40 724) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 64 475 (BR.at allData 58 821) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 6 539 (BR.at allData 72 62) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 53 64 6 96 h c1_ok
  have h := step 64 117 21 779 h c2_ok
  have h := step 64 181 34 289 h c3_ok
  have h := step 64 245 34 709 h c4_ok
  have h := step 64 309 35 197 h c5_ok
  have h := step 64 373 35 813 h c6_ok
  have h := step 38 437 40 724 h c7_ok
  have h := step 64 475 58 821 h c8_ok
  have h := step 6 539 72 62 h c9_ok
  have hlast := h 544 (by omega)
  have hzero : multiLits.get 9 544 = 0 := by decide +kernel
  rw [hzero] at hlast
  exact not_holds_empty (val g) hlast

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

end OMA.E107S95H3

open OMA.E107S95H3 in
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H3]
  intro g hp hno5 _ hno6 hy0 hy1 hy2 hy3
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hanc : Anchors g := ⟨hy0.1, hy0.2, hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2, hy2.1, hy2.2, hy3.1, hy3.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc


end OMACombCase3


namespace OMACombCase4


/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.
The case split it closes is the reduction by skhakim.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S95H4

private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true ∧ g 4 7 10 = false ∧ g 6 9 11 = false

private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def maskL (a b : Nat) : Nat := ((1 <<< a) - 1) <<< (c3 b + c2 a)

private def maskRGo (b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc => maskRGo b c k (d + 1) (acc ||| pt (tri b c d))

private def maskR (b c : Nat) : Nat := maskRGo b c (15 - c) (c + 1) 0

private def maskL2Val : Nat → Nat
  | 2 => 0x1
  | 3 => 0xe
  | 4 => 0x3f0
  | 5 => 0xffc00
  | 6 => 0x7fff00000
  | 7 => 0xfffff800000000
  | 8 => 0xfffffff00000000000000
  | 9 => 0xfffffffff000000000000000000000
  | 10 => 0x1fffffffffff000000000000000000000000000000
  | 11 => 0xfffffffffffffe00000000000000000000000000000000000000000
  | 12 => 0x3ffffffffffffffff0000000000000000000000000000000000000000000000000000000
  | 13 => 0xfffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x7ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0xffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def maskR2Val : Nat → Nat
  | 0 => 0x400200200401008081042258004004008020101020844b0010020080404082112c008020101020844b004020204108960101020844b01020844b020844b04225844b12cb7
  | 1 => 0x8004004008020101020844a00080080100402020410894002004010080810422500100402020410894008040408211280202041089402041089404108940844a089425148
  | 2 => 0x100080080100402020410890001001002008040408211200040080201010208448002008040408211200100808104224004040821120040821120082112010890112048200
  | 3 => 0x200100100200804040821100002002004010080810422000080100402020410880004010080810422000201010208440008081042200081042200104220021100220080000
  | 4 => 0x400200200401008081042000004004008020101020840000100200804040821000008020101020840000402020410800010102084000102084000208400042000400000000
  | 5 => 0x800400400802010102080000008008010040202041000000200401008081040000010040202041000000804040820000020204100000204100000410000080000000000000
  | 6 => 0x1000800801004020204000000010010020080404080000000400802010102000000020080404080000001008081000000040408000000408000000800000000000000000000
  | 7 => 0x2001001002008040400000000020020040100808000000000801004020200000000040100808000000002010100000000080800000000800000000000000000000000000000
  | 8 => 0x4002002004010080000000000040040080201000000000001002008040000000000080201000000000004020000000000100000000000000000000000000000000000000000
  | 9 => 0x8004004008020000000000000080080100400000000000002004010000000000000100400000000000008000000000000000000000000000000000000000000000000000000
  | 10 => 0x10008008010000000000000000100100200000000000000004008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x20010010000000000000000000200200000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x40020000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private theorem testBit_maskL_imp {a b j : Nat} (ha : a < b) (hb : b < 16)
    (hj : (maskL a b).testBit j = true) :
    ∃ x : P, x.val < a ∧ j = tri x.val a b := by
  unfold maskL at hj
  rw [Nat.testBit_shiftLeft] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have hlt : j - (c3 b + c2 a) < a := by
    have h2 := hj.2
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact h2
  exact ⟨⟨j - (c3 b + c2 a), by omega⟩, hlt, by dsimp only; unfold tri; omega⟩

private theorem testBit_maskRGo_imp {b c j : Nat} :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) →
      (acc.testBit j = true → ∃ e : P, c < e.val ∧ j = tri b c e.val) →
      (maskRGo b c k d acc).testBit j = true →
      ∃ e : P, c < e.val ∧ j = tri b c e.val := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc hj; exact hacc hj
  | succ k ih =>
    intro d acc hd hle hacc hj
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega) _ hj
    intro h
    rw [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact hacc h
    · have := hle (by omega); exact ⟨⟨d, by omega⟩, hd, rfl⟩

private theorem testBit_maskR_imp {b c j : Nat} (hc : c < 16)
    (hj : (maskR b c).testBit j = true) :
    ∃ d : P, c < d.val ∧ j = tri b c d.val :=
  testBit_maskRGo_imp (15 - c) (c + 1) 0 (by omega) (by intro _; omega) (by simp) hj

private theorem mono5_forbid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h2 : val g (tri b c d) = true) :
    val g (tri c d e) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pb pc pd hbc hcd] at h2
  rw [val_tri g pc pd pe hcd hde]
  cases h3 : g pc pd pe; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_left {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h2 : val g (tri b c d) = true) (h3 : val g (tri c d e) = true) :
    val g (tri a b c) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pb pc pd hbc hcd] at h2; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pa pb pc hab hbc]
  cases h1 : g pa pb pc; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private theorem mono5_forbid_mid {g : Table} (hm : NoMono5 g)
    {a b c d e : Nat} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e < 16)
    (h1 : val g (tri a b c) = true) (h3 : val g (tri c d e) = true) :
    val g (tri b c d) = false := by
  let pa : P := ⟨a, by omega⟩; let pb : P := ⟨b, by omega⟩; let pc : P := ⟨c, by omega⟩
  let pd : P := ⟨d, by omega⟩; let pe : P := ⟨e, he⟩
  rw [val_tri g pa pb pc hab hbc] at h1; rw [val_tri g pc pd pe hcd hde] at h3
  rw [val_tri g pb pc pd hbc hcd]
  cases h2 : g pb pc pd; · rfl
  · exact (hm pa pb pc pd pe hab hbc hcd hde ⟨h1, h2, h3⟩).elim

private def m3Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos.testBit (tri b c d) then acc ||| maskR c d else acc
    m3Loop pos b c k (d + 1) acc'

private def m4Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos.testBit (tri x a b) then acc ||| maskL x a else acc
    m4Loop pos a b k (x + 1) acc'

private def m5Loop (pos b c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, d, acc =>
    let acc' := if pos &&& maskR c d != 0 then acc ||| pt (tri b c d) else acc
    m5Loop pos b c k (d + 1) acc'

private def m6Loop (pos a b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let acc' := if pos &&& maskL x a != 0 then acc ||| pt (tri x a b) else acc
    m6Loop pos a b k (x + 1) acc'

private def mono5Mask (pos a b c : Nat) : Nat :=
  let mL := maskL a b
  let mR := maskR b c
  let lab := pos &&& mL
  let rbc := pos &&& mR
  let acc := if lab != 0 then mR else 0
  let acc := if rbc != 0 then acc ||| mL else acc
  let acc := if rbc != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc
  let acc := if lab != 0 then m4Loop pos a b a 0 acc else acc
  let acc := if pos &&& maskR2Val c != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc
  if pos &&& maskL2Val a != 0 then m6Loop pos a b (a - 1) 1 acc else acc

private theorem m3Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 16) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m3Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd16 : d < 16 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp hd16 hj
        exact mono5_forbid hm hab hbc hd hde e.isLt hv (hp _ hbit)
    · exact hacc j hj

private theorem m4Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m4Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hj
        exact mono5_forbid_left hm hyx hxa hab hbc hc (hp _ hbit) hv
    · exact hacc j hj

private theorem m5Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c)
    (hv : val g (tri a b c) = true) :
    ∀ k d acc, c < d → (k > 0 → d + k ≤ 15) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m5Loop pos b c k d acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ _ hacc; exact hacc
  | succ k ih =>
    intro d acc hd hle hacc
    have hd15 : d < 15 := by have := hle (by omega); omega
    apply ih (d + 1) _ (by omega) (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨e, hde, rfl⟩ := testBit_maskR_imp (by omega) hmk
        exact mono5_forbid_mid hm hab hbc hd hde e.isLt hv (hp _ hpk)
    · exact hacc j hj

private theorem m6Loop_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ k x acc, (k > 0 → x + k ≤ a) → (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (m6Loop pos a b k x acc).testBit j = true → val g j = false := by
  intro k; induction k with
  | zero => intro _ _ _ hacc; exact hacc
  | succ k ih =>
    intro x acc hle hacc
    have hxa : x < a := by have := hle (by omega); omega
    apply ih (x + 1) _ (by intro _; have := hle (by omega); omega)
    intro j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · rw [testBit_pt, decide_eq_true_eq] at hj; subst j
        obtain ⟨idx, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨y, hyx, rfl⟩ := testBit_maskL_imp hxa (by omega) hmk
        exact mono5_forbid_mid hm hyx hxa hab hbc hc (hp _ hpk) hv
    · exact hacc j hj

private theorem mono5Mask_sound {g : Table} (hm : NoMono5 g) {pos : Nat}
    (hp : ∀ i, pos.testBit i = true → val g i = true)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 16)
    (hv : val g (tri a b c) = true) :
    ∀ j, (mono5Mask pos a b c).testBit j = true → val g j = false := by
  unfold mono5Mask; dsimp only
  have h1 : ∀ j, (if (pos &&& maskL a b) != 0 then maskR b c else 0).testBit j = true → val g j = false := by
    intro j hj; split at hj
    · rename_i hne
      obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
      obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hmk
      obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hj
      exact mono5_forbid hm hxa hab hbc hcd d.isLt (hp _ hpk) hv
    · simp at hj
  have h2 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then acc ||| maskL a b else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · rename_i hne
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · obtain ⟨k, hpk, hmk⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        obtain ⟨d, hcd, rfl⟩ := testBit_maskR_imp hc hmk
        obtain ⟨x, hxa, rfl⟩ := testBit_maskL_imp hab (by omega) hj
        exact mono5_forbid_left hm hxa hab hbc hcd d.isLt hv (hp _ hpk)
    · exact hacc j hj
  have h3 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR b c) != 0 then m3Loop pos b c (15 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m3Loop_sound hm hp hab hbc hv (15 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h4 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL a b) != 0 then m4Loop pos a b a 0 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m4Loop_sound hm hp hab hbc hc hv a 0 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h5 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskR2Val c) != 0 then m5Loop pos b c (14 - c) (c + 1) acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m5Loop_sound hm hp hab hbc hv (14 - c) (c + 1) acc (by omega) (by intro _; omega) hacc j hj
    · exact hacc j hj
  have h6 : ∀ acc, (∀ j, acc.testBit j = true → val g j = false) →
      ∀ j, (if (pos &&& maskL2Val a) != 0 then m6Loop pos a b (a - 1) 1 acc else acc).testBit j = true → val g j = false := by
    intro acc hacc j hj; split at hj
    · exact m6Loop_sound hm hp hab hbc hc hv (a - 1) 1 acc (by intro _; omega) hacc j hj
    · exact hacc j hj
  exact h6 _ (h5 _ (h4 _ (h3 _ (h2 _ h1))))

private def addLit (s : Clause) (v : Nat) (sign : Bool) : Option Clause :=
  if v < 560 then
    let b := pt v
    if sign then
      if s.2 &&& b != 0 then none
      else if s.1 &&& b != 0 then some s
      else
        let p' := s.1 ||| b
        let n' := s.2 ||| mono5Mask s.1 (triA v) (triB v) (triC v)
        if p' &&& n' != 0 then none else some (p', n')
    else
      if s.1 &&& b != 0 then none
      else some (s.1, s.2 ||| b)
  else some s

private theorem addLit_sound {g : Table} (hm : NoMono5 g) {s : Clause} {v : Nat} {sign : Bool}
    (hs : Extends (val g) s) (hv : val g v = sign) : OptOk (val g) (addLit s v sign) := by
  unfold addLit; dsimp only
  split
  · rename_i hlt
    cases sign
    · simp only [Bool.false_eq_true, ite_false]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.1 v h1; rw [hv] at this; exact Bool.noConfusion this
      · exact extends_or_neg hs hv
    · simp only [ite_true]
      split
      · rename_i hne
        obtain ⟨k, h1, h2⟩ := exists_bit_of_and_ne_zero (bne_zero_iff hne)
        rw [testBit_pt, decide_eq_true_eq] at h2; subst k
        have := hs.2 v h1; rw [hv] at this; exact Bool.noConfusion this
      · split
        · exact hs
        · have hc := triCoord_valid ⟨v, hlt⟩
          have hv' : val g (tri (triA v) (triB v) (triC v)) = true := by rw [hc.2.2.2]; exact hv
          have hs1 := extends_or_pos hs hv
          have hs2 := extends_or_neg_mask hs1 (mono5Mask_sound hm hs.1 hc.1 hc.2.1 hc.2.2.1 hv')
          split
          · rename_i hne; exact extends_disjoint hs2 (bne_zero_iff hne)
          · exact hs2
  · exact hs

open T8 in
private def pktTabPacked : T8 := (l 0xffe1ffc1ffe1ff81ffe1ffc1ffe1ff01f0e0f0c0f0e0f0807060704030201000 0xffffffc3ffffff83ffffffc3ffffff03ffffffc3ffffff83ffffffc3ffff1e02 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffff3c3c1c04 0xffffffffffffff87ffffffffffffff07ffffffffffffff87ffffffffffff1e06 0xffffffffffffffffffffffffffffff0fffffffffffffffff7878787838381808 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffff3c3c1c0c 0xffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffff1e0e)
private def pktTabGet (idx : Nat) : Nat := (pktTabPacked.get 0 (idx >>> 5) >>> ((idx &&& 31) * 8)) &&& 0xFF

private def pktMaskOf (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0)

private theorem pktTab_valid :
    ∀ m : Fin 16,
      (m.val = 0 ∨ m.val = 1 ∨ m.val = 3 ∨ m.val = 7 ∨ m.val = 15 ∨ m.val = 14 ∨ m.val = 12 ∨ m.val = 8) →
      ∀ p4 n4 : Fin 16,
        (m.val &&& p4.val = p4.val) → (((15 ^^^ m.val) &&& n4.val) = n4.val) →
        let r := pktTabGet (p4.val * 16 + n4.val)
        r ≠ 255 ∧ (m.val &&& (r &&& 15) = (r &&& 15)) ∧ (((15 ^^^ m.val) &&& (r >>> 4)) = (r >>> 4)) := by
  decide +kernel

private theorem pktTab_monotone :
    ∀ p4 n4 : Fin 16,
      let r := pktTabGet (p4.val * 16 + n4.val)
      r ≠ 255 → ((r &&& 15) &&& p4.val = p4.val) ∧ ((r >>> 4) &&& n4.val = n4.val) ∧ r >>> 4 < 16 := by
  decide +kernel

private theorem packet_mask_allowed {g : Table} (hp : Packet g) {a b c d : P}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    let m := pktMaskOf (g a b c) (g a b d) (g a c d) (g b c d)
    m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 15 ∨ m = 14 ∨ m = 12 ∨ m = 8 := by
  have h := hp a b c d ab bc cd
  cases e0 : g a b c <;> cases e1 : g a b d <;> cases e2 : g a c d <;> cases e3 : g b c d <;> simp_all [pktMaskOf]

private def addBitIf (s : Clause) (mask bit i : Nat) (sign : Bool) : Option Clause :=
  if mask &&& bit != 0 then addLit s i sign else some s

private theorem addBitIf_sound {g : Table} (hm : NoMono5 g) {s : Clause} {mask bit i : Nat} {sign : Bool}
    (hs : Extends (val g) s) (himp : mask &&& bit ≠ 0 → val g i = sign) :
    OptOk (val g) (addBitIf s mask bit i sign) := by
  unfold addBitIf; split
  · rename_i hne; exact addLit_sound hm hs (himp (bne_zero_iff hne))
  · exact hs

private def applyPktQuad (s : Clause) (w : Nat) : Option Clause :=
  let a := (w >>> 12) &&& 15; let b := (w >>> 8) &&& 15
  let c := (w >>> 4) &&& 15; let d := w &&& 15
  if a < b ∧ b < c ∧ c < d then
    let i0 := tri a b c; let i1 := tri a b d; let i2 := tri a c d; let i3 := tri b c d
    let p4 := pktMaskOf (s.1.testBit i0) (s.1.testBit i1) (s.1.testBit i2) (s.1.testBit i3)
    let n4 := pktMaskOf (s.2.testBit i0) (s.2.testBit i1) (s.2.testBit i2) (s.2.testBit i3)
    let r := pktTabGet (p4 * 16 + n4)
    if r == 255 then none
    else
      let np := (r &&& 15) ^^^ p4
      let nn := (r >>> 4) ^^^ n4
      bindOpt (addBitIf s np 1 i0 true) fun s =>
      bindOpt (addBitIf s np 2 i1 true) fun s =>
      bindOpt (addBitIf s np 4 i2 true) fun s =>
      bindOpt (addBitIf s np 8 i3 true) fun s =>
      bindOpt (addBitIf s nn 1 i0 false) fun s =>
      bindOpt (addBitIf s nn 2 i1 false) fun s =>
      bindOpt (addBitIf s nn 4 i2 false) fun s =>
      addBitIf s nn 8 i3 false
  else some s

private theorem pktMask_agree {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = true) (h1 : q1 = true → b1 = true)
    (h2 : q2 = true → b2 = true) (h3 : q3 = true → b3 = true) :
    (pktMaskOf b0 b1 b2 b3 &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_agree_neg {b0 b1 b2 b3 q0 q1 q2 q3 : Bool}
    (h0 : q0 = true → b0 = false) (h1 : q1 = true → b1 = false)
    (h2 : q2 = true → b2 = false) (h3 : q3 = true → b3 = false) :
    ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& pktMaskOf q0 q1 q2 q3) = pktMaskOf q0 q1 q2 q3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;> simp_all [pktMaskOf]

private theorem pktMask_lt16 (b0 b1 b2 b3 : Bool) : pktMaskOf b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem mask_bit_imp :
    ∀ m x : Fin 16, m.val &&& x.val = x.val →
      (x.val &&& 1 ≠ 0 → m.val &&& 1 ≠ 0) ∧ (x.val &&& 2 ≠ 0 → m.val &&& 2 ≠ 0) ∧
      (x.val &&& 4 ≠ 0 → m.val &&& 4 ≠ 0) ∧ (x.val &&& 8 ≠ 0 → m.val &&& 8 ≠ 0) := by
  decide +kernel

private theorem pktMask_bits (b0 b1 b2 b3 : Bool) :
    ((pktMaskOf b0 b1 b2 b3 &&& 1 ≠ 0 → b0 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 2 ≠ 0 → b1 = true) ∧
     (pktMaskOf b0 b1 b2 b3 &&& 4 ≠ 0 → b2 = true) ∧ (pktMaskOf b0 b1 b2 b3 &&& 8 ≠ 0 → b3 = true)) ∧
    (((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 1 ≠ 0 → b0 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 2 ≠ 0 → b1 = false) ∧
     ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 4 ≠ 0 → b2 = false) ∧ ((15 ^^^ pktMaskOf b0 b1 b2 b3) &&& 8 ≠ 0 → b3 = false)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem xor_bit_imp {a b bit : Nat} (hsub : a &&& b = b) (h : (a ^^^ b) &&& bit ≠ 0) : a &&& bit ≠ 0 := by
  intro h0
  have hb : b &&& bit = 0 := by
    rw [← hsub, Nat.and_assoc, Nat.and_comm b bit, ← Nat.and_assoc, h0, Nat.zero_and]
  rw [Nat.and_xor_distrib_right, h0, hb] at h; exact h rfl

private theorem applyPktQuad_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    {s : Clause} (hs : Extends (val g) s) (w : Nat) : OptOk (val g) (applyPktQuad s w) := by
  unfold applyPktQuad; dsimp only
  split
  · rename_i hord
    let pa : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
    let pb : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
    let pc : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
    let pd : P := ⟨w &&& 15, and_15_lt _⟩
    have ab : pa < pb := hord.1; have bc : pb < pc := hord.2.1; have cd : pc < pd := hord.2.2
    have e0 := val_tri g pa pb pc ab bc
    have e1 := val_tri g pa pb pd ab (bc.trans cd)
    have e2 := val_tri g pa pc pd (ab.trans bc) cd
    have e3 := val_tri g pb pc pd bc cd
    let p4 := pktMaskOf (s.1.testBit (tri pa.val pb.val pc.val)) (s.1.testBit (tri pa.val pb.val pd.val))
        (s.1.testBit (tri pa.val pc.val pd.val)) (s.1.testBit (tri pb.val pc.val pd.val))
    let n4 := pktMaskOf (s.2.testBit (tri pa.val pb.val pc.val)) (s.2.testBit (tri pa.val pb.val pd.val))
        (s.2.testBit (tri pa.val pc.val pd.val)) (s.2.testBit (tri pb.val pc.val pd.val))
    let m := pktMaskOf (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)
    have hmAllow := packet_mask_allowed hp ab bc cd
    have hmp : (m &&& p4) = p4 := pktMask_agree (fun h => e0 ▸ hs.1 _ h) (fun h => e1 ▸ hs.1 _ h) (fun h => e2 ▸ hs.1 _ h) (fun h => e3 ▸ hs.1 _ h)
    have hmn : ((15 ^^^ m) &&& n4) = n4 := pktMask_agree_neg (fun h => e0 ▸ hs.2 _ h) (fun h => e1 ▸ hs.2 _ h) (fun h => e2 ▸ hs.2 _ h) (fun h => e3 ▸ hs.2 _ h)
    have htv := pktTab_valid ⟨m, pktMask_lt16 _ _ _ _⟩ hmAllow ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ hmp hmn
    have htm := pktTab_monotone ⟨p4, pktMask_lt16 _ _ _ _⟩ ⟨n4, pktMask_lt16 _ _ _ _⟩ htv.1
    have hpb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).1
    have hnb := (pktMask_bits (g pa pb pc) (g pa pb pd) (g pa pc pd) (g pb pc pd)).2
    have hmp2 := mask_bit_imp ⟨m, pktMask_lt16 _ _ _ _⟩ ⟨pktTabGet (p4 * 16 + n4) &&& 15, and_15_lt _⟩ htv.2.1
    have hmn16 : 15 ^^^ m < 16 := Nat.xor_lt_two_pow (n := 4) (by decide) (pktMask_lt16 _ _ _ _)
    have hmn2 := mask_bit_imp ⟨15 ^^^ m, hmn16⟩ ⟨pktTabGet (p4 * 16 + n4) >>> 4, htm.2.2⟩ htv.2.2
    split
    · rename_i h255; exact htv.1 (beq_iff_eq.mp h255)
    · refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hpb.1 (hmp2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hpb.2.1 (hmp2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hpb.2.2.1 (hmp2.2.2.1 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e3.trans (hpb.2.2.2 (hmp2.2.2.2 (xor_bit_imp htm.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e0.trans (hnb.1 (hmn2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e1.trans (hnb.2.1 (hmn2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      refine bindOpt_sound (addBitIf_sound hm hs fun h => e2.trans (hnb.2.2.1 (hmn2.2.2.1 (xor_bit_imp htm.2.1 h)))) fun s hs => ?_
      exact addBitIf_sound hm hs fun h => e3.trans (hnb.2.2.2 (hmn2.2.2.2 (xor_bit_imp htm.2.1 h)))
  · exact hs

private def applyClause (s c : Clause) : Option (Option Clause) :=
  let r := rem c s
  if r.1 == 0 && r.2 == 0 then some none
  else if r.2 == 0 then
    let i := bitIndex10 r.1
    if r.1 == pt i then some (addLit s i true) else none
  else if r.1 == 0 then
    let i := bitIndex10 r.2
    if r.2 == pt i then some (addLit s i false) else none
  else none

private theorem applyClause_sound {g : Table} (hm : NoMono5 g) {s c : Clause}
    (hs : Extends (val g) s) (hc : Holds (val g) c) : AppOk (val g) (applyClause s c) := by
  have hr := rem_sound hc hs
  unfold applyClause; dsimp only
  generalize hrem : rem c s = r at hr ⊢
  rcases r with ⟨p', n'⟩; dsimp only
  split
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rw [h0.1, h0.2] at hr; exact not_holds_empty _ hr
  · split
    · rename_i hn0; have hn0' : n' = 0 := beq_iff_eq.mp hn0
      split
      · rename_i hp; have hp' : p' = pt (bitIndex10 p') := beq_iff_eq.mp hp
        rw [hp', hn0'] at hr
        have ha := addLit_sound hm hs (pos_unit hr)
        cases hadd : addLit s (bitIndex10 p') true <;> rw [hadd] at ha <;> exact ha
      · trivial
    · split
      · rename_i hp0; have hp0' : p' = 0 := beq_iff_eq.mp hp0
        split
        · rename_i hn; have hn' : n' = pt (bitIndex10 n') := beq_iff_eq.mp hn
          rw [hp0', hn'] at hr
          have ha := addLit_sound hm hs (neg_unit hr)
          cases hadd : addLit s (bitIndex10 n') false <;> rw [hadd] at ha <;> exact ha
        · trivial
      · trivial

open T8 in
private def origPacked : T8 := (n (n (l 0xd2af7834cdef56de1a63ba4598f291ad6c7a8b49cd1598fbcde00737bc1237ac92e95a58facde63ab2f43acdef048d5e8123abc0d1eaf15b7a690048dea3ba45852de1658faecd4ede1255b7a680d159ea3ca78b0d15e2a7facde5b9eaf67ea8bd006b3796c7a9b 0x5bdeb7a7ea8cd9729a6d5c7a6b04de2f18dac9b0d1e2b12b7849004eaf27fa8de006af781237bc004ebbc013acd8ee915e3ba4565b5ea6e2734569fea3397dac8b8ee95a18ebc9d8728de23ca4780048ebc34acde9faa2f00acdef5b9ea7412378a0d1e2f00123ac 0x5feb3797dac9b87288dd4d7c690d16b363ca568006b3bd397846048deb813467a92e95a0134abc41c4c940127ac00495ea7fabde8ee91e15d7c699329e6e4ba5678f711e013acde8ee91a23874560491eb10713454a8d19e3a45688729e2c013acf8f291a003acde 0xa3eaf7803cdef868d15e2a345793715a61a437804f37be3ca47b06b37bd3978458edd1623ba5694688d5c012aef414d04a7fabce83285e012457a4acdd255dab69115a6f10714258e915e04acdef115a6f54b78690d1eb38347acd41c4d5834568a0d22f7812478a 0x828c4917faecd5ba32761a3257004eb7801378a011eaf14978560492af15d8b6904d15e96c789b4f62d260a145781c51581378ac828491e8facde048d59c2acdef004b37a2ba5680048f3a2ca56b00ab3780123ae0eaf7beafcbde048debe4ca69b012af798eac9d 0x48d9e96d8c9b87289e003abde86e8d2013567a575eda412467a0d1ebbe1ca37b5b22a6c1378ae93a9ef64ca59b048deb434568b41c8d150713264a8d1a52a346804d1eb20c147a0d1eb3c13abde5ba2af53b78594e5e15a3facde832848c012ace81d0496073125 0x83046ae3ca59b8770de034567c04de2bc34567b8edd158345abc115e2b84568bc8ee91e4134ace93295e04578ac9329e2d4d7b590d15a6a3ca47905e2f7823cdef0048fbe7fa8bc8fa9ef58faebd5b9eb3401357a004f37a1732454f6b1e23ca49b63eb27a3ca56b 0x8de2f20a312708eaf7a2ca37b0048e292b38568b295a023acde6bf3af478bdef5fab2356fbcde0d1ef78013ace004d339173425004deb03457af5bdeaf10712459fea3344567af45cd1596fcdbe872891c0247ac571ea2c04578a5b9eaf00378af8f2915a173456) (l 0x8ee959c01adef571e9a01568bc04d22f01345670d16b381358bc5fab2f63b756886e8de20712450d1f3783457bc051ebbe07124605eb378134aef93295ee0c13ab536b1e41247ae8f11e295b8a69115e2f20a14784ad21661a32480048f3e3fa7bc0049ebc0123bc 0x93295a24ecabd0051eb001457a83284dc34adef45cd0980134ac0d15eb0347ade4f5f1156e8d9b8f2922c0137af004deba3da78c1159ef21732564f6b1ee1a35678f712ad7ead9b861c9193d7c4685cc9184567ad539f5a56ebc9d4f5f1623ca69b8728d62187235 0x8f715e04568ac8f11e2c14cdef04def393d8b59048e2f20c312400b37be3fabde832849e2dc378004ab3c012acd0048eb62ca3788b28e2e2c378b8faa2f62ca36b8ffab363ecabd0d2f7bd5dac6902af7be1ca2790d2337a3ea8cd8fa9ef01247bc5bf3af63ea78c 0x8d9e81247af57af275197835861cd580378ac4f5f1593b5849861cd194b6859005e2f0124acd048eb352b78460492b393b7846048eb38178bce9faa6f401abcf006af3a1ba358122f7bc247abc8770ded6d7c9b04eaf3c13abce8a8d16107132404d2b343479bc 0x1159eb80147af004d1e8013cef6bf36f823adef049e2b23dc47a4ace9240137bc8ae91a55e7d698f6915a1a32475feb6fa3da78b0de337a4dc5784ad1d661a34788f691b0013adf877091c01467a0052af0034acd92e95e4034abc115a2be07135600d62f23ca457 0x4b4f1580127ae4f5e1262da5684588d140124bc8a8d5a12c486b4ad296034acef4f5ed163ea58c8f2916c12acde0de2f795d7a684b62d253dac498328ded3dac46048ebbe3ea47846d209a1ca24853a31b54dac6963eba763c457a01337be3c447a85d09140134cd 0x41cd0964da79b87291e4134acf115e2be4dc7ab8e915a4458bde4a8d160134cde052af78137abc636f26c137bde04e2f783478ae0d1e2be2a34788fb12b64da569575e1a423acef8f6d1e10734124b531e0012cef82e848d2d3b6812af7be0ca3784b4f1a22ca78b 0x8728d6d5e8c9d8728e2e1ca36b8ee91a40378ae57631a61ca58b4f5f1a13b6849830c5e21ca34b536316d1978340491eb58ead9b5362da60712368a8d19d3d7b59008eaf23c856b4acdd1a0a137887711e61dc3ab8edd1641578ac051e6f0479bde82848e03458bc) (l 0x49e2be1dc2788ae915e3da468464d8923ca567004d9e94dac59870d2ad1a347887712ae1a3568830c4e907145687711e21ba24800d1eb003457a00d159e3ca57b4acd1a4014aef8284d1c024abc0091eb802478a115eb34457acf115eb3a0c117b86dcd213d6b59 0x9329a2d3dac565f6b2692a3457004d2294dbc6993715e91735268f11eac0134bc1159eb107125611eb37802457a828c51e0ca1478a9159e3c44ab8a8d59e1a32675b9ea6e3da5680d15eb61c347a861c9161ca4578728aad29584687709621dc457049159e1ba237 0x8f3be17323557ef3795e8c6d8b291623ca58b8fa96f52b354982904d53d7b5604aaf78378bce4b5ed261ca27b8728a2c1278bc4b5e1254d7b694b52d661ca24b8fa92f54d8b565362d664ca56b4ace9652d7b59870c9ec347bce5ba32f51b372663f3a74124aef 0x82e8de20871258329e2eafecde0de37bd2d7c565be337a3fa78c4b0e95a2ea56c08de33a2ea378535e1653d6b498b8def22e37bd8fb2b363ca4694b0e1ad3d7b498ba9ef51b27464ace9212b475600de2f0034ace418d04a3ca5784b129ad2b48560495eb23ec78d 0x11e737a1c357883055ea1a435804d1e2a1c437b115aaf20a156704d1ef21c337a4284d1e18325682849225ea68c8b2962d5dab688ff2f792d3b78468915d2d4b788bb1e362dc78b8ff2b78012def004b37d2b3a580048d692d7b588ae8d620ca27b0aaf7bd2c3a68 0x4ede1597eac9d04e3378357ace93a95f50d57ac82855e04568de04d22bd0a2337571e99c137cde4284d5e1c337b8304d293dbc474288d610a23784288d5c12458a0d1e6f50723564288d1c148bde8284d212b38494ace11a0a12378710de0134ade051e6f60a1257 0x53af2754d8c9b8728d221ca3478729a2e0ca3ab830cead3e7d698770da21dc23763ef279071426012b37a1c44ab8769e3013568a81c48d61ca35687295ae1ca56805e337a1dc358008eb341378cd9b9e6f434567e04de338023ace4f6ada14dab5986e91e54dab69 0x83285ae1b635886e91640479bd011e6f00178af465e11404567b01159e804567c41c51151968478770d1c017def63ef67a0ca17b005ef7d06134546de15a0c137800def3905132486dcd58017bde4184c928ea9bd048def61da36c5bb366d2c364b4f5f16401acdf) (l 0x86cd1a20ca13b86e8d180347af00d1eba0a134581c4d1402479a86e89a20a437887295e012578a86909a21dc34846da0d12b3459535f1640247af0091eb61a424700de2b50c137a00d2b78137acf04deb361a425846de09919782500d5a300178cd575f22c123acf 0x4f5f1ad2b364982e91a15d7c680d5a2be1a34674ada1261ca2684f5f1a61ba2398770aad0a14674b1196d093425004deb61ca47846cdca24b75680d1a2f12b375987711ee3ba48942851a51c34780deb3798fadbe5fab630124ade9369a6d3d7c480492b3d4dac68 0x93715ed2b576983104d445cdef8a915a61c327a4ade9662a4568868c9a24dc568830c92a4dc79b93f2b7a4dc78a004d33e3da45800eb7be0ba2490052b7837adef93eb3780134af83284d17dac8a8fb1e2e3ed47a008f7bc013cdf8b4d1ea3da56c8f71e2d3dac58 0x4aaf001278a00499e8012567004922801247a004919c0124570048d9e4ea68c535e1a4456ade8fa91b14b785693fab340134ef46ce09a3e48bd8f91e2a0a413893aa2f40134ae8ed15a0378acd471196d0934158f1d26e1da27c00d19ea3ca68b0052b3402467a 0x45c8d150a1267226f7bc569bde11eb3bc45acde116af78457ade115eaf034abcf0d2af38345aef0d15eb82567af0959eb82567ad091eb382467ae0919eb02457af0915eb024567a08eaf382378af08de2b82378ac04959e81245ac011e2b003478a008de280147ae 0x8b0d2ae2c347a8ae95a62a357887711ea1c247a868c9e21a3245868919e1a245785d095a17245683091ea0a3148828915e0a214781d049a07312681c91596e78bd5b9e2754dbc594ad21a52b47694ace9a52a3478468959d1a24674688d1d17245645c8d59172346 0x8fa95b21ba2464f5ed193d7b4886e891c1abdef4f6ad1a4ea69d8fa9a3116342587289194d6c5946cd0a16e7a8c46ce8992c3a6946d1c9a4c856b0d1e33a8fa9dea3aa7364dc579932959e3ec47a8f292ae3ca47a8f2919e3c747a8ee919e2dc47a8b2915e2c35ab 0x97a9a7412acef870caad2d34694b6ada63a7457428495e1ca25b4b56d255dbc6982e85e13dab564b1592e8ea9bc424d48c1278ef8b2926c2467af00d59ea1c328b868c9e61a3237049e2b906124587289ad2d6b490d15af20a31374ede1161ba249049e338345ade) (l 0x959ea2b45674ad29592c4a685ba2b360a33780122f7a4ba578828c4992b4a6800d2bbc03acdf8b8d5e8489def091eb3e4ec7ab63aae760a31358a8d5a4123ade8f715a0023cde870c92a4ca57967eb378023acf4f6ad143578bc936d5e64b856963eb274145aef 0x4ab78256ade5be3b352c38568fe9e3a3ea56863f3af63fa7ce5b9f2752c379b4ace1a63ea78d8a1d1592b7839579b2760a24565bdeb3a2c347b571e1ae0a31574ade1590623140051e292734458fa9f352c3748828919c3467ae932a26e3ea48d93a96740124ae 0x8acd59c034acf536b1ec278bce8b28d5a0a21454148c511b2a468688de20a213846ce118238bde8708e2e0a21378ff91ea2e347a5bdeb34247aef46ca11a2e38bd8b8d22a0a31454688d162ca47b8b8eb35072415828c9220a3128828c4961ca49b46cdd262ba379 0x8bb4dea1d237a4188d160ba23822737bd2c3a6b008e2bc38bdef4b6b1592dab568ae919e2d735883284953d7c4982e8d255e7acd1e337be0ba4798ae915a7fa8be8ad91612d7c6b4b5f1622ca3688b695b18fcdbe8fe9f358ecd9b8b2959c012adf00ab7bd3dac79 0x8b70eac0124ac8acd5a23cb47a4ace9e22ec47a8ae8de22ecabd8f711651c234709e2f783478bd870d5e92d3a7845c8c962a75688bb5e2e1d247a0d1a6f12b3a560d22b3d2d3a568ff11e92d4c680048f34047acd8bb0de91c23670d15ab11c234545c91162c337a 0x575eda22ea68c4f6b2262ea58d4f5612402abde08de3793d8b469729a2e2ea5bd4f56d222ca35b576f1a23fc4ab63eaf7a3cb4ab00eaf3d07231408ef7bc23abcf8b28ead1b23694b4ed6003bdef536f1e04569be9371e2d2d3c580d16b3e3dc4574308d5c02357a 0x11eaf3837abde4ade9a22c37ab4689da19fbcde11eafbc47abcf11e2f790735128290d6003abce0d1e3792b4a57 0) z z z) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x15a045a79bd3479679d57ab13781357037a89ac235634ab7abc1abc8acd2457acef014568bd014a045747ac678b4abc013578bc3abc137a01230124014734ac0134013701ac3478345625692357378b378a4789247a78bd567937898bcd78afacde8bde234767ab4569237abcde9bde9bcd013a234578ac347a567a57893457 0x17a679c037c78ab1acd13ac02349acd134723ab124557bd67de59bd345a6acdabcd24590abc56de68be37ac68ce0347134a678a035a147a78ad378c347b79bc58ab37bc23ac237849bd67bd3acd4abd123a2349012a78cd67be478b035758bd047acdef68cd3578013c37ab03451457015703ac178a8abd68ab12572456034a 0x1348023789ad79ad17ac135801560456045c13680146013617bd2367056c7ade1abd04ac056907ac7abd678d014c578b58bc058b14784acd568a38ab0467047c257a02acabde23cd23ae278b12672478123c469d5689348a2346123478ae4679457cbcef58de59be347c68de47bc0247578a0125034c146848bd015c79ac1237 0x28bd03ab9abdabcf8abe38af27cd25cd1235145937af12ac2acd027a13672458248a125a245a69bc1269369d369b37ae14679cde0478478c256a5abc246757de35ac34cd569b23598cef345856bd56ad348b368bbcdf4568124789de367a2abc2789237c2479134c8ade567b023a6bde357c236969bd468b7acd12481345468d 0x258a3acf1689234abdef256823581456258b 0 0 0) z z z z z z z)

private def origWord (i : Nat) : Nat := (origPacked.get 6 (i >>> 5) >>> ((i &&& 31) * 26)) &&& 0x3FFFFFF
private def pktWord (i : Nat) : Nat := (pktPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 16)) &&& 0xFFFF

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def decodeOrig (w : Nat) : Clause :=
  let tag := w >>> 24
  let a := (w >>> 20) &&& 15; let b := (w >>> 16) &&& 15; let c := (w >>> 12) &&& 15
  let d := (w >>> 8) &&& 15; let e := (w >>> 4) &&& 15; let f := w &&& 15
  if tag == 0 then
    if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then
      (pt (tri a b c) ||| pt (tri b c d) ||| pt (tri c d e) ||| pt (tri d e f), 0)
    else tautClause
  else if tag == 1 then
    if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then
      (pt (tri a e f) ||| pt (tri e f b), pt (tri a c d) ||| pt (tri c d b))
    else tautClause
  else if tag == 2 then
    if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then
      (pt (tri a d e) ||| pt (tri d e f) ||| pt (tri e f b), pt (tri a c b))
    else tautClause
  else tautClause

private theorem decodeOrig_sound {g : Table} (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (w : Nat) : Holds (val g) (decodeOrig w) := by
  unfold decodeOrig; dsimp only
  let pa : P := ⟨(w >>> 20) &&& 15, and_15_lt _⟩
  let pb : P := ⟨(w >>> 16) &&& 15, and_15_lt _⟩
  let pc : P := ⟨(w >>> 12) &&& 15, and_15_lt _⟩
  let pd : P := ⟨(w >>> 8) &&& 15, and_15_lt _⟩
  let pe : P := ⟨(w >>> 4) &&& 15, and_15_lt _⟩
  let pf : P := ⟨w &&& 15, and_15_lt _⟩
  split
  · split
    · rename_i hord; by_contra h
      have f1 : val g (tri pa.val pb.val pc.val) = false := by
        cases hv : val g (tri pa.val pb.val pc.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pb, pc], hv⟩⟩).elim
      have f2 : val g (tri pb.val pc.val pd.val) = false := by
        cases hv : val g (tri pb.val pc.val pd.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pb, pc, pd], hv⟩⟩).elim
      have f3 : val g (tri pc.val pd.val pe.val) = false := by
        cases hv : val g (tri pc.val pd.val pe.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pc, pd, pe], hv⟩⟩).elim
      have f4 : val g (tri pd.val pe.val pf.val) = false := by
        cases hv : val g (tri pd.val pe.val pf.val); · rfl
        · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
      rw [val_tri g pa pb pc hord.1 hord.2.1] at f1
      rw [val_tri g pb pc pd hord.2.1 hord.2.2.1] at f2
      rw [val_tri g pc pd pe hord.2.2.1 hord.2.2.2.1] at f3
      rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2] at f4
      exact hm6 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2 ⟨f1, f2, f3, f4⟩
    · exact holds_taut _
  · split
    · split
      · rename_i hord; by_contra h
        have f1 : val g (tri pa.val pe.val pf.val) = false := by
          cases hv : val g (tri pa.val pe.val pf.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pe, pf], hv⟩⟩).elim
        have f2 : val g (tri pe.val pf.val pb.val) = false := by
          cases hv : val g (tri pe.val pf.val pb.val); · rfl
          · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
        have t1 : val g (tri pa.val pc.val pd.val) = true := by
          cases hv : val g (tri pa.val pc.val pd.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pa, pc, pd], hv⟩⟩).elim
          · rfl
        have t2 : val g (tri pc.val pd.val pb.val) = true := by
          cases hv : val g (tri pc.val pd.val pb.val)
          · exact (h ⟨_, Or.inr ⟨by simp [Nat.testBit_or, pc, pd, pb], hv⟩⟩).elim
          · rfl
        rw [val_tri g pa pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f1
        rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f2
        rw [val_tri g pa pc pd hord.1 hord.2.1] at t1
        rw [val_tri g pc pd pb hord.2.1 hord.2.2.1] at t2
        exact hj44 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, t2, f1, f2⟩
      · exact holds_taut _
    · split
      · split
        · rename_i hord; by_contra h
          have f1 : val g (tri pa.val pd.val pe.val) = false := by
            cases hv : val g (tri pa.val pd.val pe.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pa, pd, pe], hv⟩⟩).elim
          have f2 : val g (tri pd.val pe.val pf.val) = false := by
            cases hv : val g (tri pd.val pe.val pf.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pd, pe, pf], hv⟩⟩).elim
          have f3 : val g (tri pe.val pf.val pb.val) = false := by
            cases hv : val g (tri pe.val pf.val pb.val); · rfl
            · exact (h ⟨_, Or.inl ⟨by simp [Nat.testBit_or, pe, pf, pb], hv⟩⟩).elim
          have t1 : val g (tri pa.val pc.val pb.val) = true := by
            cases hv : val g (tri pa.val pc.val pb.val)
            · exact (h ⟨_, Or.inr ⟨by simp [pa, pc, pb], hv⟩⟩).elim
            · rfl
          rw [val_tri g pa pd pe hord.2.2.1 hord.2.2.2.1] at f1
          rw [val_tri g pd pe pf hord.2.2.2.1 hord.2.2.2.2.1] at f2
          rw [val_tri g pe pf pb hord.2.2.2.2.1 hord.2.2.2.2.2] at f3
          rw [val_tri g pa pc pb hord.1 hord.2.1] at t1
          exact hj53 pa pb pc pd pe pf hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1 hord.2.2.2.2.1 hord.2.2.2.2.2 ⟨t1, f1, f2, f3⟩
        · exact holds_taut _
      · exact holds_taut _

private def unpackClauseGo : Nat → Nat → Clause → Clause
  | 0, _, acc => acc
  | fuel + 1, code, acc =>
    if code == 0 then acc
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let s := (c &&& 1) == 1
      let acc' := if s then (acc.1 ||| pt v, acc.2) else (acc.1, acc.2 ||| pt v)
      unpackClauseGo fuel (code >>> 11) acc'

private def unpackClause (code : Nat) : Clause := unpackClauseGo 32 code (0, 0)

private theorem unpackClauseGo_mono {v : Nat → Bool} :
    ∀ f cd a, Holds v a → Holds v (unpackClauseGo f cd a) := by
  intro f; induction f with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro cd a ha; unfold unpackClauseGo; dsimp only; split
    · exact ha
    · apply ih; split
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩
        · exact ⟨j, Or.inr ⟨hj, hvv⟩⟩
      · rcases ha with ⟨j, ⟨hj, hvv⟩ | ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inl ⟨hj, hvv⟩⟩
        · exact ⟨j, Or.inr ⟨by simp [Nat.testBit_or, hj], hvv⟩⟩

private def assumeNegGo : Nat → Nat → Clause → Option Clause
  | 0, _, s => some s
  | fuel + 1, code, s =>
    if code == 0 then some s
    else
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      bindOpt (addLit s v (!sgn)) fun s' => assumeNegGo fuel (code >>> 11) s'

private theorem assumeNegGo_sound {g : Table} (hm : NoMono5 g) :
    ∀ fuel code acc s,
      Extends (val g) s → ¬ Holds (val g) (unpackClauseGo fuel code acc) →
      OptOk (val g) (assumeNegGo fuel code s) := by
  intro fuel; induction fuel with
  | zero => intro _ _ s hs _; exact hs
  | succ n ih =>
    intro code acc s hs hnh
    unfold assumeNegGo; dsimp only
    unfold unpackClauseGo at hnh; dsimp only at hnh
    split
    · exact hs
    · rename_i hne
      rw [if_neg hne] at hnh
      let c := code &&& 2047; let v := (c >>> 1) - 1; let sgn := (c &&& 1) == 1
      have hneg : val g v = !sgn := by
        cases hv : val g v <;> cases hsgn : sgn
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_neg (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
        · rfl
        · rfl
        · exfalso; apply hnh; apply unpackClauseGo_mono
          rw [if_pos (by simp [c, sgn] at hsgn; simp [hsgn])]
          exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, v, c], hv⟩⟩
      exact bindOpt_sound (addLit_sound hm hs hneg) fun s' hs' => ih (code >>> 11) _ s' hs' hnh

private def initPktList : List Nat := [0x457a, 0x467a, 0x478a, 0x489a, 0x6789, 0x679b, 0x789a, 0x89ab, 0x69ab]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) true) fun s =>
  bindOpt (addLit s (tri 7 8 9) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) false) fun s =>
  bindOpt (addLit s (tri 2 3 4) true) fun s =>
  bindOpt (addLit s (tri 11 12 13) true) fun s =>
  bindOpt (addLit s (tri 4 5 7) false) fun s =>
  bindOpt (addLit s (tri 8 10 11) true) fun s =>
  bindOpt (addLit s (tri 4 7 10) false) fun s =>
  bindOpt (addLit s (tri 6 9 11) false) fun s =>
  buildInit s initPktList

private def initState : Clause := rawInit.getD (0, 0)

private theorem buildInit_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) :
    ∀ qs s, Extends (val g) s → OptOk (val g) (buildInit s qs) := by
  intro qs; induction qs with
  | nil => intro s hs; exact hs
  | cons q qs ih =>
    intro s hs; unfold buildInit
    exact bindOpt_sound (applyPktQuad_sound hp hm hs q) fun s' hs' => ih s' hs'

private theorem initState_sound {g : Table} (hp : Packet g) (hm : NoMono5 g) (ha : Anchors g) :
    Extends (val g) initState := by
  have hraw : OptOk (val g) rawInit := by
    unfold rawInit
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 2 3 4 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 11 12 13 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 7 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 9 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0x14a 0x1a4 0x212 0x296 0x332 0x66 0x68 0x6a) (l 0x6c 0x6e 0x70 0xe1 0xef 0x1b9 0x23c 0x138) (l 0x148 0x132 0x10e 0x1a2 0x146 0x10520441145280e 0x1227c030a2444a98be022 0x5b5aee3c52c61) (l 0x200847c7902910a8e51b83d08e098bea22 0x10dd1230528e423a23 0x2da383870a852c61 0x41e428c14238 0xa318e04d1c85b 0x20a308e04d1c8a5084e3d12193 0x4050e355e8d3 0x86e851847026109c7a25) (l 0x2381371ee31110d3 0x4dc7a240be18c53c61 0xa02c3c8238200263742121171e891c6222 0x41460a1c7a0126f185c40d3 0x3c803853 0x107c08c4991107b0b20ed5eb8d 0x98dd52adcd112d6 0x1427c7905a032e355e861) (l 0x80200a02c120791ba 0x12010791bb1460a4230d3 0x2376854291eb0b614493059448e315db8f 0x108f82908e23dc6a38 0x215250e31c7a22 0x8542d9283e070407b8c 0x20a30508e5c68d3 0x41468e40c993) (l 0x1c908e04dc60d3 0x146ec098dd718a540c85f0c6e3d6b224 0x828c0ca25 0x90903c8dd8a2 0x1004014058240f2 0x208d3506b04da38 0x1004090e34148a342c6a0d6046 0x90083cdc68291466ec23238) (l 0x24020291461191c8d3 0x900818cda0ec35826cd4238 0x1201079b8d0522884da38 0xe34632222f8a5462b72 0x120104f8f371a0a451046 0x83cc7fb8d08e04c51a38 0x200a1e6e34140a3 0x3cdc68c702625cd7085358114be238)) (n (l 0x100401412079b8d 0x7c8fb582e3e309ad 0x1201079b8c05226c51a38 0x718299fd200 0x21e6e302d85204e1442ca245767ad0bb8f 0x40100b0f37180a4230a3 0x90083cdc60291366b0be238 0x40100b0481e6e3014846) (l 0x20f37180a051a38 0x10171811c098d3 0x10050161e6e30140a3 0x1c60c74442915ead6 0xc702688852192 0x100401405824028 0x20080280b048 0x248f312631cb481301ee306905b206888523427f021500a39) (l 0x923cc0980f206889a10d23262155e239 0x40100b0491e60a5c60a3 0x12010798297182891c847 0x493680a5c622268480423013 0x121247988971814d112a67f08051c84617ae3c69128 0x247ea24136b4822abf 0x40100b0493683cc14b8c 0x20081247c8f3052e351c8a3) (l 0x80a5c6a39144889a1047 0x480409e144da0f3052e351c0a3 0x800805016 0x401005028 0x2008029c6047 0x903e1247982971811829a0117a3411c928 0x40100538c 0x401005047) (l 0x4010050a3 0x80200a 0x201308ee305184203688cdd8a6 0x8b8c1ba41555460 0x1009b8c1e628c6ea95444415fd0190c617e30b8f 0x71887494222 0x40101438c 0x4011c68a388a8591b8d208a18cc0048) (l 0x802c238c771a28c290f388a8591b849 0x1004 0xae30050c701e888798a371e3482d928 0xf371eb5a30ac5 0x718e3dfd200 0x38c02411c6380f4443cc2c8a43586b9c7ad6 0x38c18e03d1104954cfe0520d24022155db8f3507a8f6128 0x2d2434a804cabf) (l 0x12e300904718e03d110f30a61247caa6684fe0521ac4026b842b8f 0xaa987da010746781e9fe6ab111acb8a 0x57180282381644629491b8f 0x4e3005028 0x4e300538f4443cc692d6 0x38c14c858268a1 0x138c052e3d1121654c2894f047 0x718e3d112a6092fe0f503d5a426c1380f) (l 0x27180a5c7a221e634c128a3 0x2718029c7a22 0x9c600a 0x12d620aa546905a 0x44a4690fa 0x138c71e888142d6 0x2b8f42841630813 0x43480905a)) (n (l 0x2718e3d11028 0x4e31c7a22 0x25ac29451a951a41163085a 0x2718e3c238d2 0x9c638f 0x9c6222 0x138c 0x24443481005a) (l 0x12240b63ed008a5 0x14238c708aaf81d0fb402d10520a3438e250d09b 0x14142be0743edfc2016887845221a144e24ff192 0x12221a40a2302d6 0x4002 0x2401835 0xc1380f 0xc1d80f) (l 0xc2c80f 0xc4180f 0xc2181b 0xc9482f 0xc5084d 0xcd58f7 0x1451851 0x14d68fb) (l 0x2c93825 0x2d11857 0x2da1857 0x1c51853 0x49c14811 0x16c52811 0x414089af 0x5104e) (l 0x28c27a25 0x52054 0x2942aa25 0x7f055 0xda855 0x4d03e 0x5305c 0x10a1a7) (l 0x7808 0x980e 0x14008 0x1e008 0x2d008 0x5e008 0x2451853 0x24d68fd) (l 0x3c93827 0x3d0f827 0x3c9483b 0x3c2c8a5 0x3d11859 0x3c2cb43 0x3c2cbf9 0x4a40d843) (l 0x4a02e 0x5004c 0x51050 0x2b025 0x52056 0x116c2bb43 0x4d040 0x5305e)) (n (l 0x13021 0x14021 0x14027 0x23028 0x63028 0x1e03b 0x6803c 0x13203c) (l 0x2c053 0x2d053 0x5205a 0x6e05a 0xbf05a 0x75084 0xc6084 0x5e0bb) (l 0xd7104 0x10e104 0x51052 0x89451853 0x28da2853 0xfec51853 0x6b5ba8fd 0x4a413847) (l 0x2c027 0x88c13927 0x49c13bf9 0x88c1d929 0x4a41db43 0x4c03a 0x52058 0x90059) (l 0x90103 0xda859 0x88c2cb73 0x4a421aa7 0x4a421b43 0x4a421bf9 0x4d042 0x53060) (l 0x11a16e 0x738d8 0x10c1ab 0x11c94829 0x34c14847 0x2d029 0x31029 0x3105b) (l 0x53829 0x88c14927 0x49c14b43 0x49c14bf9 0x82029 0x86105 0xd8829 0xa5b9a1f) (l 0xa62db3f 0x2942da25 0x16c52b45 0x16c52bfb 0x8205b 0x9105b 0x91105 0xda85b)) (n (l 0x88c2dad7 0x88c2db73 0x88c2dc29 0x16dc5aa7 0x16e2db43 0x98105 0x414d7b75 0x414d7c2b) (l 0x94922 0x748a2 0x910a3 0x10d1ad 0x88c23929 0x11c94bf9 0x4d046 0x8ec238d3) (l 0x11c69abf 0x1128a7 0x1fd8a7 0x8e453993 0xda927 0x88d6b927 0x88db9927 0xe2c93aa7) (l 0xe35609b1 0xe3d6ba1f 0x6e8d0 0x11a172 0x758a4 0x758dc 0x1119ec 0x111a1c) (l 0xe3d11ad7 0x88e2fb73 0x11c18c 0x11d19c 0x10e1af 0x6f8d2 0x9391a 0x94926) (l 0x6989a 0x768d2 0xe3469abf 0x11a174 0x768a6 0x930a7 0x11b180 0x11c18e) (l 0x11d19e 0xc9183 0x15e192 0x1ac192 0x1002d2 0x1c3284 0x16a210 0x14a293) (l 0x1c4294 0x11b182 0xc8936 0x160136 0x11c190 0x1c7234 0xda992 0x112a22)) (n (l 0x1a2b42 0x1fdbf8 0x113a22 0x11ba10 0x15da94 0x1111b5 0xe3630abf 0x1c4b86) (l 0x1602bd 0x1c62c0 0x15ea38 0x169abc 0x1c7238 0x222238 0x15fa3a 0x16aa3a) (l 0x16aabe 0x1c723a 0x22223a 0x16bac0 0x1c6375 0x1c738d 0x23038e 0x826023) (l 0x82603f 0x8948f6 0x2029025 0x2029039 0x2029041 0x10407058 0x7817862 0x202b8fc) (l 0x4a407102 0x4a48501a 0x2d043 0x41030927 0x94904 0x25482137 0x820cd 0x820a1) (l 0x6b07e0cd 0x160bf0cd 0x630410cd 0xa4510c7 0x2886883d 0x34c238a4 0x290c90d1 0x31d48a30) (l 0x34c53192 0x6d069926 0x11da00 0x8891d928 0xa98942bf 0x7c15fad0 0xe2549b20 0xe355cb20) (l 0xa09c335b 0x8896b2bf 0x8916b2bf 0x891b9389 0xe25ba238 0xd122d43f 0x10fdb745e 0x11c1184a)) (n (l 0xc1784e 0xc17854 0x2c2b8f4 0x49c118f4 0x2c408f8 0x88c2a9ba 0x88c2a9bc 0x11c1284c) (l 0x1400d843 0x1580d843 0x94938f6 0x4a41c8f6 0x3c7d027 0x3c2c8fa 0x3c7d083 0x1347d0a1) (l 0x49c7d025 0x2947d057 0x15d119be 0x15d622a7 0x11c29027 0x49c7e027 0x4a47e03b 0x1647e0a5) (l 0x4a47e043 0x3f0308a7 0x4a421902 0x6a813981 0x6a86883b 0x34cd5043 0x88c2c9c4 0x40cd79c4) (l 0x710859b1 0x9d0c1ef 0x16553ac6 0x18c820a7 0xa4d6181 0x6b01e983 0x6b06883d 0x114d6183) (l 0x34cd6045 0x88c2d9cc 0x414d79cc 0x28d129cc 0x48cda9cc 0x88c2d9ea 0xa50d1ef 0x8681e9f1) (l 0x88c2da1a 0x414d7a1a 0x16d53ac8 0x16da1b64 0x11cd7183 0x34c239ae 0x11d0e1f1 0x871008a7) (l 0x8711b981 0x87068a3b 0xb2853a85 0xa546faca 0x49d652a7 0x8ec69a1e 0xe35a12bf 0xe3da22d5)) (n (l 0x1185fd389 0x48902285b5ae8dc5285825067e228fb 0x12221a40a2300a5 0x38d18f1811b97e434ce8c98a3 0x244434814460 0x488869028 0x557c3ec230456880ec5d9e34342822f192 0x244434a302d6) (l 0x4888692d701e4a10d0fb 0x244434a3000f 0x891c601764a149a1a42c1dcc9a39 0x488869460 0x24443489400f 0x1234831a1a35826cc98a3 0x71a88a308463581153a428 0x9110d2) (l 0x488894047 0x1a60a5a12bc35886a30026 0x34c0da168c02ed5b388 0x911128 0x488a30047 0x488a3000f 0xf7684fe0c9abc11a09d33a1a474e0db9a39 0x34da10253dd115c4a93) (l 0x911460 0x1222 0x10d208aa555ea24 0x21a41614aabd 0x10d208aa549b85a 0x86900f 0x4348ce992 0xa300d2) (l 0x21a64a082927 0x21a606c94105 0x111929 0x434d4980f 0x86980e 0x1460 0x2 0xd20c649c7c05a) (l 0x34841127250e34812e405c870c601a 0x49c0801b 0x1a418c93ad788a8ddc685a 0x3491146001e49d53128 0x11246008e29494b8c 0x6922404ca4c93905050e34cf85a 0xd244809893905050e355f05a 0x1a488a3000f) (l 0xd244518093b8c 0x3480705a 0x389381b 0xa53588682602907aae063047 0x23012371a67d1b8a4106868bf028 0x1c7ad70ae31823a350a60e4b88a3 0x262e3421a372ea0941ca18670a3d9d192 0xd244518093928) (l 0x23005b71a10c7e82e57c86841828 0x349c78632464c5c68431fa86823009 0x38f262e3421b421fa8682302546e3dc7a83917a14c3ea8f 0x1a488a30127 0x1a488a30042 0x6d02d9261f8148c9808 0x1a488a3021b 0x3b0d60473260a4298a3)))
open T8 in private def ml1 : T8 := (n (n (l 0x3b11146001c16c942d746e10d0d047 0x349c785b251115c684343416423009 0x71e48d6ba390a23a03e98b 0x34911460 0x1124610c6aed0d97f38204453b8f 0x71818d0d0a7 0xd2444e309380f 0xd2444e3093a1b) (l 0x6922271849cc92d6 0x9199243067500853 0x1185530f71ead5cce29d 0xd2444e3093992 0x10cc9a14430e0968046 0x2221164a10a218010b41c302708eae4ff825 0x1a4889c6127 0x1a4e305319d43064813808) (l 0x1a5185c612814c1856b99d33ee3c91992 0xda46124ce3d0a21832648421846 0x3491138c 0x1a488893992 0x1a488893808 0x34911127 0x34911192 0x69222) (l 0x9419217a48d6b4610a6164dfb8e 0x11185b8c2e3c51853 0x348c9008 0x348da2d7 0x2230128955385b 0x348c938e 0x16b38f8c216e141eb1f8b28218a5 0x348c9461) (l 0x348c92bf 0x69192 0xd28c216c0438e 0x6905a 0x69461 0x6938c 0x69008 0x69059) (l 0xd2 0x9a 0x134 0xe3111192 0x88814b8e 0x71888a30808 0x11138e 0x1c6222) (l 0x111829 0x4471849bacb 0x38c 0x38e 0x2ab 0x230992 0x23085b242ad007a85 0xda461) (l 0x4440a404386 0x111123052021b98d00fa14474239 0x11112305202142ac1 0x2222460a404285 0x11105b 0x2d192 0x111239 0x222)) (n (l 0x129 0x29 0x46 0x8 0x23b 0x1ae 0x461 0x5b) (l 0x127 0xa7 0x1b4 0x2c1 0x8a 0x292 0 0) z z z z z z) z z z z z z)

open T8 in private def multiLits : T8 := n ml0 ml1 z z z z z z

private structure BR where
  wi : Nat
  cur : Nat
  rem : Nat

private def BR.at (t : T8) (wi bit : Nat) : BR := ⟨wi, t.get 9 wi >>> bit, 1024 - bit⟩

private def BR.read (t : T8) (br : BR) (w : Nat) : Nat × BR :=
  if w ≤ br.rem then
    (br.cur &&& ((1 <<< w) - 1), ⟨br.wi, br.cur >>> w, br.rem - w⟩)
  else
    let got := br.rem; let need := w - got; let wi' := br.wi + 1
    let nw := t.get 9 wi'
    (br.cur ||| ((nw &&& ((1 <<< need) - 1)) <<< got), ⟨wi', nw >>> need, 1024 - need⟩)

private def readOrigIdx (t : T8) (br : BR) : Nat × BR :=
  let (b1, br) := br.read t 1
  if b1 == 0 then br.read t 9
  else
    let (b2, br) := br.read t 1
    if b2 == 0 then let (x, br) := br.read t 10; (512 + x, br)
    else let (x, br) := br.read t 13; (1536 + x, br)

private def readDelta (t : T8) (br : BR) : Nat × BR :=
  let (d0, br) := br.read t 1
  if d0 == 0 then br.read t 6
  else
    let (d1, br) := br.read t 1
    if d1 == 0 then let (x, br) := br.read t 10; (64 + x, br)
    else let (x, br) := br.read t 12; (1088 + x, br)

private def readPktIdx (t : T8) (br : BR) : Nat × BR :=
  let (p0, br) := br.read t 1
  if p0 == 0 then br.read t 6
  else
    let (p1, br) := br.read t 1
    if p1 == 0 then let (x, br) := br.read t 7; (64 + x, br)
    else let (x, br) := br.read t 10; (192 + x, br)

private def runProof (t : T8) (ci : Nat) : Nat → Clause → BR → Option BR
  | 0, _, _ => none
  | fuel + 1, s, br =>
    let (b0, br) := br.read t 1
    if b0 == 0 then
      let (r, br) := readOrigIdx t br
      match applyClause s (decodeOrig (origWord r)) with
      | none => none
      | some none => some br
      | some (some s') => runProof t ci fuel s' br
    else
      let (b1, br) := br.read t 1
      if b1 == 0 then
        let (delta, br) := readDelta t br
        if delta < ci then
          match applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => none
          | some none => some br
          | some (some s') => runProof t ci fuel s' br
        else none
      else
        let (b2, br) := br.read t 1
        if b2 == 0 then
          let (r, br) := readPktIdx t br
          match applyPktQuad s (pktWord r) with
          | none => some br
          | some s' => runProof t ci fuel s' br
        else
          let (code, br) := br.read t 11
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          let subRes := match addLit s v (!sgn) with
            | none => some br
            | some sSub => runProof t ci fuel sSub br
          match subRes with
          | none => none
          | some br' =>
            match addLit s v sgn with
            | none => some br'
            | some s' => runProof t ci fuel s' br'

private theorem runProof_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) :
    ∀ fuel s br br', Extends (val g) s → runProof t ci fuel s br = some br' → False := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro s br br' hs hrun
    unfold runProof at hrun
    generalize hr0 : br.read t 1 = p0 at hrun; rcases p0 with ⟨b0, br0⟩; dsimp only at hrun
    split at hrun
    · generalize hri : readOrigIdx t br0 = pi at hrun; rcases pi with ⟨r, br1⟩; dsimp only at hrun
      have ha := applyClause_sound hm hs (decodeOrig_sound hm6 hj44 hj53 (origWord r))
      cases hcl : applyClause s (decodeOrig (origWord r)) with
      | none => rw [hcl] at hrun; cases hrun
      | some o =>
        rw [hcl] at ha hrun
        cases o with | none => exact ha | some s' => exact ih s' br1 br' ha hrun
    · generalize hr1 : br0.read t 1 = p1 at hrun; rcases p1 with ⟨b1, br1⟩; dsimp only at hrun
      split at hrun
      · generalize hrd : readDelta t br1 = pd at hrun; rcases pd with ⟨delta, br2⟩; dsimp only at hrun
        split at hrun
        · rename_i hlt
          have ha := applyClause_sound hm hs (hprev (ci - 1 - delta) (by omega))
          cases hcl : applyClause s (unpackClause (multiLits.get 9 (ci - 1 - delta))) with
          | none => rw [hcl] at hrun; cases hrun
          | some o =>
            rw [hcl] at ha hrun
            cases o with | none => exact ha | some s' => exact ih s' br2 br' ha hrun
        · cases hrun
      · generalize hr2 : br1.read t 1 = p2 at hrun; rcases p2 with ⟨b2, br2⟩; dsimp only at hrun
        split at hrun
        · generalize hrp : readPktIdx t br2 = pp at hrun; rcases pp with ⟨r, br3⟩; dsimp only at hrun
          have hq := applyPktQuad_sound hp hm hs (pktWord r)
          cases hpq : applyPktQuad s (pktWord r) with
          | none => rw [hpq] at hq; exact hq
          | some s' => rw [hpq] at hq hrun; exact ih s' br3 br' hq hrun
        · generalize hrc : br2.read t 11 = pc at hrun; rcases pc with ⟨code, br3⟩; dsimp only at hrun
          let v := code >>> 1; let sgn := (code &&& 1) == 1
          have hv : val g v = sgn := by
            by_contra hne
            have hflip : val g v = !sgn := by cases hv0 : val g v <;> cases hs0 : sgn <;> simp_all
            have hadd := addLit_sound hm hs hflip
            cases ha : addLit s v (!sgn) with
            | none => rw [ha] at hadd; exact hadd
            | some sSub =>
              rw [ha] at hadd hrun; dsimp only at hrun
              cases hsr : runProof t ci n sSub br3 with
              | none => rw [hsr] at hrun; cases hrun
              | some br4 => exact ih sSub br3 br4 hadd hsr
          cases hsr : (match addLit s v (!sgn) with | none => some br3 | some sSub => runProof t ci n sSub br3) with
          | none => rw [hsr] at hrun; cases hrun
          | some br4 =>
            rw [hsr] at hrun; dsimp only at hrun
            have hadd2 := addLit_sound hm hs hv
            cases ha2 : addLit s v sgn with
            | none => rw [ha2] at hadd2; exact hadd2
            | some s' => rw [ha2] at hadd2 hrun; exact ih s' br4 br' hadd2 hrun

private def checkOne (t : T8) (ci : Nat) (br : BR) : Option BR :=
  match assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => some br
  | some s => runProof t ci 5000 s br

private theorem checkOne_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) (ci : Nat)
    (hprev : ∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j)))
    {br br' : BR} (hok : checkOne t ci br = some br') :
    Holds (val g) (unpackClause (multiLits.get 9 ci)) := by
  by_contra hnh
  have hass := assumeNegGo_sound hm 32 (multiLits.get 9 ci) (0, 0) initState (initState_sound hp hm ha) hnh
  unfold checkOne at hok
  cases h : assumeNegGo 32 (multiLits.get 9 ci) initState with
  | none => rw [h] at hass; exact hass
  | some s =>
    rw [h] at hass hok
    exact runProof_sound hp hm hm6 hj44 hj53 t ci hprev 5000 s br br' hass hok

private def checkRange (t : T8) : Nat → Nat → BR → Bool
  | 0, _, _ => true
  | k + 1, ci, br =>
    match checkOne t ci br with
    | none => false
    | some br' => checkRange t k (ci + 1) br'

private theorem checkRange_sound {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) (t : T8) :
    ∀ k ci br,
      (∀ j < ci, Holds (val g) (unpackClause (multiLits.get 9 j))) →
      checkRange t k ci br = true →
      ∀ j < ci + k, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
  intro k; induction k with
  | zero => intro ci _ hprev _ j hj; exact hprev j (by omega)
  | succ k ih =>
    intro ci br hprev hok
    unfold checkRange at hok
    cases hc : checkOne t ci br with
    | none => rw [hc] at hok; exact Bool.noConfusion hok
    | some br' =>
      rw [hc] at hok
      have hci := checkOne_sound hp hm hm6 hj44 hj53 ha t ci hprev hc
      have hnext : ∀ j < ci + 1, Holds (val g) (unpackClause (multiLits.get 9 j)) := by
        intro j hj; by_cases hje : j < ci
        · exact hprev j hje
        · have : j = ci := by omega
          subst j; exact hci
      intro j hj; exact ih (ci + 1) br' hnext hok j (by omega)

open T8 in private def ad0 : T8 := (n (n (l 0xb0f212c82818c098620740841c8aa152194320018140e129a3c2504aa8307809474890cc606c250300a6128a43e88a8312cd5f828a70c233c0786204cf009268c24100904a19c00ae60042740c2b00c0a0e614b80003879628024238e781101c1dc178000863340395a14c294468762b224610f9d412b078098143a01005c738 0xc471db0d2114340542830a86701c7682984eaeb15e21224069021938bb27542a015210045f6014ca8054eb9916533ac026d1076574838560001980583b1561369baeb81ecea82a0f4750ad84d257061ab4560450881328a86359540c8d03a41dc1504c2ad84ba2a84c052150558dd619f4c0b3c1acfad8344d7314c960603c84 0xacebccb58061208048f004a160188463cac409884e101aa156ac01801c855245bd221c0000b803874020152954053eaf19372b02814383c0cc0272a114eb2afbe1a86a0452164282990f029500c681fa200008c332911a651aae0ae0f62b05685402a778289004d21dcee850a2811a80bfd3304b85ec64faaf8140f277027934 0xe01d84349e40d4134f19df06258a2203a21e5462920b8df0e0142cc6990d164350348d7002130a241f1049b8bed1a662110cd00a4832494483418543386b068f40ba4dac0642c984530ab04dfc22e619498cd0ee10c048232b20bc0000e01004692122224680c4861b9a4657162058110582300612080840904a01015e8ae456 0x839a3c2cc0002007011b6ce4d544184909108c5660f0d82a0348a8b29641d2d1e1f40404b1433c8aa1501282c9486632242c06d007022fb18102530607d6c1f4c44c767061d0f85880803b0421d00701d222028018281021b11e440250b41b279414b42b1ccf2000e22e00e386117b67a17e0021f12b46fc13078d800a055820 0x8ad2b815020c2a19c3585307641ce0c7641cec8540f21507211c320000960503f0392cc44c23951aa400b8de2407300063243540b001801c07801d9c0b86d07411c3216604816a91072d105cf300c0e28f0d80a8b18a82ca5900800c1b0420717d133e0100e823ce0c420ec0e88df96692403816b07801826050521dc470111d 0x3441c829101317011781400c26178bc8185e2c42998a4144382ed34c5905d2130690b94d70d3a96612e13469984c38d525bab487f22ff5888649f88441c530c8b960826ee9ae6221c5f00e959642ad9a24c18824ac8170463b58000400e023490911c2340620402b8b102c16c833b407134d2374ca62406906a3ce1e42e0e83d 0x92605062d93110018c41596a0885845a84d21e04512883a66e37ec6f97d9824322e432c114c622e1b801c32000093b1f4611a40c0d2411828bd5fa06c005022700c5add311009f8ec328130e2aef820f08903938a181a48578460b32883c0982107211c3280a22200c1401b11e440250b41b279414b42b6c80070c0e366da09) (l 0xfd817ca2e2e42c1ad62a0222541a96b22c0200083c04c0a0d0188100a30cc03088080327c0201d0b11c18841d81d01c03c00c0a7ac1587c15e386c40a8361632c8594540100181186e81802e1b0150352d85ac8a813f8c6d80130282d67d6347820078c988800c062e05b80a0da7a82f57a44a0b60522d0e4e281182cc3a10c0 0xd40d41829020d409811749964e2d6032424f201b0cc04560540041a8ab2b62d88a8190c61540a84c15c7505604510215035bc1ad835cc060f008c2200c5d05fa087ee02986f0592de005740440096e086126647f66598f42c9191002588c0582dc3342181112a074070a501e026050431a3c12162da15c3b03406204028c3300 0x84a0001940983b16824009fc602857818e9b31709119e18c80e168315188bda62659002124ca2f01a813022c762408a0af08c1663920b26113c44050030522d0880e003806c000301b317007092d5032f62e1837c74dfacdc71103183c143c130cc0a00615649827e180c34612150352d85ac8b0bb21c028598d31ae434268 0xb6c4811c303578460c21164c44006052ce1b40b86e074324023a68e0734a0dd02e1186f8410600138d1318c1e006098140b9e62180002b00b0cc2082c9711007bc2b0012dc33421849886647c6c008d00804c1301469716330047153f0cd348c13ee053218091420100046848807032160386d598c7000316e02888029036070 0x4fe04783453782d068208811dcc000b50121581d02c0023a667a33902453066a5f0357720cc44317a214e65a8e0e37c502cc7a0042d82c2300442180e03a294078098d1e011a0310321010346b82b10ca3418b102c4059d8048140cc0332905c088df0e3041160ea1851307801826050f8192a3a1683200114864244b04ec749 0xb9bd6df2d81c71617622656000208ba001012432360051bf1a04c12e2c66008e7c454fc334d2308867dc0a76198582000ac02c3300b0740b010ec22b05a8b9351134f18192d2e9ee5b0616504733504d3ba1a68022d5eb94cc5340bf4e936b0192d2e3782403619a4982151be05c8a9670c647c1583190835b062a11318c931 0xfc812975236086560002082e1772ec01020cde5f30dd46e236d0041f1f21c6fba019ba91b022430120043a800068058288a46d86338adc2065ba70184b16b288a46d8e0038000d0ba66e3c04da46ca357c5c430060dd0c605c50d60227120dcf46dc440c6dc050f8d0911b401c04c331881400c0269649b0b82cd746b2355478 0x580229140cae38de193b08d6b111bf188100a34181604219806098142d17317c0e8bc9202f00fc021f80ba1bc00939178002ee1bc1f1312cc0047407011a541b1f71430205d3ec0240082f0000682411a00e0585888306204028c3300e326f3ea1a5b801c171c9b882c88878c030281a2ee1582c8823e85c437d200f790d633f) (l 0x6e599cebf800c5b80a05206c0e0010800001703000e127c96117fec328bc1b30981161d2933993263b3f45e8110f1806050ba0049180711a01038cea1e5133951c8a3c1c6be03783892e8370112440f45f811dcc2d800083fc839c841e8010b60b08c01103a0385285d0e1470216004072d4c106015d01102304c7010c6871f0 0x49085812c5f0129318080889503a0385297b240568010230ed4030687fe9f800200041891926ee9048d01881004328cae0583b01146fc930c8261981400c13f7ebdcd22d320f5c26f19640e4246a1d8a2a226090040000d04823401c2c8b60eb46d1bc5bc3707c174047e90ea43c0e94030dc2dc3a1028368b60520040004992 0x91b664a1e68ac05c3c95a4f14012e6b3c11de801489945624c1034b8b18c5df88506008e2a7e1b2669a46813cb8ae29891e002fe02a2d41dc9c60041a8032e23000e2340805195c0b0f93b0012c83d3fe464be880082d2c460be0250040745295a3fa4902c8c01bc5a76f04a00878a98bd9d9c7048eda0d0e5802225408ffc0b 0x6e20440a1fe568d3c2db36e0da00e1180eb22bace7304dc87e7f1dc6090cc0300800238699fa86a3842e79c3f11f6ad3e99bc5c9f49c5784b8abeeb3e51f08f747b212b14e737207aa4c81d759fe7f1dc6015d81a323bb0010005fc559117d96b1f55f459e8afe0d45d8d1248d0010100981a530146971638506008e2a7e19a6 0x3108660186403f92420f8008418e63d0b60b00e9810222e808c02b92c0340a2311a21010328d0615c0b0c940d607498a444b4094a6e2d164db3c9de871022232c8c1158a1e099cd32075d6609b90fcfe3b8c321980611f4b20de027080ac00041004418001781a16205841851866019feaf27f26c816068126e26f3ea3045c72 0x9604a0080e9810b00444a811a0a8043463c1ca038900113fc0b42c09604a00898d2a0740712130201ee010060004c9599268310451963102014649b8877b2f815c0b1319080412110cc0314fe609fc6e42e39cc6231209184c81d645759fe6957f1dc7398a442091895c0b039b503511a36607132075d6609b90fcd2afe3b8e7 0xce711148db0a6008a9980aa0107310c0a700049b846f5f1330a00129e41d080005402200d6c71d6d2032e9a14bdac43dce435cc63443fd3a4dac0640255d22878a63c7be711884d00e60000256e8170287708585e0023a6290a640452710fbc2129ba05c0a08421d083ad8ca65e5064c184005b826b99641e9ff2325f4400416 0x37805134156ae1e33d1e815a1140c801600a812ac3449001b0b801238caa00291358c45e2044506858a2097621e9ce646040830082f000126ffd64c22281b8408509ac631603a01921c9cc21a90c4a9c85f86c99a7f9691e1826809e0c23851c3873eacf42169c43c78609a0242339e08c28e1c209d7f178308a4984cbc1002a) (l 0xa2b845d1e8c39d10a809031266343816be8495a85c26012000106a1860033324dc440868838c6690a6267d10c87a002c0d50255863c3ae6498a1e1114e2304ddf31cacc02902802d6a2b60521e8fd08b278df38700a16622a8d22289ae0149660285b0290f42d02982938649cd42f04426f98a444267995a86b032032b48878e 0x1cfd261800cce4e26894aa4060f0475646010b30008183808d1c48da03d03c03901a91a48ca02801dfc1a8bb292341820202013070a6084ca30212c603a01939890bb40a9a30804534d582b806b3d1870a87442a016a132b2d4002c886c46870c90f15654721804130d09a0046a001284cecc0b50c8062854261852b384002c8 0xe9f310d52f1662874093252b95092a46b941296363ee17050c0802c20c02b817e025ce174c8d244400021e6111f0a9a602604117c246aec0689480829403612245c1431f8040161066f05e002a0024a3042f890a4816242485501271ae08497810d534c039a384a0e985c76b47d23c8f2cb8010030c1b9cbf00b024024a41804 0x23121809698d12c43079068dfa568721e25ac03d97810c4447c5a9c02da549aa0dc40e583a820b86e90931a1dc6f9389a050f0cd22c02c7aec312b1e3d107b8c01d8a6f99252940ba3d87903c4ac20c2a19c1c80a27480ffa50816409284f1841818c620aa0a867014409a0491f804512c0a0311d0391521947480ffd863c7a4 0x1d0ef29816354c6e206316e1f8669c8732262262b7322b50b78d23c892a31426c26b9801b0822c8411018c8961260001ac4a12f072680155418543385c0081241519000c1043300b17c63c3f9cc8773898218a6c190010f3928c10be6242112d092125a5e828108c710185021008a80e7297268c5270614b892896a6085f2724 0x20fa5e84225a0503682201e4090700b02cb1583701d46e1d81f44d51042201c2f05100c0a004432ab1c8641d21ac00ae66991c960000d6036ae90730a84d2831307901752b02a4b04d11785a9f1838de0b284e0c64818f162669d02649844c5cd007126c04ab5bac1b01b082145836804da0859122266034970032ae80c80001 0x2a0730301320950f4190010b60488234c432804498217c0606121071b0c1605e04350c626a6740222d4e9a09304caac3a014770370fa038078019c6500fc021290de0bc02963a0466e1033a818034272938410a01b6b172313753507e0104d900bb7688d05e000c98d9090366070130285d0205918f824a07322621843300f1 0x8bf0236ca7aaf20d89409e250c7e0101c0b562f00c500003ecb2c937048447c18536065032cc2045d0a390e02e644c478cec0e0030be31e168158611903713b49d24cb159298180903805e00024dc32c41d8166717002e00e045ec9a68110287e47360021e6210cc4348bb0c6872ab078098141e3e333c80629ca8c409c01006) (l 0x5808bc1c046ef1524dc0081471bc1e066018c633409267d00e0479232e4a610a8481780026c1e649b9f4038b53813b18c2759526ae464d42706f06c010120418e65d026412a1e8010b66506085f0244420234a023701123a86938c5817810f533a19616a778c02a18c4308dc40cfa0447700e03a33c02377913f40413e51908 0x49c0d1c2c0c8891c0a3acc99c1d8020bcc2b42e14659b1454a22f88a1acc0390f30701185082c3bc3286426e295a8485a3a09cb9a0152c892a31466853bc6c3ac26b28b6105965a1806001907c0dc1f4630ee02943d00e0465b00025002b7121107b000f20b8aa0286641c02f14159818a0509883b0acc42c100e48e5c6e005c 0x758c63710313019930ea33e6202280609249c9d8892e0042630c167884c162c61428041391ca6a623b81203320c7304d5a261800ccc93758c46293cc68708b473903229694a4a4ac709c00bdce80f017a1b86161724b9a1854258c50283a590814079d0c5171b9898879d06300824831a1c8a2908bc2662308b4616a0b1175ce 0x2e8a821cc0c26c1e8010641e65b0582860c0620c637138015864a783b80e80e19e4f003811cec620499709a0a2e1022f470a7a40d72cb30c567884c384a6c702953b81214e4b716aef31780a280024e6c1e601926e3438260500399ae623189a0a0cce054248060b81e43050982c58c285008100489020d023e14d499a0c642 0x34606e80cd81681350d93464ad7334dcc2b8a7ac53d08047ab68c2d2e19c0a8019781aa88f33a8c22f10b9e81124ab48344aca5614b855d2ac9a3081d55409a3c87e0960780a0393442a4078015516800cc241c83a15efa8c33429e849e89a192a96b99a6e622320fa72f33304aa69524a8ad010908804462191833573506c01 0x86a314f421a6e62231a1e7a00412592d83d0d62ceb162cc9d02caa62c0edcd05914c00714784d89956b7583603610458d14581bb06d208268b22442c481a4b0a1909d631c98750070829408a0329b2b029e0bf3100a619208c00446511a1c020e01e4dc00c3941e01c4e8d100f0330f0afa80d5e4ad1e04e40b1c385a415d40e 0x79d03229c26822e685a0cc4e81b1902e48cc02ca003313a3203300b00c4fc158370263c827828012371e2b8a5c12d41e0b7a5b929c5b52eaf5d03c4b627888127c1a4220b5a688b5213049876881f5eb22859ecd6a75a506c9730e9347416390c869ba40221a661d04201400cd61109c0b506219168464072067d3978216b53b 0xe8c20c1203930298053d2780dc4d0bfa5f92fa97c4bda5e92f29784bbad41a70b20b42c122036490d30a47da60204a4cc00cfc15820a380bb21502020fd694011a60cc104131c6650cd282a00c306baa33041012c3050f06107cae23c86808022e370f4215308ac6d523e305d158c6371744ea33e1c5702fc08f132f01ea1088) (l 0x98401a01532ea0e76c690670d63a80d54a6b9a4608ed964caaa8b5b9361521943200f0330cc33e79d0072328a3236062b62b770c9a9b80500300c0367807010d81fb6493229904c7ab40a9aa6c7263531898b581b149894c4261d30c8b2cd334e9ac5314c53888216c2abf10a08e1805c0c2237010044525d25ad5a641eb60d5 0x669543649b14d826bd35c9ad420ad282a1000e82f1341ac4d5ab302f0002500701d1aa4661301603b0d4a6a134e9a64ad1581140f10646953489a341c26893429a04cfa6790689d812649af58e6398e689a26116096d9d599fa681705681d15886f160d7d9d271d609b38aaaeaac2308d33a0d9b419aa8ea358d63a0b6693329 0xe53d94fb52154fa53017d4084a88324019c11983e282805d71a1e03e1464056a7d290ca752b868bab989cb56d07a0729ca58e104434698e4a0a84c1c85981c74e3271560071106ea1205cb441d08f9fb1c34310d23849c14e026fd37c9bd59501d417a6f105ab9c7b43e02e1bb4dd2c607d1b95043243709b74db26d54b86d13 0xa18c900c3062420294425aa192194a3301463406140f53c07ca8c841544840307d5e4ba281408e9d0428076511908ab9214a9540155a20889e6125984351e9799a91cf4e720183ea828a29a90787a5381a810d39a8a27ffcfce482eb0509399c098aec50cac80219e5d60103942249b9d6ae190ea672a30a21297ea260d21f02 0xc02c158d1840f42050f34557e033e02a9c001d4463ac88209a9d54262751028aa3f8969d341a1d240bae9c1182d3504a4129092aea0949982b014d899ef180438598c0402c198c70105ce8047d0826968c027b1014937738010640c67628a4435d899aa672aa64038cea093c87c1301829f0a8d29faa60a90ea7e2984ad00065 0x71311556a700910a7ea984a61aa36a17a9fca5c13c00ca02abb09d742021991679c001d44b426a1982624f01d245dcb8386e0bec16d87e882198a1b0a22d0175d389d1b67d4025212509499969cfc158267870b318081ab3e55d6104057710b822ac960aa82c321cb81244f0032eac030013e971e104045592c155058643d640 0x508c8c7c4c0d50f52a9e8eaa00a23a930a0977d504198c81800e0b90ca1e806c248692820830068769291de43f011524dddd4ee2379ad1e32492701cf0307728a1e27234b3f88e0425004353395db4811a15da48503e2daa24024062af40366b0210eca66b4205f21376504904e5420d2cfe085d27e294010d4ed51dd5085349 0x86008b803c1ca00c3c54101a4ac4027735d4af5010481e3478afe419d80c6386928c4d45147c34030180e10214097b662428bca4d2986b96f121a811780418d1e540544252cc380f8a0a2845805a6250040045a3c293a6b82d0f2050427a7a805a84c6e1cb7560b35942f50a90ac0636232a6c3bd5e04a87926a4a2b1826d50a) (l 0x8753cc9d524dc121ba86521541149c514ebc01023262018145240a81a9b0a4ea8c2aa70c4000a3008e511d787b3219758047d511908abf2182ac00315a20889e61259847956a401154e1a831000283cb05098579118afb923941adb14f0f47b29566563208023ea2fab1590ae260945433cc3055502510d48b526d49370c84e8 0xaad90c60ae527d50e50c54635d79241ec43c18a0a88caed3d883fa8e0285760020cb9d97ad0d7fd17a9175b180402b00229a6482306610ca0a0da1b8af4a687d7a0241c05da990e50a8a4a8c004190319e6a618f9e19abd09e74f323a8072868718021b200c008090900d02b8b329debb18cc6152ed4c308bc3b505d44552354 0x8c98183797e219090ba28049e51886ca82ac90601af2d3128021f342134d45a2f47c9373e0c2839b7c5298048c83565006100c2d0c1980a01bdbe097a1b41c08e39b8a287a740514663240506d0dc55e8090703de8dac534a37c665dae85ee4fdf894af6a037cb40a48c87145142b460563e5a0ee19a804bc984b3190319e6a2 0x12947650e950951596587a0c000c10800b2834b3f82b2735128026a9eea4dab1828d512519d5ca020900c605643f0a03eaa646b478c12f601f47f070190e1ba8300c01a2463d8768040121202e8830f35e8a3403fc60367198caa770bf508bc234710a09009061836a1ca892a48a942a49b864a0524a4aa842be899ad0817c15 0x680301710b685a5658b484a1051bf1650b0b627128241f57e9120e023640f898c66140b5108854ad1800831825884a342c5ef212107daa70d48aa9f9428a844a332c482ffc9f528942261a52a1eaa18a10a8644d57e13ee9f648c3eccbe825082d2c0301914a050e00eecce7b0862a2ba0b142954081f0ce568946a93283ca01 0xe5289433510c0093c3fe89c0b885b4ff21682d2128252832af212c064181faa9c00ace4538952b51554123428080914a454394a2500846a2913d58a03db7f51c0e7b1fc493bbf681850b102dfb60fc5d0c8d50f837abc48454a950d515144217a874a01da9ad05d4061946cc060712ec5a2c9c090489400200a29c0059446007 0x2a19e010d145224284ea3729245354bd4435449768032a70018036a330120d2d658075627816513814b86e010f3da00ca9c00600da82466034a0e2d20d61ae16a7161346920fed7245c80543def20846650cfd4ef231e471274280ea6429a4a012c461102226280815d42751ad4a452954a752a5432972a22a2c284ca4114943 0x4544d76a658175018651b30181d0a69ae4582d164e0a001015d4285d0d44a552a14131d7e330421bbe730191aab92075a1c89408191d2a69a97ca01a9acb02a0836d16840be68484202a9c0a014aa54281586078c0893840686efa4880afc583690915d0d2e101f83202462bc647054cb269cd8508bce8539943c406037c662b) (l 0x13133e00290aa3aa4f052e7c3c400a42a8eae24a3504d76e4128aa6700f94a042136a4ea940a011f5473502d5055445cd5f04842a51a936a1d28caaa4b924a4829b8a6a2988a742a66a3e2864475459488240a1ca8f6a1111951559f0f111f546d6f250a8045254c547a50488aa8a29a4a6d2984a4411e50dd49850983ca8044 0xa58292aa3d2bc028542f51cd403381375205473510f8572916a8ca8c403b11ee0beab2233380c09ee09e850590003062cb9b11ee0e017d01eb4a1075357cdaebac47551bc1041682a502945e5610b0ef20a450a986a62a800a5e297aa8fa9eaa098cd355461453990323805e4ef13452b9446519940950b0502a3ca7a288402f 0x2a30a1094ab524d511f239492f26960f4d6b9b8a093c1402294ed4b2192994a612947f22228ae86148108a50f14315048a5930a5aaea74d60cf93ce89c4a6d2843b073c4458396905e0452862bb1d013900873d81e294ca572824e252614da5835041e79a9abe78a9dca9ca80426118a48a862a1928c8a643d2020949226aa38 0x32152b2cdcd3e52c5e04faa04a6af86ca6186ea32aa36a8ca9d4a8e290aa712a34a210510aa5983220195ae343e0623885121441111d4bc50c970a710a204463403062509a209403500b3885104452e54030920fd6a2c41f10d4a650d144229207c224142108a84fcc4547d42bf00864c2f01e2084b0826c9f8252a866a3ba85 0x190ea34a9cca493a3aa8f2a40a8328dea4100b4625a8456469819904ce0c308c8f4394e214424944a53b1487518c4c0d949a0dbfa9130126c31517553f511d46a527946541b00614cbb8014514140116590ba4f94b080204a11ec22d9afe48a908a8678c48c20244c13c2c15c34354ae500b44308118590243e09870d0d52b94 0xa0f00a04302021e460782ca2970d11504b2590611dd01fa986a8da894a1925d5c2c26d8d8ae1b9003c09f06850ea19506c018552ee005145050028dc8552a9c0190e20b94635b9a7c2002004c219e8fab868cfb842010da8690f6e621401c447140cf0f85a2a22a592c3283b420f84bb19d3c0508a0010098b19858e302876bd 0x714a0abc360c00ad7036ab288596ab1396284097c4ea2648601a7cc3114d857c88722543cb874a4100055f07f3be01f0510195891341fc1d8c46874f13025a94ea1e287aa1aa8c2a382804930521ac3c58890a027910a430200ff588143e80bf059414514b8688a8070211cf8d07986a2528649753cc33519d7705140dd4685a 0x8c0b151e517162d4191b9070319406164a36a7d00329a051ba20861f6007e0a2cac16f1404f12257c0fd2c2c1f52f1451f8b1100798ce05950adcd65f889819d4c310d48d51c54b952c54ba514920a31108e502fc06c42da8d69f60d49f4242b4d22b4880f34c10e45483250b5520538b4654e234a431810300d016150a6909f)) (n (l 0x856a81801001b6b45072144242a2302c54794b301119a8c9244a17a855b0d118a1181d28e4829d8cdf4c10e6ec8c10300d0020121200496ff17a06811286c718e1060366117842a03038186a622844f0156ad003a51c50e0a9c5a582c8b932c4487302657f018a013e960de9f0128200216173a19e4d28d886b4fc06a4721440 0xda996a5ea96aa5f2924b2a1109474419b6b3900a2a00240109329e21c611ae0dac795eca284915331ea8f1510119680476843420abe8a69592d11d2d4c4e2187d80d12b52b55231ca8e15008dd46c84551cd0646d5440405d5028051f0af71aa197df4468a9a1c7a13c02710c3ec06801a802a5d2964b0180ca5daa252653c06 0x683e11048484850b368cb8283903a21480924148e3804a083b2390881905c00482d0754c1789ad4e643a747e0f9144088a1fa805231cfe4043678c0a0945092a86ea9207870c152252cc16533d4224eab382bd77a3fc7a81fa84cde08a14447e9255181430533d4401d5a19fd98f97847a549d42253554d6535d4324128928a3 0xf18142653080b0c870a57a32655c328c22f9113f82014b06f4f807851bd44a52594dd50bf64b389808982a6138a56a09251572080420c0a2eaa4ca780d0b25030022e40f0118030b3200a200af7c24eab9721a0bb6d56096081a31d94be51b5448525142dd908e6da8980097ea5130aa5105a62d04a00898c764722823201ab1 0x64e40a006184500a3e18ec18f4a55f30e152b53ad4e2c1206c06815a8c06cc0d403fd958e52b50a16c2c1607018bcc8730947151314df513061a968a780a256703e2b241806ea952bfc38b60c9a87849894e53892d343ecb112061b929009f24a00df720202cc4151c50c0b24268055070523a51fe9c32c44801b4b91948a805 0x72b01fd2759511c5b40e7728248e86438d0a0941d4100459c084627128fea3a289813d7a326d47262a98ca894c932a3eab865348b252419ed0e53c6cb2c94544af2825c5e4f4c70774393454c352ed4c4568886a1a10e5300cb7bb04050601a072403146f718020385df092ab41e480020d02b51801c07ac8d72c93c2880c495 0xae128819655abc463521942c7100114d5505528155cf94d167609450194a31a94400a6aa82a940a863a6ea8ea900af95614525191164a1425e55f25d47e024040b2e2bcf7c20aa93046008681c025cabfc1d5028bcd05596d7068712c59690f2f2ca7cc825572c236148c4ae827f9596c843885fcaa81bf1e02300631c2f54b3 0x69110a1531865400483ca2d01f21e16a62701a274a01f87aa6e2af8a2826058989ca44288562a90480483525961298a878a8a0db51001728b0aa08b028069ba98362878a090db53ab10017289aa43a990e1203c536d6a41d5d440b94cac535719c32a100c05c293a8c2b2fa083c11530e0004814942d570a50b8600c504844) (l 0x880b3329954c89acf44b980272a20340586fa9e6a1178d828b06d4e5539d432514008a8aea2c28f2b7e0f094828c138382be40d94120b055561d408112a72a864bbf14828c13838286ca0961d47e112a1aa9aea0b057524de6347bfb66a8c0480a4db571bc224ca8e476533558301864ce5648864391254359f3129854641254 0xaaef09b10655ac9ad842203a95c677c9c02a40b045036138550c4a510d42850a54e253a558a52314e8500dc3554e9493f08960ad506df20984a313414de56cb8472522910a511e56721a26b5f626a534a9a1554dd822a8b2bc02aa0f49141c2b29169396a56292ba01496674787ef000b089815101a007eeb09adf2220a9023a 0xa301a0053f56380b0cb56e146d50903e2083d18250a242921d28e8ac5a9f2b50028f048a438209c1a509aa3dae100600055180d2763e73500248162ce39303959b50246c0101f99a038262a6d29e671aa3000dc7c28731992a242f330c5a5e08a3148090968718180015830997206a6272a203450147a52975506ac480101f02 0xdf739a04b0413920213b33c3f7ef986db108d80210104a5047c902446007aa014fd48320d5184e2838252add2841f38228ccd52a147c401bcde94398c1295298ca69a890090b628bcbd1948a5528648c538d64420407e404e00080a95a8f0863141a11ca018089fa9e0a0b1b859b90dbe096a11406fc1f8a4035d89c1dd076a 0xe0c0ada0c0f3a15e82209dd54c9d933580aa840be426ef41100e5180905abd941a5a286cb9d5181e9f2892a05604022704d4e61402494e050a52a5e71ac252b52a948e51f95ec00412810582fa9aea62ac84f8537d4915e187f08a524d48c5009e54809ce0840214547b43fa0115460349d10fcaf0073b1b03ea7281c6e02554 0x407568e214120120d01869bae0615fd64a2078bc40304008107975600750b540c09c495440282ac183433148546fa95ea3efcc4fd53a540751009ea87ea222c660d0cc52151bea57a844e38292aa472927e012255ec024ab523d5123fa846e242220d1048300a8a1a3d86d4240fc142ed03f558bc98300386682052144602407 0xdca7b4b4f844e030a334943825ca56ade6396241180c6a57a806e45abd8009b0b4710a048341d182481510a64915c0cf48061a2afa07355002aab8809bc4e3ec06820aabc043d0059e50240e096aa14241462500dc3adcf08fe15cb798e584835d4d053400120143291bc860e21022ac09c2190a8a03af08030c19440686b2f1 0x56e3faa3cb3d6753823f17f976a6cab8ae6ba9b0a6e2a62bb908922a292d5caa04b02833041568046da9aca15a9fd66c22110ea7e41aa8244114f30ef6d6be24307108115604e10085651fd012a06183069c50301089da140001404a6041213d67d42ba9d49f10b4a1a1c612033554457e0b902b1802128fc87d4e5078020148) (l 0x493cbb10f5687414a9c4ba95083c298ab4320a7cda50ce868542338c3dc1494dac120dca8328fca5204755014f9519546b53594e050f8842eac2622c11d6e2e84470b84ea7028c8a32a8beb130e050586204551f5402090645898091f54475a0d1c0b6006df30c9b5719db81efe142a820ca09065509d5163300488eb412a050 0x454b47547c54554f153886200272a896a35285c16554e5058677f8451712968a444a1f944a7efc12c3c581852116080a7fa898a832a46a76af842270f02002c06aa18a85ca6e281e807f38542cf2e54bf52b563310864a05e0b8ae5ea8e58e496504d1085d5ac0f567e0805259b90281c8a232ee542274a3d2804cb53cfa2110 0x90b46a19fc421e6013854e25fc9e0a515089f299ea3322201311173888fa8fca79a8e684c51180328c43c28c082d5a508904255415400c0aa029cea67a88009816030537d4e35f8930a3138c2cf0082452512982a49e8a844f547d50c99ca35a8cabe9208a44250af268b56910804c2213813e5780a01a266ac55944d204979c 0x304ba453e6ef05c51e14a4144a321d4c41149160a2a521285a41020089d56011e792841e4522915710451754ea52a549a7049e6a732806ea1879b853cc30e943650cd4e3508fa5c573854e4500802a615114881542a15400ce8cf546fce2242a402a32a7aa827c22d28201d968f4ff33610ca43a2904420fd5025a39240e27aa 0xde82308b54d2683f8c3dc041b005e51e95125d8045ade82f2d32a9854bae30352dc5a2ca5918ea88b914a1fabf421945355314e45049c4b7574aa29082aa7aa1f05173d14427429cca01a9c4028b05251094705a51004a690c82403f142008293429725442112a924282c0c29017045541145e5145c2950f0393cdc67100520a 0x21629cc2ad4f953f14fe52b547b529d4425b02e50c85ea28a802a1e040298b0190cac2a98ca6d286aa6da94ca7d28f4a5ca8f2a52a808a11840093014025508a5a7953ab6e2aaa5f2990b000134e2459c015083c4221ea010f8113a14eb5108c405540d36a94224290242a0ea2939d4045048800086ca193c800a51d05fa13c 0xf8258af28b2a201861c62c14854884e1c6432060522a8c03071a89009061280aaa92ad5e1e25aefac081f6a8129fca3ea952a0d0f1504827e792859e042c5fe010c8c4de5048a72817c60915fd46a13fa89271f481983e0a8507ca4e2a04232888ad96352de5d5c2594fa06071b301603129d5a3055d502504a00a6029a9e040 0x181ba850371404509f9b6a702900a40a966a69a9a4a05a990e70a824224922d46f580f02c3c68c3494d153854020529047e53c14fe540947218a9aaa5028b0ac1c708e513d43c7206607e0e311155059582c08a5340c4a994a1caa02bc72b011cafe04f50cb0f0cc0fc06075d442088b2b0e750f54ca52054395e38fe2b00659) (l 0xaa652ab4a81aa14a8329f2a09f9f4a16782485504144219349c5fc11883edee8aa154e9177e484f16550081ea193894fe108a113087bb3254b20957bc9d500900b3a08b50d54f601ea6161e29075326b3c92fed06cf804b750f15d2a5453a9c4aaefa50a1aa878201674090a7929eaa07a9c4a6161e2859e4628e0b01e05878d 0x2a9f2af43df9dea180028509e0845994615810180525030c304e28ea2007dfa488560d030724109572bcb1d16ae550e48181fe051e362ac2b56af58017d58a14f6cbaad216f5522a9c8a514145b52052e4360a479cc539500500dc18060810062a955638a0341384728a0a4e052512168e21409051aad5e1b2df581aa040a016 0x7203014d44f57e8206eb348c3920882c3fd960a0140540420aa43a996a072ab6a7310752194b2553d50b5149e4e30329c564830562a08715d48d50337411e88c4472a0d177507c5d50ed692078e4006ac00101a1898aac29deb582459c4550d94925c19c3041542548d42ba8043c5aeba481e1dc50c0213431314ef50f844a88 0x55fa0450652e54cd504155d52b940420ea44a9cc42548852d1551543543c54095ea02502891c844a48a16d6a62c6a36aeb0a4011292285b5a90b1a8dca20ed3a5709266c45a15aa412b74b57f28bcc4a025055010832910a66281eaae29cc42148752cd550543143b5405502313915b24f15aa2715a215943a55108028dab171 0x2884b65055532491cd7c8e40faa3e28dea700920a8a2b2a48a3f2824545af50e7ec30ef5e502503d540d5ea0457ad6af46fcd800432822a0ea5d295ea021085229443d99ca08aabca7310a52254b5548a248280a92487c51ed4e0044a3ea9c8af1278aed13870dc58520d288ae90dea3b2924060013c16b94216d9314d455514 0x54f550f86ba88ca762a7cdb96121efcf551fd79658293e58097807cafd120940f7984f042125ad6a3328feab928632415d40c2185314403063ef83440d49243f28faa700920aaa2baa4aa3fa844f2515540c1e0bca04a07ca822900a8dff2c009cc4214bb52c1404212a01b824a45a99eaafaa1ea82aa16a7f2827e7fa978a45 0x41201408241d500a2417979a1b0e604ea82aa412ac0a7c2934a3eaab6a4caa040f86229855ff00892a88a8447246a972a0c2ac4a3cb08257a9b609a5b4c544d60ea52f948c518970a9a29dca6ca890a882d8a8020954a84b3622b0d0b2a4aaa040f9d80b4523153b511d50f50595225150a2416d79a1b0e60402934bb6012557 0x5432283920e012616120936d40365a3d14a410cab22948a502a040f879a94402643842a4154844721f1075429462a10491c82811e847dc0cb291c2f64ae40236c48759d600140a7b253459d435e054510022ec81746147df2116c8563a6b7d0655856c650a7f0c38889b4c83ea1100865d272aad5e31708244f570844f456c82) (l 0x4485109d79a32472e23f5c8c824817e61292c8054f76c5c6d5123611259c124239b094844026bb9c2e312454eb534906cd4116e7e2e76e3ebc464a209269d11f70fcdf508a8459d41214f84aa110bdc0cfb3130500550 0 0 0 0 0 0 0) z z z) z z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 64 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 42 64 (BR.at allData 10 181) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 64 106 (BR.at allData 25 952) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 64 170 (BR.at allData 40 75) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 64 234 (BR.at allData 40 511) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 64 298 (BR.at allData 41 170) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 64 362 (BR.at allData 41 684) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 58 426 (BR.at allData 42 426) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 43 484 (BR.at allData 58 750) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 41 527 (BR.at allData 74 741) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 23 568 (BR.at allData 90 657) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 64 0 0 0 h c0_ok
  have h := step 42 64 10 181 h c1_ok
  have h := step 64 106 25 952 h c2_ok
  have h := step 64 170 40 75 h c3_ok
  have h := step 64 234 40 511 h c4_ok
  have h := step 64 298 41 170 h c5_ok
  have h := step 64 362 41 684 h c6_ok
  have h := step 58 426 42 426 h c7_ok
  have h := step 43 484 58 750 h c8_ok
  have h := step 41 527 74 741 h c9_ok
  have h := step 23 568 90 657 h c10_ok
  have hlast := h 590 (by omega)
  have hzero : multiLits.get 9 590 = 0 := by decide +kernel
  rw [hzero] at hlast
  exact not_holds_empty (val g) hlast

private theorem packet_middle {g : Table} (hp : Packet g) {a b c d : P} {t : Bool}
    (ab : a < b) (bc : b < c) (cd : c < d) (h1 : g a b c = t) (h2 : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d ab bc cd with h | h | h <;> simp_all

private theorem chain_triple {g : Table} (hp : Packet g) {S : Finset P} {t : Bool}
    (hch : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t)
    (a b c : P) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) : g a b c = t := by
  classical
  by_cases hcon : ∀ x ∈ S, a < x → x < c → x = b
  · exact hch a ha b hb c hc ab bc hcon
  · push Not at hcon
    obtain ⟨x, hx, ax, xc, ne⟩ := hcon
    rcases lt_or_gt_of_ne ne with xb | bx
    · exact (packet_middle hp ax xb bc (chain_triple hp hch a x b ha hx hb ax xb) (chain_triple hp hch x b c hx hb hc xb bc)).2
    · exact (packet_middle hp ab bx xc (chain_triple hp hch a b x ha hb hx ab bx) (chain_triple hp hch b x c hb hx hc bx xc)).1
termination_by c.val - a.val
decreasing_by
  all_goals
    first
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt ab) bc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ax
    | exact Nat.sub_lt_sub_right (Nat.le_of_lt (ab.trans bx)) xc
    | exact Nat.sub_lt_sub_left (ab.trans bc) ab

private theorem card_cons {a : P} {S : Finset P} (h : ∀ x ∈ S, a < x) :
    (insert a S).card = S.card + 1 :=
  Finset.card_insert_of_notMem fun ha => (lt_irrefl a) (h a ha)

private theorem chain3_of {g : Table} {t : Bool} {a b c : P} (ab : a < b) (bc : b < c) (h1 : g a b c = t) :
    ∀ u ∈ ({a, b, c} : Finset P), ∀ v ∈ ({a, b, c} : Finset P), ∀ w ∈ ({a, b, c} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw _
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    first | exact h1 | omega

private theorem chain4_of {g : Table} {t : Bool} {a b c d : P} (ab : a < b) (bc : b < c) (cd : c < d)
    (h1 : g a b c = t) (h2 : g b c d = t) :
    ∀ u ∈ ({a, b, c, d} : Finset P), ∀ v ∈ ({a, b, c, d} : Finset P), ∀ w ∈ ({a, b, c, d} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc; have hcd : c.val < d.val := cd
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl
  · have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; have := hcon c (by simp) (ab.trans bc) cd; exact bc.ne' this
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact h2 | omega
  · rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
  · rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem chain5_of {g : Table} {t : Bool} {a b c d e : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) :
    ∀ u ∈ ({a, b, c, d, e} : Finset P), ∀ v ∈ ({a, b, c, d, e} : Finset P), ∀ w ∈ ({a, b, c, d, e} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
  · have hv' : v ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain4_of bc cd de h2 h3 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

private theorem chain6_of {g : Table} {t : Bool} {a b c d e f : P}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f)
    (h1 : g a b c = t) (h2 : g b c d = t) (h3 : g c d e = t) (h4 : g d e f = t) :
    ∀ u ∈ ({a, b, c, d, e, f} : Finset P), ∀ v ∈ ({a, b, c, d, e, f} : Finset P), ∀ w ∈ ({a, b, c, d, e, f} : Finset P),
      u < v → v < w → (∀ x ∈ ({a, b, c, d, e, f} : Finset P), u < x → x < w → x = v) → g u v w = t := by
  intro u hu v hv w hw uv vw hcon
  have hab : a.val < b.val := ab; have hbc : b.val < c.val := bc
  have hcd : c.val < d.val := cd; have hde : d.val < e.val := de; have hef : e.val < f.val := ef
  have huv : u.val < v.val := uv; have hvw : v.val < w.val := vw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | hu'
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    have hv' : v = b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rfl
      · exact (hcon b (by simp) ab (bc.trans vw)).symm
      · exact (hcon b (by simp) ab ((bc.trans cd).trans vw)).symm
      · exact (hcon b (by simp) ab (((bc.trans cd).trans de).trans vw)).symm
      · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact h1
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) cd)
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) (cd.trans de))
    · exfalso; exact bc.ne' (hcon c (by simp) (ab.trans bc) ((cd.trans de).trans ef))
  · have hv' : v ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu' ⊢
      rcases hv with rfl | hv'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hv'
    have hw' : w ∈ ({b, c, d, e, f} : Finset P) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu' ⊢
      rcases hw with rfl | hw'
      · rcases hu' with rfl | rfl | rfl | rfl | rfl <;> omega
      · exact hw'
    exact chain5_of bc cd de ef h2 h3 h4 u (by simpa using hu') v hv' w hw' uv vw (fun x hx => hcon x (Finset.mem_insert_of_mem hx))

end OMA.E107S95H4

open OMA.E107S95H4 in
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H4]
  intro g hp hno5 _ hno6 hy0 hy1 hy2 hy3
  by_contra hnj
  have hm5 : NoMono5 g := by
    intro a b c d e ab bc cd de ⟨h1, h2, h3⟩
    apply hno5; refine ⟨{a, b, c, d, e}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans de),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact de), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain5_of ab bc cd de h1 h2 h3) x y z hx hy hz xy yz
  have hm6 : NoMono6 g := by
    intro a b c d e f ab bc cd de ef ⟨h1, h2, h3, h4⟩
    apply hno6; refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl|rfl); exact ab; exact ab.trans bc; exact ab.trans (bc.trans cd); exact ab.trans (bc.trans (cd.trans de)); exact ab.trans (bc.trans (cd.trans (de.trans ef)))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact bc; exact bc.trans cd; exact bc.trans (cd.trans de); exact bc.trans (cd.trans (de.trans ef))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact cd; exact cd.trans de; exact cd.trans (de.trans ef)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact de; exact de.trans ef),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact ef), Finset.card_singleton]
    · exact fun x hx y hy z hz xy yz => chain_triple hp (chain6_of ab bc cd de ef h1 h2 h3 h4) x y z hx hy hz xy yz
  have hj44 : NoJoined44 g := by
    intro a b c d e f ac cd db ae ef fb ⟨t1, t2, f1, f2⟩
    apply hnj; left
    refine ⟨a, b, {a, e, f, b}, {a, c, d, b}, ac.trans (cd.trans db), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ae | exact le_of_lt (ae.trans ef) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt ac | exact le_of_lt (ac.trans cd),
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (ae.trans (ef.trans fb)) | exact le_of_lt db | exact le_of_lt (cd.trans db)⟩
    · exact chain4_of ae ef fb f1 f2
    · exact chain4_of ac cd db t1 t2
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ae; exact ae.trans ef; exact ae.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact ac; exact ac.trans cd; exact ac.trans (cd.trans db)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact cd; exact cd.trans db),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact db), Finset.card_singleton]
  have hj53 : NoJoined53 g := by
    intro a b x d e f ax xb ad de ef fb ⟨t1, f1, f2, f3⟩
    apply hnj; right
    refine ⟨a, b, {a, d, e, f, b}, {a, x, b}, ax.trans xb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact ⟨by first | exact le_rfl | exact le_of_lt ad | exact le_of_lt (ad.trans de) | exact le_of_lt (ad.trans (de.trans ef)) | exact le_of_lt (ax.trans xb) | exact le_of_lt ax,
               by first | exact le_rfl | exact le_of_lt fb | exact le_of_lt (ef.trans fb) | exact le_of_lt (de.trans (ef.trans fb)) | exact le_of_lt (ax.trans xb) | exact le_of_lt xb⟩
    · exact chain5_of ad de ef fb f1 f2 f3
    · exact chain3_of ax xb t1
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl|rfl); exact ad; exact ad.trans de; exact ad.trans (de.trans ef); exact ad.trans (de.trans (ef.trans fb))),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl|rfl); exact de; exact de.trans ef; exact de.trans (ef.trans fb)),
          card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl|rfl); exact ef; exact ef.trans fb),
          card_cons (by simp only [Finset.mem_singleton]; rintro x rfl; exact fb), Finset.card_singleton]
    · rw [card_cons (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro y (rfl|rfl); exact ax; exact ax.trans xb),
          card_cons (by simp only [Finset.mem_singleton]; rintro y rfl; exact xb), Finset.card_singleton]
  have hanc : Anchors g := ⟨hy0.1, hy0.2, hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2, hy2.1, hy2.2, hy3.1, hy3.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc


end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_case4Proof
