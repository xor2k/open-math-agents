import OMAStatements.S_mo_374875
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing

namespace OMA.S_mo_374875.Helper

open scoped BigOperators

private def mulX {r : Nat} (i : Fin r) (f : (Fin r → Nat) → Int) : (Fin r → Nat) → Int :=
  fun α => if α i = 0 then 0 else f (decAt α i)

private def partialOp {r : Nat} (j : Fin r) (f : (Fin r → Nat) → Int) : (Fin r → Nat) → Int :=
  fun α => ((α j + 1 : Nat) : Int) * f (incAt α j)

private theorem eulerOp_eq {r : Nat} (i j : Fin r) (f : (Fin r → Nat) → Int) :
    eulerOp i j f = mulX i (partialOp j f) := rfl

private theorem decAt_decAt {r : Nat} (α : Fin r → Nat) (a c : Fin r) :
    decAt (decAt α a) c = decAt (decAt α c) a := by
  funext p
  simp only [decAt]
  split_ifs <;> rfl

private theorem incAt_incAt {r : Nat} (α : Fin r → Nat) (b d : Fin r) :
    incAt (incAt α b) d = incAt (incAt α d) b := by
  funext p
  simp only [incAt]
  split_ifs <;> rfl

private theorem decAt_incAt_self {r : Nat} (α : Fin r → Nat) (b : Fin r) :
    decAt (incAt α b) b = α := by
  funext p
  by_cases h : p = b <;> simp [decAt, incAt, h]

private theorem decAt_self_add_one {r : Nat} (α : Fin r → Nat) (b : Fin r)
    (hb : α b ≠ 0) : decAt α b b + 1 = α b := by
  simp only [decAt, ↓reduceIte]
  omega

private theorem incAt_decAt_self {r : Nat} (α : Fin r → Nat) (b : Fin r) (hb : α b ≠ 0) :
    incAt (decAt α b) b = α := by
  funext p
  by_cases h : p = b
  · subst p
    simpa only [incAt, ↓reduceIte] using decAt_self_add_one α b hb
  · simp [incAt, decAt, h]

private theorem decAt_incAt_ne {r : Nat} (α : Fin r → Nat) {b c : Fin r} (h : b ≠ c) :
    decAt (incAt α b) c = incAt (decAt α c) b := by
  funext p
  by_cases hb : p = b
  · subst p
    simp [decAt, incAt, h]
  · by_cases hc : p = c <;> simp [decAt, incAt, hb, hc, Ne.symm h]

private theorem mulX_comm {r : Nat} (a c : Fin r) (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    mulX a (mulX c f) α = mulX c (mulX a f) α := by
  by_cases hac : a = c
  · subst c
    rfl
  · simp only [mulX]
    have hc : decAt α a c = α c := by simp [decAt, Ne.symm hac]
    have ha : decAt α c a = α a := by simp [decAt, hac]
    rw [hc, ha]
    split_ifs <;> first | rfl | rw [decAt_decAt]

private theorem partialOp_comm {r : Nat} (b d : Fin r) (f : (Fin r → Nat) → Int) :
    partialOp b (partialOp d f) = partialOp d (partialOp b f) := by
  by_cases hbd : b = d
  · subst d
    rfl
  · funext α
    simp only [partialOp]
    have hd : incAt α b d = α d := by simp [incAt, Ne.symm hbd]
    have hb : incAt α d b = α b := by simp [incAt, hbd]
    rw [hd, hb, incAt_incAt α b d]
    ring

private theorem partialOp_mulX_comm {r : Nat} (b c : Fin r) (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    partialOp b (mulX c f) α = mulX c (partialOp b f) α + (if b = c then f α else 0) := by
  by_cases hbc : b = c
  · subst c
    simp only [↓reduceIte, partialOp, mulX]
    have h1 : incAt α b b ≠ 0 := by simp [incAt]
    rw [if_neg h1, decAt_incAt_self]
    by_cases h0 : α b = 0
    · simp [h0]
    · rw [if_neg h0, incAt_decAt_self α b h0, decAt_self_add_one α b h0]
      push_cast
      ring
  · simp only [if_neg hbc, add_zero, partialOp, mulX]
    have hc : incAt α b c = α c := by simp [incAt, Ne.symm hbc]
    have hb : decAt α c b = α b := by simp [decAt, hbc]
    rw [hc]
    split_ifs
    · simp
    · rw [hb, decAt_incAt_ne α hbc]

private theorem mulX_add_ite {r : Nat} (a : Fin r) (f g : (Fin r → Nat) → Int)
    (P : Prop) [Decidable P] (α : Fin r → Nat) :
    mulX a (fun β => f β + (if P then g β else 0)) α =
      mulX a f α + (if P then mulX a g α else 0) := by
  by_cases hP : P <;> by_cases ha : α a = 0 <;> simp [mulX, hP, ha]

private theorem eulerOp_comp {r : Nat} (a b c d : Fin r) (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    eulerOp a b (eulerOp c d f) α =
      mulX a (mulX c (partialOp b (partialOp d f))) α + (if b = c then eulerOp a d f α else 0) := by
  simp only [eulerOp_eq]
  have h : partialOp b (mulX c (partialOp d f)) =
      fun β => mulX c (partialOp b (partialOp d f)) β + (if b = c then partialOp d f β else 0) :=
    funext (partialOp_mulX_comm b c (partialOp d f))
  rw [h]
  exact mulX_add_ite a (mulX c (partialOp b (partialOp d f))) (partialOp d f) (b = c) α

private theorem eulerOp_diag {r : Nat} (p : Fin r) (f : (Fin r → Nat) → Int) (α : Fin r → Nat) :
    eulerOp p p f α = (α p : Int) * f α := by
  unfold eulerOp
  split_ifs with h
  · simp [h]
  · rw [incAt_decAt_self α p h, decAt_self_add_one α p h]

private theorem finNatSum_eq (r : Nat) (f : Fin r → Nat) :
    finNatSum r f = ∑ i : Fin r, f i := by
  induction r with
  | zero => simp [finNatSum]
  | succ r ih =>
    rw [finNatSum, Fin.sum_univ_castSucc, ih]
    rfl

private theorem finIntSum_eq (r : Nat) (f : Fin r → Int) :
    finIntSum r f = ∑ i : Fin r, f i := by
  induction r with
  | zero => simp [finIntSum]
  | succ r ih =>
    rw [finIntSum, Fin.sum_univ_castSucc, ih]
    rfl

private theorem finNatSum_incAt {r : Nat} (α : Fin r → Nat) (j : Fin r) :
    finNatSum r (incAt α j) = finNatSum r α + 1 := by
  have h : incAt α j = fun i => α i + if i = j then 1 else 0 := by
    funext i
    by_cases hi : i = j <;> simp [incAt, hi]
  rw [h, finNatSum_eq, finNatSum_eq, Finset.sum_add_distrib]
  simp

private theorem part1_proof : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r a b c d f α
    rw [eulerOp_comp a b c d f α, eulerOp_comp c d a b f α,
      mulX_comm a c, partialOp_comm b d]
    by_cases h : a = d
    · simp only [if_pos h, if_pos h.symm]
      ring
    · simp only [if_neg h, if_neg (Ne.symm h)]
      ring
  · intro r i j k l f α
    rw [eulerOp_comp k i l j f α, eulerOp_comp l i k j f α, mulX_comm k l]
    ring
  · intro r f α
    simp only [finIntSum_eq, eulerOp_diag, finNatSum_eq, Nat.cast_sum, Finset.sum_mul]
  · intro r n i j f hf α hα
    unfold eulerOp
    split_ifs with hi
    · rfl
    · have hsum : finNatSum r (incAt (decAt α i) j) = finNatSum r α := by
        rw [finNatSum_incAt, ← finNatSum_incAt (decAt α i) i, incAt_decAt_self α i hi]
      rw [hf _ (hsum ▸ hα), mul_zero]

private abbrev toRing (A : AssocRing) : Ring A.R := by
  letI : Zero A.R := ⟨A.zero⟩
  letI : One A.R := ⟨A.one⟩
  letI : Add A.R := ⟨A.add⟩
  letI : Neg A.R := ⟨A.neg⟩
  letI : Mul A.R := ⟨A.mul⟩
  exact Ring.ofMinimalAxioms
    (add_assoc := A.add_assoc)
    (zero_add := A.zero_add)
    (neg_add_cancel := fun a => by
      change A.add (A.neg a) a = A.zero
      rw [A.add_comm, A.add_neg])
    (mul_assoc := A.mul_assoc)
    (one_mul := A.one_mul)
    (mul_one := A.mul_one)
    (left_distrib := A.left_distrib)
    (right_distrib := A.right_distrib)

private theorem rSub_eq (A : AssocRing) (a b : A.R) :
    let _ : Ring A.R := toRing A
    rSub A a b = a - b := by
  let _ : Ring A.R := toRing A
  exact (sub_eq_add_neg a b).symm

private theorem rNatMul_eq (A : AssocRing) (n : Nat) (x : A.R) :
    let _ : Ring A.R := toRing A
    rNatMul A n x = (n : A.R) * x := by
  let _ : Ring A.R := toRing A
  induction n with
  | zero =>
    change (0 : A.R) = (0 : A.R) * x
    rw [zero_mul]
  | succ n ih =>
    change rNatMul A n x + x = ((n + 1 : Nat) : A.R) * x
    rw [ih, Nat.cast_succ, add_mul, one_mul]

private theorem rFinSum_eq (A : AssocRing) (r : Nat) (f : Fin r → A.R) :
    let _ : Ring A.R := toRing A
    rFinSum A r f = ∑ i : Fin r, f i := by
  let _ : Ring A.R := toRing A
  induction r with
  | zero =>
    change (0 : A.R) = ∑ i : Fin 0, f i
    simp
  | succ r ih =>
    change rFinSum A r (fun i => f i.castSucc) + f (Fin.last r) =
      ∑ i : Fin (r + 1), f i
    rw [Fin.sum_univ_castSucc, ih]

private theorem part2_proof : Part2 := by
  intro A m n e hEul hMin
  let _ : Ring A.R := toRing A
  simp only [rFinSum_eq, rNatMul_eq] at hEul ⊢
  change (∑ p : Fin (m + 1), e p p) = (n : A.R) * 1 at hEul
  rw [mul_one] at hEul
  change (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), e a b * e b a) =
    ((n * (n + m) : Nat) : A.R) * 1
  rw [mul_one]
  have hmul_eq (a b : Fin (m + 1)) : e a b * e b a =
      e b b * e a a + e a a - (if b = a then e a a else 0) := by
    have hm := hMin a b b a
    simp only [rSub_eq, ↓reduceIte] at hm
    change e a b * e b a - e b b * e a a =
      e a a - (if b = a then e b a else (0 : A.R)) at hm
    have hba : (if b = a then e b a else (0 : A.R)) = (if b = a then e a a else 0) := by
      split_ifs with h
      · rw [h]
      · rfl
    rw [hba] at hm
    calc
      _ = (e a a - (if b = a then e a a else 0)) + e b b * e a a :=
        sub_eq_iff_eq_add.mp hm
      _ = _ := by abel
  have hinner (a : Fin (m + 1)) :
      (∑ b : Fin (m + 1), e a b * e b a) = ((n : A.R) + (m : A.R)) * e a a := by
    simp_rw [hmul_eq a]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hEul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ a), Nat.cast_succ]
    noncomm_ring
  simp_rw [hinner]
  rw [← Finset.mul_sum, hEul, Nat.cast_mul, Nat.cast_add]
  exact ((Nat.cast_commute n ((n : A.R) + (m : A.R))).eq).symm

private theorem part3_proof : Part3 := by
  intro A n e00 e01 e10 e11 hcomm h1 h2
  let _ : Ring A.R := toRing A
  have hmul (x y : A.R) : A.mul x y = x * y := rfl
  have hadd (x y : A.R) : A.add x y = x + y := rfl
  change e00 * e11 = e11 * e00 at hcomm
  simp only [rSub_eq, rNatMul_eq, hmul, hadd] at h1 h2 ⊢
  change e00 + e11 = (n : A.R) * 1 at h2
  rw [mul_one] at h2
  change (4 : A.R) * (e00 * e11 - e10 * e01 + e11) =
    ((n * (n + 2) : Nat) : A.R) * 1 -
      ((e00 - e11) * (e00 - e11) + 2 * (e01 * e10 + e10 * e01))
  rw [mul_one]
  have he01 : e01 * e10 = (e00 - e11) + e10 * e01 := sub_eq_iff_eq_add.mp h1
  have hsum : (e00 + e11) * (e00 + e11) + 2 * (e00 + e11) =
      ((n * (n + 2) : Nat) : A.R) := by
    rw [h2]
    push_cast
    noncomm_ring
  rw [← hsum, he01]
  noncomm_ring [hcomm]

private theorem symMat_square {r : Nat} (x ξ : Fin r → Int) (a b : Fin r) :
    finIntSum r (fun p => symMat x ξ a p * symMat x ξ p b) =
      finIntSum r (fun p => symMat x ξ p p) * symMat x ξ a b := by
  simp only [finIntSum_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  unfold symMat
  ring

private theorem part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r x ξ i j k l
    unfold symMat
    ring
  · exact fun _ => symMat_square
  · intro r x ξ htr a b
    rw [symMat_square, htr, zero_mul]

end OMA.S_mo_374875.Helper

theorem OMA.solution : type_of% @OMA.S_mo_374875.main :=
  ⟨OMA.S_mo_374875.Helper.part1_proof,
   OMA.S_mo_374875.Helper.part2_proof,
   OMA.S_mo_374875.Helper.part3_proof,
   OMA.S_mo_374875.Helper.part4_proof⟩
