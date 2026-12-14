import OMAStatements.S_mo_127478
import Mathlib
open OMA.S_mo_127478
namespace QV
lemma total {K : Type} [CommRing K] (m : ℕ) (f : Fin m → K) :
    finSum m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma row (i m : ℕ) :
    finSum m (fun j => (if i = j.val then 2 else
      if i + 1 = j.val ∨ j.val + 1 = i then -1 else 0 : ℤ) * (j.val + 1 : ℤ)) =
    if m = i then -(i : ℤ) else if m = i+1 then (i : ℤ)+2 else 0 := by
  induction m with
  | zero => simp [finSum]; omega
  | succ m ih =>
    rw [finSum]
    dsimp only
    rw [ih]
    split_ifs <;> omega

lemma eqA (n : ℕ) (i : Fin (n-1)) :
    finSum (n-1) (fun j => cartanA (n-1) i j * dimVecA n j) = frameVecA n i := by
  unfold cartanA dimVecA frameVecA
  rw [row]
  split_ifs <;> omega

lemma dimA (n : ℕ) (hn : 2 ≤ n) :
    nakajimaDim (cartanA (n-1)) (dimVecA n) (frameVecA n) = (n : ℤ) * (n-1) := by
  unfold nakajimaDim
  simp only [eqA]
  rw [total]
  let k : Fin (n-1) := ⟨n-2, by omega⟩
  rw [Finset.sum_eq_single k]
  · simp [frameVecA, dimVecA, k, show n-2+2 = n by omega,
      Nat.cast_sub hn]
    ring
  · intro j _ hj
    have h : j.val + 2 ≠ n := by
      intro e
      apply hj
      ext
      dsimp [k]
      omega
    simp [frameVecA, h]
  · simp

section
variable {K : Type} [CommRing K] {a b c d : ℕ}

lemma assoc (A : Fin a → Fin b → K) (B : Fin b → Fin c → K)
    (C : Fin c → Fin d → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, total, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma mv (A : Fin a → Fin b → K) (B : Fin b → Fin c → K) (x : Fin c → K) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  simp only [matVec, matMul, total, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma ident (A : Fin a → Fin b → K) : matMul (matOne a) A = A := by
  funext i j
  simp [matMul, matOne, total, ← Fin.ext_iff]

lemma zl (A : Fin b → Fin c → K) :
    matMul (fun (_ : Fin a) _ => 0) A = fun _ _ => 0 := by
  funext i j
  simp [matMul, total]

lemma zr (A : Fin a → Fin b → K) :
    matMul A (fun _ (_ : Fin c) => 0) = fun _ _ => 0 := by
  funext i j
  simp [matMul, total]

end

lemma sqBound (x k : ℕ) (h : x ≤ k) : (x : ℤ)^2 ≤ (k : ℤ) * x := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma sqLower (x k : ℕ) (h : k ≤ x) : (k : ℤ)^2 ≤ (x : ℤ)^2 := by
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _

set_option maxHeartbeats 1500000 in
lemma uniqueD (v w : Fin 4 → ℕ)
    (h : ∀ i, finSum 4 (fun j => cartanD4 i j * (v j : ℤ)) = (w i : ℤ))
    (e : nakajimaDim cartanD4 (fun i => (v i : ℤ)) (fun i => (w i : ℤ)) = 24) :
    v 0 = 6 ∧ v 1 = 4 ∧ v 2 = 4 ∧ v 3 = 4 ∧
    w 0 = 0 ∧ w 1 = 2 ∧ w 2 = 2 ∧ w 3 = 2 := by
  unfold nakajimaDim at e
  simp only [h] at e
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [finSum, cartanD4, show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] at h0 h1 h2 h3 e
  have s : w 1 + w 2 + w 3 ≤ v 0 := by omega
  have q : (v 0 : ℤ)^2 + (w 1 : ℤ)^2 + (w 2 : ℤ)^2 + (w 3 : ℤ)^2 = 48 := by
    linear_combination 2 * e + 2 * (v 0 : ℤ) * h0 + (v 0 : ℤ) * (h1 + h2 + h3) - (w 1 : ℤ) * h1 -
      (w 2 : ℤ) * h2 - (w 3 : ℤ) * h3
  have lo : 5 ≤ v 0 := by
    by_contra! hh
    have := sqBound (v 0) 4 (by omega)
    have := sqBound (w 1) 4 (by omega)
    have := sqBound (w 2) 4 (by omega)
    have := sqBound (w 3) 4 (by omega)
    norm_num at *
    omega
  have n1 := sq_nonneg (w 1 : ℤ)
  have n2 := sq_nonneg (w 2 : ℤ)
  have n3 := sq_nonneg (w 3 : ℤ)
  have hi : v 0 ≤ 6 := by
    by_contra! hh
    have := sqLower (v 0) 7 (by omega)
    norm_num at this
    omega
  have b1 : w 1 ≤ 3 := by
    by_contra! hh
    have p := sqLower (v 0) 6 (by omega)
    have r := sqLower (w 1) 4 (by omega)
    norm_num at p r
    omega
  have b2 : w 2 ≤ 3 := by
    by_contra! hh
    have p := sqLower (v 0) 6 (by omega)
    have r := sqLower (w 2) 4 (by omega)
    norm_num at p r
    omega
  have b3 : w 3 ≤ 3 := by
    by_contra! hh
    have p := sqLower (v 0) 6 (by omega)
    have r := sqLower (w 3) 4 (by omega)
    norm_num at p r
    omega
  have six : v 0 = 6 := by
    by_contra ne
    have p := sqBound (v 0) 5 (by omega)
    have x := sqBound (w 1) 3 b1
    have y := sqBound (w 2) 3 b2
    have z := sqBound (w 3) 3 b3
    norm_num at p x y z
    omega
  rw [six] at q
  have x := sqBound (w 1) 2 (by omega)
  have y := sqBound (w 2) 2 (by omega)
  have z := sqBound (w 3) 2 (by omega)
  norm_num at q x y z
  omega

def code (f : Fin 8 → Fin 4 → ℤ) (i : Fin 8) : ℕ :=
  (f i 0 + 2).toNat + 16 * (f i 1 + 2).toNat +
  256 * (f i 2 + 2).toNat + 4096 * (f i 3 + 2).toNat

def tailSum (x : ℕ) := finSum 8 fun k => finSum 8 fun l =>
  if x + code spin8MinusWeight k + code spin8MinusWeight l == 52428 then 1 else 0

def middle (x : ℕ) := finSum 8 fun i => finSum 8 fun j =>
  tailSum (x + code spin8PlusWeight i + code spin8PlusWeight j)

def front (i : Fin 8) := finSum 8 fun j =>
  middle (code vec8Weight i + code vec8Weight j)

set_option maxHeartbeats 6000000 in
lemma computed : finSum 8 front = 4960 := by decide +kernel

def valid (f : Fin 8 → Fin 4 → ℤ) := ∀ i,
  (code f i : ℤ) = 8738 + f i 0 + 16 * f i 1 + 256 * f i 2 + 4096 * f i 3 ∧
  ∀ c, -2 ≤ f i c ∧ f i c ≤ 2

lemma okV : valid vec8Weight := by unfold valid; decide +kernel
lemma okP : valid spin8PlusWeight := by unfold valid; decide +kernel
lemma okM : valid spin8MinusWeight := by unfold valid; decide +kernel

lemma digits (a b c d : ℤ) (ha : -12 ≤ a ∧ a ≤ 12)
    (hb : -12 ≤ b ∧ b ≤ 12) (hc : -12 ≤ c ∧ c ≤ 12) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ↔
      a + 16*b + 256*c + 4096*d = 0 := by
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    decide
  · intro h
    have h1 : b + 16*c + 256*d = 0 := by omega
    have h2 : c + 16*d = 0 := by omega
    omega

lemma count : tensorZeroWeightMultD4 = 4960 := by
  rw [← computed]
  unfold tensorZeroWeightMultD4
  unfold front middle tailSum
  apply congrArg (finSum 8)
  funext i
  apply congrArg (finSum 8)
  funext j
  apply congrArg (finSum 8)
  funext k
  apply congrArg (finSum 8)
  funext l
  apply congrArg (finSum 8)
  funext m
  apply congrArg (finSum 8)
  funext n
  let s := fun c => vec8Weight i c + vec8Weight j c + spin8PlusWeight k c +
    spin8PlusWeight l c + spin8MinusWeight m c + spin8MinusWeight n c
  have bound (c) : -12 ≤ s c ∧ s c ≤ 12 := by
    dsimp [s]
    have := (okV i).2 c
    have := (okV j).2 c
    have := (okP k).2 c
    have := (okP l).2 c
    have := (okM m).2 c
    have := (okM n).2 c
    omega
  apply if_congr _ rfl rfl
  change (s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0) ↔ _
  rw [digits _ _ _ _ (bound 0) (bound 1) (bound 2), beq_iff_eq,
    ← Nat.cast_inj (R := ℤ)]
  simp only [Nat.cast_add, (okV i).1, (okV j).1, (okP k).1, (okP l).1,
    (okM m).1, (okM n).1, s]
  omega

end QV
open QV

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_127478.main := by
  refine ⟨fun n hn => ⟨eqA n, dimA n hn⟩, ?_, ?_, by decide +kernel,
    ⟨by decide +kernel, ?_⟩, uniqueD, count, ?_⟩
  · intro K _ B S j i h
    obtain ⟨hs, hi⟩ := h
    dsimp only [springerEndo]
    have f : matMul (matMul j i) j = matMul (matMul j B) S := by
      rw [assoc, hi, assoc]
    have g : matMul (matMul j i) (matMul j B) = fun _ _ => 0 := by
      rw [← assoc, f, assoc, hs, zr]
    refine ⟨?_, ?_, mv j i, ?_, ?_⟩
    · intro u
      rw [← mv, g]
      funext r
      simp [matVec, total]
    · intro v
      rw [← mv, f, mv]
    · rw [← assoc (matMul j i) j i, f, assoc (matMul j B) S i,
        ← assoc, g, zl]
    · intro a a' b b' ha hb
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [assoc]
        rw [← assoc b' b, hb.2, ident, ← assoc S B, hs, zl, zr]
      · simp only [assoc]
        rw [← assoc a' a, ha.2, ident, ← assoc i j, hi, assoc B]
      · rw [assoc, ← assoc b' b, hb.2, ident]
  · intro K _ x y z
    refine ⟨fun r _ => if r.val = 0 then 1 else 0,
      fun _ c => if c.val = 1 then x else 0,
      fun r c => if r.val = c.val then 1 else 0,
      fun r c => strictUpper3 x y z ⟨r.val, by omega⟩ c, ⟨?_, ?_⟩, ?_⟩ <;>
      funext r c <;> fin_cases r <;> fin_cases c <;>
      norm_num [springerEndo, matMul, finSum, strictUpper3]
  · intro a k v h e
    let w : Fin 4 → ℕ := fun i => if i.val = a.val then k else 0
    have H : singleFrameD4 a k = fun i => (w i : ℤ) := by
      funext i
      simp [singleFrameD4, w]
    rw [H] at h e
    obtain ⟨_, _, _, _, _, u, t, _⟩ := uniqueD v w h e
    have := congrArg Fin.val (show (1 : Fin 4) = 2 by
      apply Fin.ext
      simp only [w] at u t
      split at u <;> split at t <;> omega)
    contradiction
  · rw [count]
    decide
