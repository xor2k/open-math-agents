import OMAStatements.S_mo_352072
import Mathlib.Tactic

open OMA.S_mo_352072

namespace ShapProof

variable {k : Type*} [CommRing k] {n : ℕ} (A : Fin n → Fin n → k)

private lemma evAppend (f : Word n → k) (x y : FreeComb k n) :
    evalComb f (x ++ y) = evalComb f x + evalComb f y := by
  induction x with
  | nil => simp [evalComb]
  | cons p xs ih => simp [evalComb, ih, add_assoc]

private lemma evScale (f : Word n → k) (c : k) (x : FreeComb k n) :
    evalComb f (scaleComb c x) = c * evalComb f x := by
  unfold scaleComb
  induction x with
  | nil => simp [evalComb]
  | cons p xs ih => simp [evalComb, ih, mul_add, mul_assoc]

private lemma evCons (f : Word n → k) (i : Fin n) (x : FreeComb k n) :
    evalComb f (consComb i x) = evalComb (fun w => f (i :: w)) x := by
  unfold consComb
  induction x with
  | nil => rfl
  | cons p xs ih => simp [evalComb, ih]

private lemma evZero (f : Word n → k) (x : FreeComb k n)
    (h : ∀ p ∈ x, f p.2 = 0) : evalComb f x = 0 := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rw [evalComb, h p List.mem_cons_self, mul_zero, zero_add]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

private lemma lowerLen (q : Fin n) :
    ∀ w : Word n, ∀ p ∈ lowerWord A q w, p.2.length + 1 = w.length
  | [], _, hp => by simp [lowerWord] at hp
  | [_], _, hp => by simp [lowerWord] at hp
  | [i, j], p, hp => by
    rw [lowerWord, List.mem_append] at hp
    rcases hp with h | h <;> split at h <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst p <;> rfl
  | i :: j :: a :: u, p, hp => by
    rw [lowerWord, List.mem_append] at hp
    case x_1 => simp
    rcases hp with h | h
    · split at h
      · rw [List.mem_singleton] at h
        subst p
        rfl
      · contradiction
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact congrArg Nat.succ (lowerLen q (j :: a :: u) b hb)

private lemma graded :
    ∀ u w : Word n, u.length ≠ w.length → shapWord A u w = 0
  | [], _, _ => rfl
  | [i], w, h => by
    rcases w with _ | ⟨j, _ | ⟨a, v⟩⟩
    · rfl
    · exact absurd rfl h
    · rfl
  | i :: m :: u, w, h => by
    rw [shapWord]
    apply evZero
    intro p hp
    apply graded (m :: u) p.2
    intro e
    exact h ((congrArg Nat.succ e).trans (lowerLen A i w p hp))

private lemma adj (i m : Fin n) (u : Word n) (x : FreeComb k n) :
    shapComb A (i :: m :: u) x = shapComb A (m :: u) (lower A i x) := by
  unfold shapComb
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rw [evalComb, lower, evAppend, evScale, ih, shapWord]

private lemma radical (x : FreeComb k n) (hx : ∀ p ∈ x, 2 ≤ p.2.length) :
    InRadical A x ↔ ∀ j : Fin n, InRadical A (lower A j x) := by
  constructor
  · intro h j v
    cases v with
    | nil => exact evZero (shapWord A []) _ (fun _ _ => rfl)
    | cons m u => exact (adj A j m u x).symm.trans (h _)
  · intro h v
    rcases v with _ | ⟨j, _ | ⟨m, u⟩⟩
    · exact evZero (shapWord A []) _ (fun _ _ => rfl)
    · apply evZero
      intro p hp
      exact graded A [j] p.2 (ne_of_lt (hx p hp))
    · exact (adj A j m u x).trans (h j _)

private lemma gram {d : ℕ} (ws : Fin d → Word n)
    (hg : ∀ c : Fin d → k,
      (∀ s : Fin d, finSum (fun r => c r * shapWord A (ws s) (ws r)) = 0) →
      ∀ r : Fin d, c r = 0)
    (c : Fin d → k) (hc : InRadical A (finComb c ws)) : ∀ r, c r = 0 := by
  apply hg c
  intro s
  refine Eq.trans ?_ (hc (ws s))
  unfold finSum shapComb finComb
  induction List.finRange d with
  | nil => rfl
  | cons r rs ih => simp [evalComb, ih]

private lemma sameLower (i q : Fin n) (r : ℕ) (f : Word n → k)
    (h : r = 0 ∨ f (List.replicate (r + 1) i) = 0) :
    evalComb f (lowerWord A q (List.replicate (r + 2) i)) = 0 := by
  induction r generalizing f with
  | zero =>
    by_cases e : q = i <;> simp [List.replicate_succ, lowerWord, e, evalComb]
  | succ r ih =>
    have hz := h.resolve_left (Nat.succ_ne_zero _)
    change evalComb f (lowerWord A q (i :: i :: i :: List.replicate r i)) = 0
    rw [lowerWord, evAppend, evCons]
    case x_1 => simp
    have ht := ih (fun w => f (i :: w)) (Or.inr hz)
    simp only [List.replicate_succ] at ht
    rw [ht]
    change f (i :: i :: List.replicate r i) = 0 at hz
    split <;> simp [evalComb, hz]

private lemma same (i : Fin n) (r : ℕ) (u : Word n) :
    shapWord A u (List.replicate (r + 2) i) = 0 := by
  induction r generalizing u with
  | zero =>
    rcases u with _ | ⟨q, _ | ⟨b, v⟩⟩
    · rfl
    · rfl
    · exact sameLower A i q 0 (shapWord A (b :: v)) (Or.inl rfl)
  | succ r ih =>
    rcases u with _ | ⟨q, _ | ⟨b, v⟩⟩
    · rfl
    · rfl
    · exact sameLower A i q (r + 1) (shapWord A (b :: v)) (Or.inr (ih _))

private lemma step (q i j : Fin n) (r : ℕ) :
    lowerWord A q (serrePower (r + 2) i j) =
      (if q = i then [(-rootPair A i (serrePower (r + 1) i j), serrePower (r + 1) i j)]
       else []) ++ consComb i (lowerWord A q (serrePower (r + 1) i j)) := by
  cases r <;> rfl

private lemma weight (i j : Fin n) (m : ℕ) (hd : A i i = 2) (ha : A i j = -(m : k))
    (r : ℕ) : rootPair A i (serrePower r i j) = (r : k) * 2 - m := by
  induction r with
  | zero => simp [serrePower, rootPair, ha]
  | succ r ih =>
    change rootPair A i (i :: serrePower r i j) = _
    rw [rootPair, hd, ih, Nat.cast_succ]
    ring

private lemma lowerI (i j : Fin n) (m : ℕ) (hne : i ≠ j) (hd : A i i = 2)
    (ha : A i j = -(m : k)) (r : ℕ) (f : Word n → k) :
    evalComb f (lowerWord A i (serrePower (r + 1) i j)) =
      ((r + 1 : k) * ((m : k) - r)) * f (serrePower r i j) := by
  induction r generalizing f with
  | zero => simp [serrePower, lowerWord, hne, ha, evalComb]
  | succ r ih =>
    rw [step, if_pos rfl, evAppend, evCons, ih, weight A i j m hd ha]
    rw [evalComb, evalComb, Nat.cast_succ]
    change _ + _ * f (serrePower (r + 1) i j) = _
    ring

private lemma lowerOther (i j q : Fin n) (hne : q ≠ i) (r : ℕ) :
    lowerWord A q (serrePower (r + 1) i j) =
      if q = j then [(A j i, List.replicate (r + 1) i)] else [] := by
  induction r with
  | zero => simp [serrePower, lowerWord, hne]
  | succ r ih =>
    rw [step, if_neg hne, List.nil_append, ih]
    split <;> rfl

private lemma serre (hs : ∀ p q, A p q = A q p) (i j : Fin n) (m : ℕ)
    (hne : i ≠ j) (hd : A i i = 2) (ha : A i j = -(m : k)) :
    InRadical A [(1, serrePower (m + 1) i j)] := by
  apply (radical A _ (by simp [serrePower])).mpr
  intro q u
  rw [shapComb, lower, lower, List.append_nil, evScale, one_mul]
  by_cases e : q = i
  · subst q
    rw [lowerI A i j m hne hd ha]
    simp
  · rw [lowerOther A i j q e]
    split
    · cases m with
      | zero => simp [evalComb, hs j i, ha]
      | succ r => simp [evalComb, same A i r u]
    · rfl

private lemma symmetric (a : ℤ) (p q : Fin 2) : cartan2 a p q = cartan2 a q p := by
  simp only [cartan2, eq_comm (a := p) (b := q)]

private lemma jacobi :
    InRadical (cartan2 (-3)) [(1, [0, 1, 0, 1]), (-1, [1, 0, 0, 1])] := by
  intro v
  by_cases h : v.length = 4
  · obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp h
    have test : ∀ a b c d : Fin 2,
        shapComb (cartan2 (-3)) [a, b, c, d] [(1, [0, 1, 0, 1]), (-1, [1, 0, 0, 1])] = 0 := by
      decide
    exact test a b c d
  · rw [shapComb, evalComb, evalComb, evalComb,
        graded _ v [0, 1, 0, 1] h, graded _ v [1, 0, 0, 1] h]
    simp

end ShapProof

open ShapProof

theorem OMA.solution : type_of% @OMA.S_mo_352072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ n A
    exact ⟨graded A, adj A, radical A⟩
  · intro k _ n d A ws
    exact gram A ws
  · intro k _ n A
    constructor
    · intro i r v
      rw [shapComb, evalComb, same A i r v, evalComb, mul_zero, zero_add]
    · intro hs i j m hne hd ha
      exact ⟨fun r u => lowerI A i j m hne hd ha r (shapWord A u),
        serre A hs i j m hne hd ha⟩
  · let x : Word 2 := [0, 0, 1, 0, 1]
    let y : Word 2 := [1, 0, 0, 0, 1]
    let B := shapWord (cartan2 (-3))
    have hxx : B x x = 288 := by decide +revert
    have hxy : B x y = 144 := by decide +revert
    have hyx : B y x = 144 := by decide +revert
    have hyy : B y y = 252 := by decide +revert
    refine ⟨by decide, ?_, by decide, ?_, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, jacobi, hxx, hxy, hyx, hyy, ?_⟩
    · exact serre (cartan2 (-1)) (symmetric _) 0 1 1 (by decide) (by decide) (by decide)
    · exact serre (cartan2 (-2)) (symmetric _) 0 1 2 (by decide) (by decide) (by decide)
    · intro c hc
      have hx := hc x
      have hy := hc y
      change c 0 * B x x + (c 1 * B x y + 0) = 0 at hx
      change c 0 * B y x + (c 1 * B y y + 0) = 0 at hy
      rw [hxx, hxy] at hx
      rw [hyx, hyy] at hy
      omega
