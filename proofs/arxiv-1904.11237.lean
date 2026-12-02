import OMAStatements.S_arxiv_1904_11237
import Mathlib

namespace OMA.S_arxiv_1904_11237

open FreeGroup

private abbrev Letter := Bool × Bool
private abbrev Word := List Letter

private def flipSign (a : Letter) : Letter := (a.1, !a.2)

-- Read the two generators as positive steps along the horizontal and vertical axes.
private def turn (a b : Letter) : ℤ :=
  if a.1 = b.1 then 0
  else if (!a.1) = (a.2 == b.2) then 1 else -1

private theorem turn_bounds (a b : Letter) : -1 ≤ turn a b ∧ turn a b ≤ 1 := by
  unfold turn
  split <;> (try split) <;> decide

private theorem turn_reverse (a b : Letter) : turn b a = -turn a b := by
  revert a b
  decide

private theorem turn_flip (a b : Letter) : turn (flipSign a) (flipSign b) = turn a b := by
  revert a b
  decide

-- Left turns count positively and right turns negatively.
private def count : Word → ℤ
  | a :: b :: w => turn a b + count (b :: w)
  | _ => 0

private theorem count_snoc (b a : Letter) (w : Word) :
    count (w ++ [b, a]) = count (w ++ [b]) + turn b a := by
  induction w with
  | nil => simp [count]
  | cons x w ih =>
    cases w with
    | nil => simp [count]
    | cons y w =>
      simpa only [List.cons_append, count, add_assoc] using
        congrArg (turn x y + ·) ih

private theorem count_reverse : ∀ w : Word, count w.reverse = -count w
  | [] => by simp [count]
  | [a] => by simp [count]
  | a :: b :: w => by
    calc
      count (a :: b :: w).reverse = count (b :: w).reverse + turn b a := by
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
          count_snoc b a w.reverse
      _ = -count (a :: b :: w) := by
        rw [count_reverse (b :: w), turn_reverse, count]
        omega

private theorem count_flip : ∀ w : Word, count (w.map flipSign) = count w
  | [] => rfl
  | [a] => rfl
  | a :: b :: w => by
    change turn (flipSign a) (flipSign b) + count ((b :: w).map flipSign) =
      turn a b + count (b :: w)
    rw [turn_flip, count_flip (b :: w)]

private theorem count_invRev (w : Word) : count (invRev w) = -count w := by
  have h : invRev w = w.reverse.map flipSign := by
    simp [invRev, flipSign, List.map_reverse]
  rw [h, count_flip, count_reverse]

-- Only the turn at the junction changes under concatenation.
private theorem count_append (u v : Word) :
    |count (u ++ v) - count u - count v| ≤ 1 := by
  induction u with
  | nil => simp [count]
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [count]
      | cons b v =>
        have h := turn_bounds a b
        rw [abs_le]
        simp only [List.cons_append, List.nil_append, count]
        omega
    | cons b u =>
      rw [abs_le] at ih ⊢
      simp only [List.cons_append, count] at ih ⊢
      omega

private theorem compatible_of_ne_flip :
    ∀ a b : Letter, b ≠ flipSign a → a.1 = b.1 → a.2 = b.2 := by
  decide

-- In multiplying reduced words the cancelled suffix and prefix are inverse.
private theorem cancellation (u v : Word) (hu : IsReduced u) (hv : IsReduced v) :
    ∃ p t q : Word, u = p ++ invRev t ∧ v = t ++ q ∧
      reduce (u ++ v) = p ++ q := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    exact ⟨[], [], v, rfl, rfl, by simpa using hv.reduce_eq⟩
  | append_singleton u a ih =>
    cases v with
    | nil =>
      exact ⟨u ++ [a], [], [], by simp, rfl, by simpa using hu.reduce_eq⟩
    | cons b v =>
      have hu' : IsReduced u := List.IsChain.left_of_append hu
      have hv' : IsReduced v := List.IsChain.tail hv
      by_cases hab : b = flipSign a
      · obtain ⟨p, t, q, hp, ht, hr⟩ := ih v hu' hv'
        refine ⟨p, b :: t, q, ?_, by rw [List.cons_append, ← ht], ?_⟩
        · have ha : invRev [b] = [a] := by
            rw [hab]
            simp [invRev, flipSign]
          rw [invRev_cons, ha, ← List.append_assoc, ← hp]
        · rw [← hr]
          apply reduce.Step.eq
          obtain ⟨x, e⟩ := a
          subst b
          simpa only [List.append_assoc, List.singleton_append, flipSign] using
            (Red.Step.not (L₁ := u) (L₂ := v) (x := x) (b := e))
      · have hred : IsReduced ((u ++ [a]) ++ b :: v) := by
          apply List.IsChain.append hu hv
          simpa [List.getLast?_append_cons] using compatible_of_ne_flip a b hab
        exact ⟨u ++ [a], [], b :: v, by simp, rfl, hred.reduce_eq⟩

private def quasimorphism (g : FreeGroup Bool) : ℤ := count g.toWord

private theorem quasimorphism_mul (g h : FreeGroup Bool) :
    |quasimorphism (g * h) - quasimorphism g - quasimorphism h| ≤ 3 := by
  obtain ⟨p, t, q, hg, hh, hr⟩ :=
    cancellation g.toWord h.toWord isReduced_toWord isReduced_toWord
  unfold quasimorphism
  rw [toWord_mul, hr, hg, hh]
  have h₁ := abs_le.mp (count_append p (invRev t))
  have h₂ := abs_le.mp (count_append t q)
  have h₃ := abs_le.mp (count_append p q)
  rw [count_invRev] at h₁
  rw [abs_le]
  omega

private theorem quasimorphism_palindrome (g : FreeGroup Bool) (hg : IsPalindrome g) :
    quasimorphism g = 0 := by
  have h := count_reverse g.toWord
  rw [show g.toWord.reverse = g.toWord from hg] at h
  unfold quasimorphism
  omega

private def commutatorTail : ℕ → Word
  | 0 => []
  | n + 1 => (false, false) :: (true, false) :: (false, true) :: (true, true) ::
      commutatorTail n

-- The word is a power of the commutator followed by the two positive letters.
private def witness (n : ℕ) : Word := (false, true) :: (true, true) :: commutatorTail n

private theorem witness_reduced (n : ℕ) : IsReduced (witness n) := by
  induction n with
  | zero => simp [witness, commutatorTail, isReduced_cons_cons]
  | succ n ih => simpa [witness, commutatorTail, isReduced_cons_cons] using ih

private theorem witness_count (n : ℕ) : count (witness n) = 4 * (n : ℤ) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : count (witness (n + 1)) = 4 + count (witness n) := by
      simp only [witness, commutatorTail, count]
      norm_num [turn]
      omega
    rw [he, ih, Nat.cast_succ]
    omega

private theorem quasimorphism_unbounded (R : ℕ) :
    ∃ g : FreeGroup Bool, 3 * (R : ℤ) < quasimorphism g := by
  refine ⟨mk (witness R), ?_⟩
  rw [quasimorphism, toWord_mk, (witness_reduced R).reduce_eq, witness_count]
  omega

private theorem quasimorphism_prod_le (xs : List (FreeGroup Bool))
    (hpal : ∀ g ∈ xs, IsPalindrome g) :
    quasimorphism xs.prod ≤ 3 * (xs.length : ℤ) := by
  induction xs with
  | nil => simp [quasimorphism, count]
  | cons g xs ih =>
    have hg := quasimorphism_palindrome g (hpal g (by simp))
    have ht := ih (fun h hh => hpal h (List.mem_cons_of_mem _ hh))
    have hmul := (abs_le.mp (quasimorphism_mul g xs.prod)).2
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

end OMA.S_arxiv_1904_11237

open OMA.S_arxiv_1904_11237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_11237.main) := by
  show ¬ HasFiniteDiameter
  rintro ⟨R, hR⟩
  obtain ⟨g, hg⟩ := quasimorphism_unbounded R
  obtain ⟨xs, hp, hpal, hlen⟩ := hR (g, 1)
  let fst := MonoidHom.fst (FreeGroup Bool) (FreeGroup Bool)
  have hprod : (xs.map fst).prod = g := by
    rw [← fst.map_list_prod, hp]
    rfl
  have hbound := quasimorphism_prod_le (xs.map fst) (by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hh
    exact (hpal x hx).1)
  rw [hprod, List.length_map] at hbound
  omega
