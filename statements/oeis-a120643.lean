import Mathlib

/-!
# A120643: Table T(n,k) = number of fractal initial sequences (where new values are successive integers) of length n whose last term is k.

Source: https://oeis.org/A120643
Credit: @xor2k

Franklin T. Adams-Watters (Aug 17 2006), in the comment of A120643:
  Conjecture: column 1 of this array is A007059.

A007059: Number of balanced ordered trees with n nodes (offset 0).

Conventions:
* A finite sequence is a `List ℕ`. Following the comment of the entry, `firsts s` is the list of
  first instances of the values of `s` (in order of position) and `repeats s` is what remains
  after removing the first instance of each value. A fractal initial sequence (with new values
  successive integers) is a list whose first instances are 1, 2, 3, ... in this order and whose
  `repeats` is an initial segment (prefix) of the list itself, exactly as in the comment.
  T(n,k) is the number of such lists of length n whose last term is k (offset 1, 1 <= k <= n).
* Column 1 is T(n,1) for n >= 1, the offset of the table.
* An ordered tree is a rooted tree in which the children of every node are linearly ordered:
  the nested inductive type `OrdTree` with one constructor taking the list of subtrees. The number
  of nodes is `size`. Reading choice (review flag): balanced means that all leaves lie at the
  same depth (`LeavesAt d t`: every leaf of t has depth d, the root having depth 0), which is the
  reading matching the comment of A007059 on Dyck paths with all peaks at the same height.
  A007059(n) is the number of balanced ordered trees with n nodes; there is none for n = 0,
  matching a(0) = 0.

Numerical check (Python copies of the definitions): the literal definition of fractal initial
sequences, by brute force over all lists with entries 0..n, gives the rows of the table for
n <= 7; for n <= 12 the generation by binary choices described in the comment (checked to agree
with the literal definition for n <= 7) gives the table rows 1..12, compared with DATA: identical
for all 78 terms. Counting balanced ordered trees directly gives 1, 1, 2, 3, 5, 8, 14, 24, 43, 77,
140, 256, 472, 874 for n = 1..14, identical with DATA of A007059. T(n,1) = A007059(n) was checked
for n <= 21.
-/

namespace OMA.S_oeis_a120643

/-- First instances of the values of a list, given the values already seen. -/
def firsts : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | seen, x :: xs => if x ∈ seen then firsts seen xs else x :: firsts (x :: seen) xs

/-- The list after removing the first instance of every value, given the values already seen. -/
def repeats : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | seen, x :: xs => if x ∈ seen then x :: repeats seen xs else repeats (x :: seen) xs

/-- Fractal initial sequence whose new values are the successive integers 1, 2, 3, ... -/
def IsFractalInitial (s : List ℕ) : Prop :=
  firsts [] s = List.range' 1 (firsts [] s).length ∧ repeats [] s <+: s

/-- T(n,k): fractal initial sequences of length n whose last term is k. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {s : List ℕ | s.length = n ∧ IsFractalInitial s ∧ s.getLast? = some k}

/-- Ordered (plane) rooted trees: a node with an ordered list of subtrees. -/
inductive OrdTree where
  | node : List OrdTree → OrdTree

mutual
/-- Number of nodes of an ordered tree. -/
def OrdTree.size : OrdTree → ℕ
  | .node l => 1 + OrdTree.sizeList l
/-- Total number of nodes of a list of ordered trees. -/
def OrdTree.sizeList : List OrdTree → ℕ
  | [] => 0
  | t :: l => OrdTree.size t + OrdTree.sizeList l
end

mutual
/-- `LeavesAt t d`: every leaf of t is at depth d (the root has depth 0). -/
def OrdTree.LeavesAt : OrdTree → ℕ → Prop
  | .node [], d => d = 0
  | .node (t :: l), d => d ≠ 0 ∧ OrdTree.LeavesAtList (t :: l) (d - 1)
/-- Every tree of the list has all its leaves at depth d. -/
def OrdTree.LeavesAtList : List OrdTree → ℕ → Prop
  | [], _ => True
  | t :: l, d => OrdTree.LeavesAt t d ∧ OrdTree.LeavesAtList l d
end

/-- A balanced ordered tree: all leaves at the same depth. -/
def OrdTree.Balanced (t : OrdTree) : Prop := ∃ d, t.LeavesAt d

/-- A007059 (offset 0): number of balanced ordered trees with n nodes. -/
noncomputable def A007059 (n : ℕ) : ℕ :=
  Set.ncard {t : OrdTree | t.size = n ∧ t.Balanced}

/-- Adams-Watters' conjecture: column 1 of the table A120643 is A007059. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T n 1 = A007059 n := by
  sorry

end OMA.S_oeis_a120643
