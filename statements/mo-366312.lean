import Mathlib

/-!
# The edge precoloring extension problem for complete graphs (uniqueness half)

Source: https://mathoverflow.net/questions/366312
Credit: @xor2k

Posing sentences (quoted from the question):
'Can the above be always done if the colors I fix follow the same pattern for all even order
complete graphs?' and 'And, if the completion exists, would the completion be unique?'

The pattern, as the post defines it for even n with k = n/2 and colours 1, ..., n-1 (rows i,
columns j, 1-based, below the leading diagonal; the precolouring is symmetric):
'i) the last k-1 subdiagonals are actually taken from a canonical n-edge coloring of the
complete graph on n-1 vertices, where n is even. By canonical, I mean the commutative
idempotent anti-circulant latin square.'
'ii) The k-th subdiagonal just consists of entries in the pattern 1-2-3- so on and takes into
account the previous entries to create an appropriate entry. Like in the example above the
last diagonal I took was 1-2-3-6. It could also have been 1-2-3-7.'

Only the second question (uniqueness of a completion, when one exists) is stated here. The
first question (does a completion always exist) is NOT stated: its answer depends on which
admissible k-th subdiagonal is taken (with the greedy choice below there is no completion for
n = 4 and n = 6, while n = 6 with the subdiagonal 1-2-5 is completable), so it has no single
faithful reading.

Reading choices:
* Vertices are 0, ..., n-1 here (0-based); in the 1-based numbering of the post, cell (i, j)
  with i > j lies on subdiagonal i - j. 'The last k-1 subdiagonals' are i - j >= k + 1, the
  'k-th subdiagonal' is i - j = k (in the K_8 example: 1-2-3-6 at (5,1),(6,2),(7,3),(8,4)).
* Canonical anti-circulant colouring of K_(n-1) (1-based a, b): the colour (a + b)/2 mod n-1,
  residue 0 read as n-1; since 2 * (n/2) = n = 1 mod n-1, this is (a + b) * (n/2) mod n-1
  (function anti). For n = 8 it reproduces the 7 x 7 matrix of the post. Part i) is the
  K_(n-1) square shifted down one row: 1-based cell (i, j) gets anti (i-1) j, which is
  anti i (j+1) in 0-based indices; this reproduces the K_8 precolouring of the post.
* Part ii) is read as the greedy rule: each entry of the k-th subdiagonal is the least colour
  larger than the previous entry (the first entry: at least 1) that does not occur at either
  endpoint among the part i) entries (entries of the k-th subdiagonal share no endpoint). This
  gives 1-2-3-6 for n = 8, the choice the post made, and 1-2-3-4-7 for n = 10. The post also
  allows other choices (1-2-3-7); the greedy choice is admissible under every reading, so the
  claim for the greedy precolouring is the weakest form of the claim, and refuting it refutes
  every reading.
* Note: the post says it fixes k(k+2)/2 colours, but k subdiagonals hold k(k+1)/2 cells (10 for
  n = 8, as in the example); the example is followed.
* A proper completion is a symmetric matrix c (diagonal ignored) with off-diagonal entries in
  1, ..., n-1 and no colour repeated in a row (a proper (n-1)-edge colouring of K_n), which
  agrees with the precolouring below the diagonal (and so, by symmetry, above it).
* 'Unique' means any two completions agree on every off-diagonal cell; all even n >= 2.

Numeric check (python, mirroring these definitions): the K_7 square and the K_8 precolouring
of the post are reproduced, the post's K_8 completion satisfies the conditions, and for n = 10
the precolouring is exactly the one in answer 366440.

Disclosure: answer 366440 (not accepted) already gives, for n = 10 and this precolouring, two
different completions (and says there are 77; a SAT count with these definitions gives 231).
Answer 366447 (not accepted) answers a broader reading. The dump ends April 2024; later answers
were not available.
-/

namespace OMA.S_mo_366312

/-- Proper edge colouring of K_n with colours 1, ..., n-1, as a symmetric matrix. -/
def IsProperColouring (n : ℕ) (c : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j : Fin n, i ≠ j → c i j = c j i) ∧
  (∀ i j : Fin n, i ≠ j → 1 ≤ c i j ∧ c i j ≤ n - 1) ∧
  (∀ i j l : Fin n, i ≠ j → i ≠ l → j ≠ l → c i j ≠ c i l)

/-- The canonical anti-circulant colouring of K_(n-1) (1-based a, b): (a + b)/2 mod n-1,
with residue 0 read as n-1. -/
def anti (n a b : ℕ) : ℕ :=
  if (a + b) * (n / 2) % (n - 1) = 0 then n - 1 else (a + b) * (n / 2) % (n - 1)

/-- Colour `col` occurs at vertex `v` (0-based) among the part i) entries. -/
def Blocked (n v col : ℕ) : Prop :=
  ∃ u < n, (u + n / 2 + 1 ≤ v ∧ anti n v (u + 1) = col) ∨
    (v + n / 2 + 1 ≤ u ∧ anti n u (v + 1) = col)

/-- `d t` (t < n/2) is the entry of the k-th subdiagonal at 0-based cell (n/2 + t, t),
chosen by the greedy rule. -/
def IsGreedyDiag (n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ t < n / 2,
    (if t = 0 then 0 else d (t - 1)) < d t ∧ d t ≤ n - 1 ∧
    ¬ Blocked n (n / 2 + t) (d t) ∧ ¬ Blocked n t (d t) ∧
    ∀ col < d t, (if t = 0 then 0 else d (t - 1)) < col →
      (Blocked n (n / 2 + t) col ∨ Blocked n t col)

/-- `c` agrees with the pattern precolouring (below the diagonal, 0-based). -/
def Extends (n : ℕ) (d : ℕ → ℕ) (c : Fin n → Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, j.val < i.val →
    (i.val - j.val = n / 2 → c i j = d j.val) ∧
    (n / 2 + 1 ≤ i.val - j.val → c i j = anti n i.val (j.val + 1))

/-- For every even n, the pattern precolouring of K_n has at most one completion to a proper
(n-1)-edge colouring. -/
theorem main : ∀ n : ℕ, 2 ≤ n → Even n → ∀ d : ℕ → ℕ, IsGreedyDiag n d →
    ∀ c₁ c₂ : Fin n → Fin n → ℕ, IsProperColouring n c₁ → IsProperColouring n c₂ →
      Extends n d c₁ → Extends n d c₂ → ∀ i j : Fin n, i ≠ j → c₁ i j = c₂ i j := by
  sorry

end OMA.S_mo_366312
