import Mathlib

/-!
# Exterior powers of the Cartan matrix and Dyck paths

Source: https://mathoverflow.net/questions/443338
Credit: @xor2k

The combinatorial form of the question (MathOverflow 443338) reads:
  A Dyck path of length $n$ is a list of positive integers $[c_1,c_2,...,c_n]$ with
  $c_i -1 \leq c_{i+1}$ for all $i$ and $c_i \geq 2$ for $i \neq n$ and $c_n=1$.
  ...
  We define the Cartan matrix $C_D$ of $D$ as the $n \times n$ upper triangular matrix with
  entries 0 or 1 as follows: In the $i$-th row $C_D$ has entries equal to one in position
  $(i,i)$, $(i,i+1)$,...,$(i,i+c_i-1)$ and all other entries are zero.
  ...
  Call a Dyck path bouncing when the it is of the form
  $[m_1,m_1-1,m_1-2,....,3,2,m_2,m_2-1,...,2,....,m_l,m_l-1,....,2,1]$, which means that the
  picture of the Dyck path is a bouncing Dyck path (meaning it consists only of Dyck paths of
  the form u^l d^l glued together at the x-axis).
  Question 1': Do the Cartan matrices $C$ of bouncing Dyck paths have the property that
  $\sum\limits_{i=1}^{n}{ S(\bigwedge^i C)}$ is independent of the bouncing Dyck path?
  It seems that for bouncing Dyck paths $\sum\limits_{i=1}^{n}{ S(\bigwedge^i C)}$ is given by
  $F_{2n+1}-1$ (https://oeis.org/A027941).
Earlier in the post: $S(M)$ denotes the sum of all entries of a matrix $M$, and
$\bigwedge^i(C)$ is the $\binom{n}{i} \times \binom{n}{i}$ matrix acting on $\bigwedge^i(V)$.

What is stated: Question 1' with answer yes. For any two bouncing Dyck paths of the same
length `n`, the sums `S(Λ^1 C) + ... + S(Λ^n C)` of their Cartan matrices are equal.

Reading choices:
* A bouncing Dyck path is given by its list of block heads `m_1, ..., m_l`, each `m_j >= 2`;
  `bounce ms` is the list `[m_1, ..., 2, m_2, ..., 2, ..., m_l, ..., 2, 1]`. The case `l = 0`
  gives the path `[1]` of length 1. These lists are Dyck paths in the sense of the post.
* The Cartan matrix is taken over the integers (the entries of exterior powers of a 0/1 matrix
  are integers); row `i` (0-indexed) has ones exactly in the columns `j` with
  `i <= j <= i + c_i - 1`.
* The matrix of `Λ^k C` in the standard basis `e_{f(0)} ∧ ... ∧ e_{f(k-1)}` of `Λ^k V`, where
  `f : Fin k → Fin n` runs over the strictly increasing maps (one for each `k`-subset), has
  the minor `det C[f, g]` as its entries (rows `f`, columns `g`; the transposed convention
  gives the same entry sum). So `S(Λ^k C)` is the sum of all `k × k` minors of `C`.
* The Fibonacci formula `F_{2n+1} - 1` is the asker's observation behind the question; it is
  what the proof establishes, but the statement is the independence that the question asks.
* Only Question 1' (the combinatorial form) is stated, not Questions 1 and 2 on Nakayama
  algebras and derived invariants.

Numeric check: for all bouncing paths with `n <= 6` the sum is `1, 4, 12, 33, 88, 232`;
the asker's example `[2,2,2,2,2,1]` gives the list `[11, 45, 84, 70, 21, 1]` as in the post.

Disclosure: the page in the dump (ending April 2024) has no answers, so none is accepted and
nothing on the page settles the question; later answers were not available.
-/

namespace OMA.S_mo_443338

/-- The block `[m, m-1, ..., 2]` (empty for `m < 2`). -/
def block (m : ℕ) : List ℕ := ((List.range (m - 1)).reverse).map (· + 2)

/-- The bouncing Dyck path `[m_1, ..., 2, m_2, ..., 2, ..., m_l, ..., 2, 1]`. -/
def bounce (ms : List ℕ) : List ℕ := ms.flatMap block ++ [1]

/-- The Cartan matrix of a Dyck path `c`: row `i` has ones in the columns `i, ..., i + c_i - 1`. -/
def cartan (c : List ℕ) : Matrix (Fin c.length) (Fin c.length) ℤ :=
  fun i j => if i ≤ j ∧ j.val < i.val + c.get i then 1 else 0

/-- `S(Λ^k C)`: the sum of all entries of the `k`-th exterior power of `C`, i.e. the sum of all
`k × k` minors, the `k`-subsets being enumerated increasingly. -/
noncomputable def sumWedge {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : ℤ :=
  ∑ f : {f : Fin k → Fin n // StrictMono f}, ∑ g : {g : Fin k → Fin n // StrictMono g},
    (C.submatrix f.1 g.1).det

/-- `S(Λ^1 C) + ... + S(Λ^n C)`. -/
noncomputable def O {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, sumWedge C k

theorem main :
    ∀ ms ms' : List ℕ, (∀ m ∈ ms, 2 ≤ m) → (∀ m ∈ ms', 2 ≤ m) →
      (bounce ms).length = (bounce ms').length →
        O (cartan (bounce ms)) = O (cartan (bounce ms')) := by
  sorry

end OMA.S_mo_443338
