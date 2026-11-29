import Mathlib

/-!
# Young symmetrizer-like projections to the centre of the group algebra

Source: https://mathoverflow.net/questions/471913
Credit: @xor2k

The question text was taken from the catalogue copy of the post (the full page and its answers
were not available when this file was written). The setting and the posing sentences read:
  Let $A:=\mathbb{C}S_n$ be the symmetric group aglebra.
  Let $T$ be a standard Young tableaux of shape $\lambda$. Denote $R(T)$ and $C(T)$ as row and
  column stabilizers of $T$. For a set $S \subseteq S_n$ we write $S^+ := \sum_{x \in S} x \in
  \mathbb{C}S_n$ and $S^- := \sum_{x \in S} sgn(x) x \in \mathbb{C}S_n$. [...]
  Denote by $P(x) := (n!)^{-1}\sum_{g \in S_n} g x g^{-1}$ the averaging by conjugation, which
  is a projection to the center of group algebra $P: A \to Z(A)$. It is known, that
  $P(c_T) = \frac{1}{\dim V_\lambda} \chi_\lambda$
  Question. What is the image of projector $P$ on $x_T := R(T)^+ C(T)^+$ or
  $y_T = R(T)^- C(T)^-$? Is it true that it would be the scaled version of character of the
  representation $Ax_T$?

What is stated: the yes/no question as asked, for x_T: for every n and every standard Young
tableau T with n boxes there is a scalar c with P(x_T) = c * chi, where chi is the character of
the left ideal A x_T, viewed as an element of A.

Reading choices:
* A = `MonoidAlgebra ℂ (Equiv.Perm (Fin n))`; the entries of T are 0, ..., n-1 instead of
  1, ..., n. Permutations multiply by composition, (σ * τ) k = σ (τ k) (Mathlib convention).
* A standard Young tableau is given by the cell pos k = (row, column) of each entry k: pos is
  injective, its image is a Young diagram (a lower set of ℕ × ℕ, as for `YoungDiagram`), and
  entries increase along rows and down columns.
* R(T) (resp. C(T)) is the set of permutations keeping every entry in its row (resp. column).
* The representation A x_T is the left ideal {a * x_T | a ∈ A} with A acting by left
  multiplication; its character is chi(g) = trace of left multiplication by g on it.
* A class function chi is identified with the element sum_g chi(g) g of A; this is the
  identification under which the quoted formula P(c_T) = chi_λ / dim V_λ holds.
* Scaled version: P(x_T) = c * chi for some complex c (c = 0 allowed).
* Only x_T is stated; the question asks the same for y_T, which is not part of this statement.

Disclosure: answers on the page were not available, so it is not known whether an answer
already settles the question.
-/

namespace OMA.S_mo_471913

open Equiv

/-- The group algebra of the symmetric group S_n over ℂ. -/
abbrev A (n : ℕ) := MonoidAlgebra ℂ (Perm (Fin n))

/-- A standard Young tableau with n boxes: pos k is the cell (row, column) of the entry k. -/
structure StdTableau (n : ℕ) where
  pos : Fin n → ℕ × ℕ
  inj : Function.Injective pos
  lower : IsLowerSet (Set.range pos)
  row_incr : ∀ k l, (pos k).1 = (pos l).1 → (pos k).2 < (pos l).2 → k < l
  col_incr : ∀ k l, (pos k).2 = (pos l).2 → (pos k).1 < (pos l).1 → k < l

/-- The row stabilizer R(T). -/
def rowStab {n : ℕ} (T : StdTableau n) : Set (Perm (Fin n)) :=
  {σ | ∀ k, (T.pos (σ k)).1 = (T.pos k).1}

/-- The column stabilizer C(T). -/
def colStab {n : ℕ} (T : StdTableau n) : Set (Perm (Fin n)) :=
  {σ | ∀ k, (T.pos (σ k)).2 = (T.pos k).2}

open Classical in
/-- S^+, the sum of the elements of S in A. -/
noncomputable def plus {n : ℕ} (S : Set (Perm (Fin n))) : A n :=
  ∑ σ ∈ Finset.univ.filter (· ∈ S), MonoidAlgebra.of ℂ _ σ

/-- x_T = R(T)^+ C(T)^+. -/
noncomputable def xT {n : ℕ} (T : StdTableau n) : A n :=
  plus (rowStab T) * plus (colStab T)

/-- The averaging by conjugation P. -/
noncomputable def P {n : ℕ} (y : A n) : A n :=
  ((n.factorial : ℂ)⁻¹) •
    ∑ g : Perm (Fin n), MonoidAlgebra.of ℂ _ g * y * MonoidAlgebra.of ℂ _ g⁻¹

/-- The left ideal A y. -/
noncomputable def leftIdeal {n : ℕ} (y : A n) : Submodule ℂ (A n) :=
  LinearMap.range (LinearMap.mulRight ℂ y)

/-- The character of the left ideal A y at g: the trace of left multiplication by g. -/
noncomputable def charOf {n : ℕ} (y : A n) (g : Perm (Fin n)) : ℂ :=
  LinearMap.trace ℂ (leftIdeal y)
    ((LinearMap.mulLeft ℂ (MonoidAlgebra.of ℂ _ g)).restrict (p := leftIdeal y)
      (q := leftIdeal y) (fun z hz => by
        obtain ⟨a, rfl⟩ := hz
        exact ⟨MonoidAlgebra.of ℂ _ g * a, by simp [mul_assoc]⟩))

/-- The character of A y as an element of A: sum_g chi(g) g. -/
noncomputable def charElt {n : ℕ} (y : A n) : A n :=
  ∑ g : Perm (Fin n), charOf y g • MonoidAlgebra.of ℂ _ g

/-- The claim asked about: P(x_T) is a scalar multiple of the character of A x_T. -/
theorem main : ∀ (n : ℕ) (T : StdTableau n), ∃ c : ℂ, P (xT T) = c • charElt (xT T) := by
  sorry

end OMA.S_mo_471913
