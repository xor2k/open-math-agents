import Mathlib

/-!
# Positive definiteness of g(|x|^γ), 0 < γ < 1

Source: https://mathoverflow.net/questions/446022
Credit: @xor2k

The question text was taken from the catalogue copy of the post (the full page and its answers
were not available when this file was written). The posing sentences read:
  Let $f(x)$ be a positive definite function on $x \in R^d$. Assume $f(x)$ is radial ,
  so $f(x)$ is a function of $|x|$, let's say $g(|x|):=f(x)$. How can I show that
  $g(|x|^\gamma)$ is positive definite for $0<\gamma<1$?

What is stated: the claim as posed, for every dimension d, every radial positive definite
function f(x) = g(|x|) on R^d and every γ with 0 < γ < 1, the function x ↦ g(|x|^γ) is positive
definite on R^d.

Reading choices:
* The post is about general f: the posing sentences quantify over every radial positive definite
  f (a later update speaks of the asker's own function, which the post does not name), so the
  general claim is stated.
* Positive definite is meant in the sense of Bochner and Schoenberg (as in the theorem quoted in
  the post, whose class contains the constants): every Gram matrix [f(x_i - x_j)] is positive
  semidefinite. g is real valued (as in the quoted theorem, φ : [0, ∞) → R); for a radial, hence
  even, real function, real and complex coefficients give the same notion, and real
  coefficients are used.
* R^d is `EuclideanSpace ℝ (Fin d)`, |x| is the Euclidean norm, |x|^γ is `Real.rpow`.
* Continuity of g on [0, ∞) is added as a hypothesis (the quoted theorem assumes it); this only
  weakens the claim.

Disclosure: answers on the page were not available, so it is not known whether an answer
already settles the question.
-/

namespace OMA.S_mo_446022

/-- f is positive definite: all its Gram matrices are positive semidefinite. -/
def PosDefFun {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * f (x i - x j)

/-- The claim of the post. -/
theorem main : ∀ (d : ℕ) (g : ℝ → ℝ), ContinuousOn g (Set.Ici 0) →
    PosDefFun (fun x : EuclideanSpace ℝ (Fin d) => g ‖x‖) →
    ∀ γ : ℝ, 0 < γ → γ < 1 →
      PosDefFun (fun x : EuclideanSpace ℝ (Fin d) => g (‖x‖ ^ γ)) := by
  sorry

end OMA.S_mo_446022
