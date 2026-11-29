import Mathlib

/-!
# Automorphism group of C over the algebraic closure of Q (Question 1)

Source: https://mathoverflow.net/questions/235933
Credit: @xor2k

The question text was taken from the catalogue copy of the post (the full cached page was not
available). The post asks two questions; only Question 1 is stated here. It reads:
  Choose an embedding Q̄ → C from an algebraic closure of the field of rationals to the field
  of complex numbers.
  Question 1: Is it true that C is isomorphic to Q̄(T_{i∈I}) a pure transcendental extension of
  degree the cardinality of some uncountable set I ?
(Question 2, a concrete description of the group Aut_{Q̄}(C), is not a precise claim and is not
stated.)

What is stated: the positive claim of Question 1, in its weakest form: there is an index type I
and a ring isomorphism from C onto the purely transcendental extension Q̄(T_i : i ∈ I).

Reading choices:
* Q̄ is `AlgebraicClosure ℚ`; Q̄(T_i : i ∈ I) is the field of rational functions in the
  variables T_i, i.e. the fraction field `FractionRing (MvPolynomial I (AlgebraicClosure ℚ))`.
* Isomorphic is read as isomorphic as fields, i.e. a ring isomorphism (`RingEquiv`); the
  compatibility with the chosen embedding of Q̄ (an isomorphism over Q̄) is NOT required, which
  only weakens the claim.
* The requirement that I be uncountable is dropped, which only weakens the claim; I ranges over
  all types in `Type`.
So a disproof of this statement refutes Question 1 under each of these readings.

Disclosure: the answers on the source page were not available (no cached copy); it is not
known here whether an answer on the page already settles the question.
-/

namespace OMA.S_mo_235933

/-- C is isomorphic (as a field) to a purely transcendental extension of the algebraic
closure of Q. -/
theorem main : ∃ I : Type,
    Nonempty (ℂ ≃+* FractionRing (MvPolynomial I (AlgebraicClosure ℚ))) := by
  sorry

end OMA.S_mo_235933
