import Mathlib

/-!
# The abelianization of the derived subgroup of SL(2, Z / N Z) has order at most 12

Source: https://mathoverflow.net/questions/74622
Credit: @xor2k

The post (title 'The abelianization of the derived subgroup of SL(2, Z / N Z).'):
'It is known that the abelianization of Gamma := SL_2(Z) (i.e. Gamma / Gamma^(1)) is Z / 12 Z.
This implies that |SL_2(Z / N Z) / SL_2(Z / N Z)^(1)| <= 12 (for all N). It also appears that
the order of SL_2(Z / N Z)^(1) / SL_2(Z / N Z)^(2) is bounded independently of N by 12, but this
seems more difficult to prove since Gamma^(1) is isomorphic to F(a,b) (the free group on two
generators) and |F(a,b) / F(a,b)^(1)| is infinite. Any ideas as to how to go about proving the
above?'

What is stated: the claim the post asks to have proved, namely that for every N the quotient of
the first derived subgroup of SL_2(Z / N Z) by the second derived subgroup has order at most 12.
The first inequality of the post (the abelianization of SL_2(Z / N Z) has order at most 12) is
presented there as known and is not part of the statement.

Reading choices.
* N ranges over all positive integers (N = 1 included; there the group is trivial). N = 0 is
  excluded, since Z / 0 Z = Z and the post itself says that the quotient is infinite for SL_2(Z).
* SL_2(Z / N Z) is `Matrix.SpecialLinearGroup (Fin 2) (ZMod N)`.
* G^(1) and G^(2) are `derivedSeries G 1` and `derivedSeries G 2` (Mathlib: derivedSeries 0 is the
  whole group, derivedSeries (n+1) is the commutator subgroup of derivedSeries n with itself), so
  G^(1) = [G,G] and G^(2) = [[G,G],[G,G]]. This is the convention of the post, which writes
  Gamma / Gamma^(1) for the abelianization.
* The quotient G^(1) / G^(2) is the quotient of the group `derivedSeries G 1` by the subgroup
  `(derivedSeries G 2).subgroupOf (derivedSeries G 1)`; its order is `Nat.card`. Because `Nat.card`
  of an infinite type is 0, finiteness of the quotient is stated as well.
* 'bounded independently of N by 12' is read as: the order is at most 12 for every N.

Status of the source: the dump of the page (April 2024) shows the question only, with no answers
and no accepted answer; later answers were not available.
-/

namespace OMA.S_mo_74622

theorem main :
    ∀ N : ℕ, 0 < N →
      Finite (↥(derivedSeries (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) 1) ⧸
        (derivedSeries (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) 2).subgroupOf
          (derivedSeries (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) 1)) ∧
      Nat.card (↥(derivedSeries (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) 1) ⧸
        (derivedSeries (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) 2).subgroupOf
          (derivedSeries (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) 1)) ≤ 12 := by
  sorry

end OMA.S_mo_74622
