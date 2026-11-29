import Mathlib

/-!
# The Magnus representation of the free metabelian group of rank 2 is faithful

Source: https://mathoverflow.net/questions/219643
Credit: @xor2k

The post (title 'On the Magnus Representation of Free Metabelian Group'):
'Let F = <x_1, x_2> be a free group of rank 2 and Phi = F/F'' = <xbar_1, xbar_2> where F'' is
second derived subgroup of F (i.e. F' = [F,F] and F'' = [F',F']). Let
M = Z[s_i, s_i^{-1}, t_i, t_i^{-1}]_{i=1,2}, the polynomial ring in eight (commuting) variables
over Z with s_i.s_i^{-1} = t_i.t_i^{-1} = 1. By universal property (definition) of F, the map
rho : x_i |-> [[s_i, t_i], [0, 1]] extends to a homomorphism from F to GL(M), and it can be shown
that the subgroup F'' of F is in the kernel of homomorphism. Thus we get a homomorphism
rhobar : F/F'' -> GL(M) i.e. rhobar : Phi -> GL(M).
Question: Whay rhobar is faithful? (In other words, why ker rho is exactly F''?)'

What is stated: `ker rho = F''` as subgroups of F, which is the form the post itself gives
('In other words, ...'); it contains both the premise F'' <= ker rho and the faithfulness of
rhobar.

Reading choices.
* F is `FreeGroup (Fin 2)`, with x_1, x_2 the generators `FreeGroup.of 0`, `FreeGroup.of 1`.
* F'' is `derivedSeries F 2` (Mathlib: derivedSeries 0 = top, derivedSeries (n+1) is the
  commutator subgroup of derivedSeries n with itself), so it is [[F,F],[F,F]].
* M is the Laurent polynomial ring in s_1, s_2, t_1, t_2 over the integers, modelled as the
  group ring of the free abelian group of rank 4, `AddMonoidAlgebra ℤ ((Fin 2 → ℤ) × (Fin 2 → ℤ))`
  (finitely supported integer combinations of exponent vectors, multiplied by adding exponents;
  Mathlib defines univariate Laurent polynomials in the same way). The first exponent pair holds
  the exponents of s_1, s_2 and the second pair those of t_1, t_2. So s_i is the monomial with
  exponent (e_i, 0), its inverse the monomial with exponent (-e_i, 0), and t_i the monomial with
  exponent (0, e_i).
* GL(M) is read as GL_2(M), `GL (Fin 2) M`, the units of the 2 x 2 matrices over M; the inverse of
  the image of x_i is written out as [[s_i^{-1}, -s_i^{-1} t_i], [0, 1]].
* rho is the unique homomorphism with the prescribed values, `FreeGroup.lift`.

Status of the source: two answers (ids 219674 and 219686), neither accepted;
both point to the literature (a general result of Almeida on semidirect products of varieties;
Romanovskii's proof in J. S. Wilson, Free subgroups in groups with few relations, and
arXiv:1407.3447) and do not write out a proof. The statement is the classical theorem of Magnus
in rank 2 (the post cites Bachmuth, Automorphisms of free metabelian groups). Only the page as
of April 2024 was available; later answers were not seen.
-/

namespace OMA.S_mo_219643

/-- The Laurent polynomial ring Z[s_1^±1, s_2^±1, t_1^±1, t_2^±1]. -/
abbrev M : Type := AddMonoidAlgebra ℤ ((Fin 2 → ℤ) × (Fin 2 → ℤ))

/-- The variable s_i. -/
noncomputable def s (i : Fin 2) : M := AddMonoidAlgebra.single (Pi.single i 1, 0) 1

/-- The inverse of the variable s_i. -/
noncomputable def sInv (i : Fin 2) : M := AddMonoidAlgebra.single (-Pi.single i 1, 0) 1

/-- The variable t_i. -/
noncomputable def t (i : Fin 2) : M := AddMonoidAlgebra.single (0, Pi.single i 1) 1

/-- The invertible matrix [[s_i, t_i], [0, 1]]. -/
noncomputable def gen (i : Fin 2) : GL (Fin 2) M :=
  ⟨!![s i, t i; 0, 1], !![sInv i, -(sInv i * t i); 0, 1],
    by
      have h : s i * sInv i = 1 := by
        simp [s, sInv, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def,
          ← Prod.mk_zero_zero]
      simp [Matrix.one_fin_two, ← mul_assoc, h],
    by
      have h : s i * sInv i = 1 := by
        simp [s, sInv, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def,
          ← Prod.mk_zero_zero]
      simp [Matrix.one_fin_two, mul_comm (sInv i), h]⟩

/-- The homomorphism rho of the post. -/
noncomputable def rho : FreeGroup (Fin 2) →* GL (Fin 2) M := FreeGroup.lift gen

theorem main : rho.ker = derivedSeries (FreeGroup (Fin 2)) 2 := by
  sorry

end OMA.S_mo_219643
