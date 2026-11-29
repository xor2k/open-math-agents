import Mathlib

/-!
# Johnson filtration and lower central series

Source: https://mathoverflow.net/questions/396672
Credit: @xor2k

The post (lower central series gamma_1 G = G, gamma_{k+1} G = [G, gamma_k G]):
'Let S_g^1 be a compact oriented genus g surface with one boundary component and
pi be pi_1(S_g^1,*) for a base point * in the boundary component. Then there are
natural homomorphisms Mod_g^1 -> Aut(pi) and psi_g^1[k] : Mod_g^1 -> Aut(pi/gamma_k pi).
The kth term of the Johnson filtration of Mod_g^1, denoted by J_g^1(k), is the kernel
of psi_g^1[k+1]. Then J_g^1(1) = I_g^1 is the Torelli subgroup of Mod_g^1.
Even though it is known that gamma_k I_g^1 <= J_g^1(k) for all k, I cannot prove it
or find any reference. I hope to know how to figure it out.'

Asked claim: gamma_k I_g^1 <= J_g^1(k) for all k >= 1.

Reading choices (this is a JUDGMENT CALL, please review).
* Mathlib has no mapping class groups. The claim is stated in the abstract form in
  which the post itself sets it up: an arbitrary group `M` (in the place of Mod_g^1),
  an arbitrary group `π` (in the place of pi_1(S_g^1,*)) and an arbitrary homomorphism
  `ρ : M →* MulAut π` (in the place of the natural map Mod_g^1 -> Aut(pi)). The asked
  inclusion for the surface is the special case M = Mod_g^1, π = pi_1(S_g^1,*); nothing
  about surfaces is used, which is the content of the classical proof (Andreadakis).
* psi[k] is the induced action on pi/gamma_k pi, so its kernel is the set of `m` with
  rho(m)(x) = x in pi/gamma_k pi for all x. `InJohnson ρ k m` says exactly this for
  psi[k+1], that is `m` lies in J(k). Mathlib indexes the lower central series from 0,
  so gamma_{k+1} pi is `(⊤ : Subgroup π).lowerCentralSeries k`.
* The Torelli group I = J(1) is given as a subgroup `I` of `M` with the hypothesis
  that its elements are exactly those of J(1).
* gamma_k I is `I.lowerCentralSeries (k-1)`, Mathlib's lower central series of the
  subgroup `I` computed inside `M` (I, [I,I], [[I,I],I], ...); it is the image in `M`
  of the lower central series of the group `I` (Mathlib: top_subtype_lowerCentralSeries).
  Mathlib takes [gamma_k, I] where the post writes [I, gamma_k]; these are the same subgroup.
* To avoid subtraction the theorem is stated for k+1 with k : ℕ, that is
  gamma_{k+1} I <= J(k+1) for all k >= 0, which is the claim for all k >= 1.

Disclosure: the post itself says that the fact is known and asks for a proof or a
reference. The copy of the page available to me (a dump ending April 2024) has no
accepted answer and shows no answer text; later answers were not available.
-/

namespace OMA.S_mo_396672

/-- `m` acts trivially on `π / gamma_{k+1} π`, that is `m` lies in the kernel of
psi[k+1], the k-th term J(k) of the Johnson filtration. -/
def InJohnson {π M : Type*} [Group π] [Group M] (ρ : M →* MulAut π) (k : ℕ) (m : M) : Prop :=
  ∀ x : π, (QuotientGroup.mk (ρ m x) : π ⧸ (⊤ : Subgroup π).lowerCentralSeries k)
    = QuotientGroup.mk x

theorem main : ∀ (π M : Type*) [Group π] [Group M] (ρ : M →* MulAut π) (I : Subgroup M),
    (∀ m : M, m ∈ I ↔ InJohnson ρ 1 m) →
    ∀ (k : ℕ) (m : M), m ∈ I.lowerCentralSeries k → InJohnson ρ (k + 1) m := by
  sorry

end OMA.S_mo_396672
