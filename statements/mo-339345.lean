import Mathlib

/-!
# The Coxeter group of type B_n has exactly 9 normal subgroups for n > 4

Source: https://mathoverflow.net/questions/339345
Credit: @xor2k

The question (MathOverflow 339345, 'What are the normal subgroups of the finite Coxeter
Groups of type Bn?') reads:
  Let $B_n = \langle \rho_0,\rho_1,\ldots,\rho_{n-1} \rangle$ subject to the relations that
  $(\rho_i\rho_j)^{m_{i,j}} = id$ with $m_{i,i} = 1$, $m_{i,j} = 2$ for $|i-j|\ge 2$,
  $m_{i,i+1} = 3$ for $0 \le i < n-1$ and finally $m_{n-1,n} = 4$. What are the normal
  subgroups of $B_n$ and where might I find a reference? Computationally, I see that for all
  $n>4$ there are 9 of them and I would like to find some source which describes them
  explicitly.

What is stated: the precise claim of the post, that for every `n > 4` (written `5 ≤ n`) the
group `B_n` has exactly 9 normal subgroups (the trivial subgroup and the whole group are
counted).

Reading choices:
* `B_n` is taken in its standard concrete form, the hyperoctahedral group (group of signed
  permutations) of order `2^n * n!`: the semidirect product of the sign vectors
  `Fin n → ℤˣ` by the symmetric group `Equiv.Perm (Fin n)` permuting the coordinates,
  `(σ • v) i = v (σ⁻¹ i)`. That the Coxeter group of type `B_n` is isomorphic to this group is
  classical and is NOT part of the formal statement; the Coxeter presentation itself is not
  formalized. (The presentation as typed in the post has an index slip: with generators
  `ρ_0 .. ρ_(n-1)` the last relation must read `m_(n-2,n-1) = 4` and `m_(i,i+1) = 3` for
  `i < n-2`; the title and the count 9 make the intended group unambiguous.)
* Only the count is stated. The request for an explicit description and for a reference is
  not a precise claim; the proof does obtain the list (four subgroups inside the sign
  vectors: trivial, the centre, the even sign vectors, all sign vectors; and the five
  subgroups containing the even sign vectors extended by the alternating group).
* The count is `Nat.card` of the subtype of normal subgroups.

Numeric check (GAP, NormalSubgroups of WreathProduct(C2, S_n)): 9 for n = 5, 6, 7 (also 9
for n = 3 and 11 for n = 4, so n > 4 is the right range for a uniform statement).

Disclosure: the dump of the source page available to us (ending April 2024) contains no
accepted answer; answers on the page, if any, were not accepted, and later answers were
not available. The fact itself is classical.
-/

namespace OMA.S_mo_339345

/-- The symmetric group acts on sign vectors by permuting coordinates:
`(σ • v) i = v (σ⁻¹ i)`. -/
def act (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Fin n → ℤˣ) where
  toFun σ :=
    { toFun := fun v i => v (σ⁻¹ i)
      invFun := fun v i => v (σ i)
      left_inv := fun v => by funext i; simp
      right_inv := fun v => by funext i; simp
      map_mul' := fun v w => rfl }
  map_one' := rfl
  map_mul' σ τ := by ext v i; simp [mul_inv_rev]

/-- The hyperoctahedral group `B_n` (signed permutations of `n` letters). -/
abbrev B (n : ℕ) : Type := (Fin n → ℤˣ) ⋊[act n] Equiv.Perm (Fin n)

theorem main : ∀ n : ℕ, 5 ≤ n → Nat.card {N : Subgroup (B n) // N.Normal} = 9 := by
  sorry

end OMA.S_mo_339345
