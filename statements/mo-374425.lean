import Mathlib

/-!
# Lower bound on iterated matrix application

Source: https://mathoverflow.net/questions/374425
Credit: @xor2k

Posing sentences (quoted from the question):

  Let $n \in \mathbb Z^2$ such that the non self-adjoint weighted Laplacian is
  $$(\Delta u)(n)=u(n_1+1,n_2)-u(n_1-1,n_2) + i( u(n_1,n_2+1)- u(n_1,n_2-1))$$
  the adjoint operator is then
  $$(\Delta^* u)(n)=u(n_1-1,n_2)-u(n_1+1,n_2) - i( u(n_1,n_2+1)- u(n_1,n_2-1))$$
  We then define the regularization operator
  $$(Tu)(n):= \frac{u(n)}{\vert n \vert+1}$$
  I am then interested if we can show then that there is $\lambda>0$ such that
  $$\beta(n):=\Vert (T\Delta^* T \Delta)^n \delta_{0}\Vert \ge \lambda^n?$$
  Here $\delta_{0}$ is the vector such that $\delta_0(0)=1$ and $\delta_0(n)=0$ for
  $n \neq 0.$ The norm here is the $\ell^2 $norm.

Reading choices:
* Functions are `u : ℤ × ℤ → ℂ`; `lap` is the displayed operator `Δ`, `reg` is `T` with
  `|n|` the Euclidean norm `sqrt (n_1^2 + n_2^2)` of the lattice point `n`.
* `Δ^*` is read as what the post calls it: the adjoint of `Δ` on `ℓ^2(ℤ^2)`. The adjoint of
  the shift `u ↦ u(· + e)` is `u ↦ u(· - e)` and the adjoint of multiplication by `i` is
  multiplication by `-i`, so the adjoint is
  `(Δ^* u)(n) = u(n_1-1,n_2) - u(n_1+1,n_2) + i (u(n_1,n_2+1) - u(n_1,n_2-1))`,
  which is `lapAdj` below. The formula displayed in the post has `- i (...)` in the last
  term; that formula equals `-Δ` and is not the adjoint of the displayed `Δ` (a sign slip in
  the post). This is a judgment call: the statement follows the word 'adjoint' and the
  notation `Δ^*`, not the displayed formula. (Numerically the bound also seems to hold for
  the displayed formula, with a smaller `λ`, but that variant is not stated here.)
* The exponent `n` in `β(n)` is a natural number (the post reuses the letter `n`); the
  claim is: there is a real `λ > 0` with `λ^n ≤ β(n)` for every `n : ℕ`.
* The `ℓ^2` norm is the norm of Mathlib's `lp (fun _ : ℤ × ℤ => ℂ) 2`; the statement
  includes that the iterate lies in `ℓ^2` (it is finitely supported).

Disclosure: the dump of the page contains no answer to this question. The dump ends April
2024; later answers were not available.
-/

namespace OMA.S_mo_374425

/-- The operator `Δ` of the post. -/
noncomputable def lap (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ := fun m =>
  u (m.1 + 1, m.2) - u (m.1 - 1, m.2) + Complex.I * (u (m.1, m.2 + 1) - u (m.1, m.2 - 1))

/-- The `ℓ^2` adjoint `Δ^*` of `Δ`. -/
noncomputable def lapAdj (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ := fun m =>
  u (m.1 - 1, m.2) - u (m.1 + 1, m.2) + Complex.I * (u (m.1, m.2 + 1) - u (m.1, m.2 - 1))

/-- The regularization operator `T`: division by `|m| + 1`, `|m|` the Euclidean norm. -/
noncomputable def reg (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ := fun m =>
  u m / ((Real.sqrt ((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) + 1 : ℝ) : ℂ)

/-- The vector `δ_0`. -/
noncomputable def delta0 : ℤ × ℤ → ℂ := fun m => if m = 0 then 1 else 0

/-- The operator `T Δ^* T Δ`. -/
noncomputable def op (u : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ := reg (lapAdj (reg (lap u)))

/-- There is `λ > 0` with `‖(T Δ^* T Δ)^n δ_0‖ ≥ λ^n` in `ℓ^2(ℤ^2)` for all `n`. -/
theorem main : ∃ lam : ℝ, 0 < lam ∧ ∀ n : ℕ,
    ∃ h : Memℓp (op^[n] delta0) 2,
      lam ^ n ≤ ‖(⟨op^[n] delta0, h⟩ : lp (fun _ : ℤ × ℤ => ℂ) 2)‖ := by
  sorry

end OMA.S_mo_374425
