import Mathlib

/-!
# Absolute continuity of t -> ||u(t)||^2_H and Gelfand triple : are they equivalent?

Source: https://mathoverflow.net/questions/462093
Credit: @xor2k

The question (MathOverflow 462093) first fixes the setting:
  'Let $V$ be a separable Banach space and $H$ be a separable Hilbert space such that
  $V \subset H \subset V'$ and the inclusion maps are continuous with dense images. Here $V'$
  is the dual space of $V$.'
It recalls that for $u \in L^p(0,1;V)$ with $\partial_t u \in L^q(0,1;V')$, $1/p+1/q=1$, the
map $t \to \lVert u(t) \rVert_H^2$ is absolutely continuous, and then asks:
  'Now, I wonder if a 'converse' of this Gelfand triple also holds true. That is. for a given
  mapping $u(t) : [0,1] \to V$, assume that $t \to \lVert u(t) \rVert_H^2$ is absolutely
  continuous and $\partial_t u$ exists as an element of $L^{q}(0,1; V')$ for some
  $q \in (1,\infty)$. Then, Is it necessarily true that $u(t) \in L^{p}(0,1 ; V)$ for $p$
  satisfying $\frac{1}{p}+\frac{1}{q}=1$?'

What is stated: the positive claim as asked, for every Gelfand triple, every pair of conjugate
exponents `p, q` in `(1, ∞)` and every `u`. The claim is false; the proof file is a disproof.

Reading choices:
* The triple. `V` is a separable real Banach space, `H` a separable real Hilbert space, and
  the inclusion `V ⊂ H` is a continuous linear injective map `i : V → H` with dense range.
  The inclusion `H ⊂ V'` is the usual one of a Gelfand triple, `h ↦ (v ↦ ⟪h, i v⟫_H)`,
  in Lean `fun h => (innerSL ℝ h).comp i`; it is automatically continuous and injective, and
  its range is assumed dense in the norm of `V' = StrongDual ℝ V`, as the post requires.
  Scalars are real. `V` and `H` range over `Type` (this only makes the claim weaker).
* `u` is given as a map `ℝ → V`; only its values on `[0,1]` are used.
* Absolute continuity of `t ↦ ‖u(t)‖_H^2` on `[0,1]` is Mathlib's
  `AbsolutelyContinuousOnInterval` (the usual epsilon-delta definition) for
  `fun t => ‖i (u t)‖ ^ 2`.
* The derivative. The post only says that `∂_t u` 'exists as an element of L^q(0,1;V')'; in
  the cited setting this is the distributional derivative of `u` viewed as a `V'`-valued
  function. Here the hypothesis is taken in the STRONGEST form: the `V'`-valued function
  `t ↦ (u(t) seen in V')` is differentiable in the norm of `V'` at every point of `[0,1]`
  (derivative within `[0,1]`, so one-sided at the end points), with derivative `g t`, and
  `g ∈ L^q(0,1;V')` (Bochner, Mathlib `MemLp`). A function that is differentiable everywhere
  on `[0,1]` with Bochner integrable derivative is the integral of its derivative, so this
  hypothesis implies the weak / distributional one and the almost everywhere one. A stronger
  hypothesis gives a weaker claim, so the disproof of this claim refutes the claim under each
  of these readings of the derivative.
* Conclusion: `u ∈ L^p(0,1;V)` is `MemLp u p` for Lebesgue measure restricted to `(0,1)`.
* Exponents: `p q : ℝ` with `1 < p`, `1 < q`, `1/p + 1/q = 1`; the claim is stated for all
  such pairs ('for some q' in the post introduces an arbitrary given `q`).

The dump of the source page available to us (April 2024) has no answer; later answers were
not available.
-/

namespace OMA.S_mo_462093

open MeasureTheory Set

theorem main :
    ∀ (V H : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      [TopologicalSpace.SeparableSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H]
      (i : V →L[ℝ] H),
      Function.Injective i → DenseRange i →
      DenseRange (fun h : H => (innerSL ℝ h).comp i) →
      ∀ (p q : ℝ), 1 < p → 1 < q → 1 / p + 1 / q = 1 →
      ∀ (u : ℝ → V),
        AbsolutelyContinuousOnInterval (fun t => ‖i (u t)‖ ^ 2) 0 1 →
        (∃ g : ℝ → StrongDual ℝ V,
          (∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun s => (innerSL ℝ (i (u s))).comp i) (g t) (Icc (0 : ℝ) 1) t) ∧
          MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) →
        MemLp u (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  sorry

end OMA.S_mo_462093
