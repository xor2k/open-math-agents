import Mathlib

/-!
# Totally ordered systems of Banach spaces: renorming to isometric embeddings

Source: https://mathoverflow.net/questions/436689
Credit: @xor2k

The post (title: 'Given a totally ordered system of Banach spaces, can we we always change the
norms to get isometric embeddings?') sets up: 'Given a real vector space V which is the union of
a totally ordered family of vector subspaces V = bigcup_{i in I} V_i. By that I mean that we
assume that (I, <=) is a totally ordered set and that V_i subseteq V_j whenever i <= j.
Furthermore, assume that on each V_i there is a norm ||.||_i turning it into a Banach space. And
lastly, assume that for each i <= j the inclusion from V_i to V_j is a topological embedding.'
and asks:
'Is it always possible to change the norms ||.||_i to equivalent norms |||.|||_i such that the
inclusion maps become isometric embeddings instead of only topological ones ?'
It continues 'For more general totally ordered sets, I have no clue. It would be very interesting
to see a counter-example as I have no idea where it should come from...'

`main` is the positive claim as asked, for every totally ordered index set. It is FALSE; the proof
file is a disproof (a counterexample indexed by the first uncountable ordinal).

Reading choices.
* The normed subspace V_i is presented as a real Banach space `E i` together with an injective
  linear map `ι i : E i → V` whose range is the subspace V_i; this is the same data as a subspace
  of V carrying a complete norm. The ranges cover V (V is the union).
* 'V_i subseteq V_j and the inclusion is a topological embedding' for i <= j: there is a linear
  map `f : E i → E j` with `ι j (f x) = ι i x` (so f is the inclusion, and the ranges are nested)
  which is a topological embedding (`Topology.IsEmbedding`) for the norm topologies.
* A changed norm on V_i is a seminorm `p i` on `E i` which is equivalent to the given norm:
  there are constants 0 < c, 0 < C with c ‖x‖ ≤ p i x ≤ C ‖x‖ for all x (so p i is a norm
  inducing the same topology, and E i stays complete).
* The inclusions become isometric: whenever i <= j and x in E i, y in E j are the same vector of
  V (`ι i x = ι j y`), then `p i x = p j y`.
* I, V and the E i live in `Type` (the lowest universe); a counterexample there refutes the
  claim in every universe.

Disclosure: the copy of the page available (a dump ending April 2024) has no answers; no answer
was accepted, and later answers were not available. The post itself settles the cases where I has
a maximum or is the natural numbers (positively); the general case is asked.
-/
namespace OMA.S_mo_436689

theorem main :
    ∀ (I : Type) [LinearOrder I] (V : Type) [AddCommGroup V] [Module ℝ V]
      (E : I → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
      [∀ i, CompleteSpace (E i)] (ι : ∀ i, E i →ₗ[ℝ] V),
      (∀ i, Function.Injective (ι i)) →
      (∀ v : V, ∃ i, v ∈ LinearMap.range (ι i)) →
      (∀ i j, i ≤ j → ∃ f : E i →ₗ[ℝ] E j,
        (∀ x, ι j (f x) = ι i x) ∧ Topology.IsEmbedding f) →
      ∃ p : ∀ i, Seminorm ℝ (E i),
        (∀ i, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : E i, c * ‖x‖ ≤ p i x ∧ p i x ≤ C * ‖x‖) ∧
        (∀ i j, i ≤ j → ∀ (x : E i) (y : E j), ι i x = ι j y → p i x = p j y) := by
  sorry

end OMA.S_mo_436689
