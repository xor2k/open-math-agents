import Mathlib

/-!
# Automorphisms of an infinite graph built from a finite motif

Source: https://mathoverflow.net/questions/244692
Credit: @xor2k

The post: 'Suppose we have a lattice L in R^n for which we choose some fundamental domain D in R^n
homeomorphic to a closed ball. Translates of D by distinct elements of L intersect at most on
their boundaries. Suppose we have a finite graph G_0 embedded in D with some vertices, but no
edges, lying on the boundary. We construct an infinite graph G as a union of all the translates
of G_0 by elements of L, identifying vertices that belong to different translates when their
positions in the embedding coincide. We assume that G is connected. If we write E(G_0) and E(G)
for the set of edges of these graphs, there is an obvious map c : E(G) -> E(G_0) which amounts to
a colouring of the edges of G with |E(G_0)| colours, inherited from the translates of G_0.'

The question: 'My question is, can G have an automorphism phi : E(G) -> E(G) that does not simply
permute the edge colouring? Or must there always be a permutation rho_phi : E(G_0) -> E(G_0) such
that c(phi(e)) = rho_phi(c(e)) for every e in E(G)?'
The post adds: 'I am not restricting the question to automorphisms that arise from homeomorphisms
R^n -> R^n; any graph automorphism of G counts.'

The claim stated here is the positive answer to the first sentence: there is such a G with an
automorphism for which no permutation rho of E(G_0) works. To exclude cheap examples (such as
swapping two leaves that hang at the same vertex in a single cell), the existence claim carries
two extra conditions that the post does not ask for and that only make the claim stronger:
`TwinFree` (no two different vertices of G have the same set of neighbours) and `Rigid` (an
automorphism of G that moves only finitely many vertices moves no vertex at all). So the
automorphism found is not a local rearrangement.

Reading choices.
* This is an existence claim, so it is stated inside a special case of the construction of the
  post: n = 2, the lattice L = Z^2 and the fundamental domain D = the closed unit square
  [0,1] x [0,1] (homeomorphic to a closed ball; distinct integer translates meet only in boundary
  points). An example in this special case is an example for the post.
* The finite graph G_0 is a simple graph on `Fin k` with a position `p v` in the plane for every
  vertex. 'Embedded in D with no edges lying on the boundary' is read in the strict form
  `Embedded`: the positions are distinct points of D, every edge is drawn as the straight segment
  between its end points, the open segment lies in the open square (so an edge meets the boundary
  of D at most in its end points), no vertex lies on the open segment of an edge, and the open
  segments of two different edges are disjoint. Straight edges are again a special case of the
  post (which allows any embedding), which is harmless for an existence claim.
* G is the graph `periodic G0 p` on the points of the plane: two points are adjacent when they
  are the two end points of one integer translate of an edge of G_0. Vertices of different
  translates at the same position are the same point, which is the identification of the post.
  Points that are not positions of vertices are isolated points of this graph and play no role;
  'G is connected' is stated for the positions of vertices (`ConnectedOnVertices`).
* Under `Embedded` every edge of G is the translate of exactly one edge of G_0 by exactly one
  lattice vector (the open segment lies in the interior of exactly one translate of D), so G has
  no multiple edges and the colouring c is well defined. To be independent of this remark, the
  colour condition is stated relationally: whenever phi maps the translate by z of an edge e of
  G_0 onto the translate by z' of an edge e' of G_0, then rho e = e'. This is
  c(phi(e)) = rho(c(e)) for all edges of G.
* An automorphism of G is a graph automorphism `periodic G0 p ≃g periodic G0 p` (a bijection of
  the points preserving adjacency in both directions); the map on edges of the post is the map
  it induces on pairs of end points (`Sym2.map`). rho is a permutation of the edge set of G_0.

* `TwinFree` and `Rigid` speak about positions of vertices only (points `shift z (p v)`),
  since the other points of the plane are isolated points of `periodic G0 p`.

The offline copy of the page used here (a dump ending April 2024) contains no answers; later
answers were not available. No accepted answer.
-/

namespace OMA.S_mo_244692

/-- Points of the plane. -/
abbrev Pt : Type := ℝ × ℝ

/-- Translation of a point by the lattice vector `z` of `Z^2`. -/
def shift (z : ℤ × ℤ) (x : Pt) : Pt := (x.1 + (z.1 : ℝ), x.2 + (z.2 : ℝ))

/-- The fundamental domain: the closed unit square. -/
def closedSquare : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}

/-- The interior of the fundamental domain. -/
def openSquare : Set Pt := {x | 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 ∧ x.2 < 1}

/-- `G0` with vertex positions `p` and straight edges is embedded in the closed unit square,
and no edge meets the boundary of the square except possibly in its end points. -/
structure Embedded {k : ℕ} (G0 : SimpleGraph (Fin k)) (p : Fin k → Pt) : Prop where
  inj : Function.Injective p
  mem : ∀ v, p v ∈ closedSquare
  edge_interior : ∀ v w, G0.Adj v w → openSegment ℝ (p v) (p w) ⊆ openSquare
  vertex_off_edge : ∀ u v w, G0.Adj v w → p u ∉ openSegment ℝ (p v) (p w)
  edges_disjoint : ∀ v w v' w', G0.Adj v w → G0.Adj v' w' → s(v, w) ≠ s(v', w') →
    Disjoint (openSegment ℝ (p v) (p w)) (openSegment ℝ (p v') (p w'))

/-- The infinite graph `G`: the union of all integer translates of `G0`. -/
def periodic {k : ℕ} (G0 : SimpleGraph (Fin k)) (p : Fin k → Pt) : SimpleGraph Pt :=
  SimpleGraph.fromRel fun x y =>
    ∃ (z : ℤ × ℤ) (v w : Fin k), G0.Adj v w ∧ x = shift z (p v) ∧ y = shift z (p w)

/-- `G` is connected: any two positions of vertices of `G` are joined by a walk. -/
def ConnectedOnVertices {k : ℕ} (G0 : SimpleGraph (Fin k)) (p : Fin k → Pt) : Prop :=
  ∀ (z z' : ℤ × ℤ) (v v' : Fin k),
    (periodic G0 p).Reachable (shift z (p v)) (shift z' (p v'))

/-- No two different vertices of `G` have the same neighbours. -/
def TwinFree {k : ℕ} (G0 : SimpleGraph (Fin k)) (p : Fin k → Pt) : Prop :=
  ∀ (z z' : ℤ × ℤ) (v v' : Fin k),
    (∀ y, (periodic G0 p).Adj (shift z (p v)) y ↔ (periodic G0 p).Adj (shift z' (p v')) y) →
      shift z (p v) = shift z' (p v')

/-- An automorphism of `G` that moves only finitely many vertices of `G` fixes every vertex. -/
def Rigid {k : ℕ} (G0 : SimpleGraph (Fin k)) (p : Fin k → Pt) : Prop :=
  ∀ ψ : periodic G0 p ≃g periodic G0 p,
    {x : Pt | (∃ (z : ℤ × ℤ) (v : Fin k), x = shift z (p v)) ∧ ψ x ≠ x}.Finite →
      ∀ (z : ℤ × ℤ) (v : Fin k), ψ (shift z (p v)) = shift z (p v)

/-- The translate by `z` of the edge `e` of `G0`, as an unordered pair of points. -/
def copy {k : ℕ} (p : Fin k → Pt) (z : ℤ × ℤ) (e : Sym2 (Fin k)) : Sym2 Pt :=
  e.map fun v => shift z (p v)

/-- There is a periodic graph `G` of the kind described in the post, without twin vertices and
without nontrivial automorphisms of finite support, with a graph automorphism
`φ` such that no permutation `ρ` of the edges of `G0` satisfies `c(φ(e)) = ρ(c(e))` for all
edges `e` of `G`. -/
theorem main :
    ∃ (k : ℕ) (G0 : SimpleGraph (Fin k)) (p : Fin k → Pt),
      Embedded G0 p ∧ ConnectedOnVertices G0 p ∧ TwinFree G0 p ∧ Rigid G0 p ∧
      ∃ φ : periodic G0 p ≃g periodic G0 p,
        ¬ ∃ ρ : Equiv.Perm G0.edgeSet,
          ∀ (e e' : G0.edgeSet) (z z' : ℤ × ℤ),
            (copy p z (e : Sym2 (Fin k))).map φ = copy p z' (e' : Sym2 (Fin k)) → ρ e = e' := by
  sorry

end OMA.S_mo_244692
