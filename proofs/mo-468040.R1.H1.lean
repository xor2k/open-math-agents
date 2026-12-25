import OMAReductions.R_mo_468040_R1

/-! Credit: @bigdegenenergy. -/

open MvPolynomial
open OMA.S_mo_468040 (graphPolynomial completeMultipartite)

namespace Octahedral

private abbrev V := Fin 3 ×ₗ Fin 2
private def vertex (i : Fin 3) (j : Fin 2) : V := toLex (i, j)

private def edges : List (V × V) :=
  [(vertex 0 0, vertex 1 0), (vertex 0 0, vertex 1 1),
   (vertex 0 1, vertex 1 0), (vertex 0 1, vertex 1 1),
   (vertex 0 0, vertex 2 0), (vertex 0 0, vertex 2 1),
   (vertex 0 1, vertex 2 0), (vertex 0 1, vertex 2 1),
   (vertex 1 0, vertex 2 0), (vertex 1 0, vertex 2 1),
   (vertex 1 1, vertex 2 0), (vertex 1 1, vertex 2 1)]

private theorem mem_edges : ∀ p : V × V, p ∈ edges ↔ (ofLex p.1).1 < (ofLex p.2).1 := by
  decide

private theorem edge_iff (v w : V) :
    (v < w ∧ (completeMultipartite 3 2).Adj v w) ↔ (ofLex v).1 < (ofLex w).1 := by
  rw [completeMultipartite, SimpleGraph.fromRel_adj, Prod.Lex.lt_iff]
  constructor
  · rintro ⟨h | ⟨h, _⟩, _, hn | hn⟩
    · exact h
    · exact h
    · exact (hn h).elim
    · exact (hn h.symm).elim
  · intro h
    exact ⟨Or.inl h, fun e => h.ne (congrArg (fun x => (ofLex x).1) e), Or.inl h.ne⟩

private noncomputable def factor (p : V × V) : MvPolynomial V ℤ := X p.1 - X p.2

private theorem polynomial_eq : graphPolynomial (completeMultipartite 3 2) =
    (edges.map factor).prod := by
  have hn : edges.Nodup := by decide
  rw [← List.prod_toFinset factor hn]
  unfold graphPolynomial
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact (edge_iff p.1 p.2).trans (mem_edges p).symm

private def decAt (d : V → ℕ) (v : V) : V → ℕ :=
  fun x => d x - if v = x then 1 else 0

-- Compute just the requested coefficient, decrementing the exponent at
-- the chosen endpoint of each edge and keeping the sign of that endpoint.
private def count : List (V × V) → (V → ℕ) → ℤ
  | [], d => if ∀ v, d v = 0 then 1 else 0
  | (u,v) :: l, d =>
      (if d u = 0 then 0 else count l (decAt d u)) -
      (if d v = 0 then 0 else count l (decAt d v))

private theorem exp_sub (d : V → ℕ) (v : V) :
    Finsupp.equivFunOnFinite.symm d - Finsupp.single v 1 =
    Finsupp.equivFunOnFinite.symm (decAt d v) := by
  ext x
  simp [Finsupp.coe_tsub, Finsupp.coe_equivFunOnFinite_symm, decAt, Finsupp.single_apply]

private theorem coeff_shift (d : V → ℕ) (v : V) (p : MvPolynomial V ℤ) :
    coeff (Finsupp.equivFunOnFinite.symm d) (X v * p) =
      if d v = 0 then 0 else coeff (Finsupp.equivFunOnFinite.symm (decAt d v)) p := by
  rw [coeff_X_mul', exp_sub]
  simp

private theorem coeff_eq_count (l : List (V × V)) (d : V → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm d) (l.map factor).prod = count l d := by
  induction l generalizing d with
  | nil =>
    have hz : (0 = Finsupp.equivFunOnFinite.symm d) ↔ ∀ v, d v = 0 := by
      rw [Finsupp.ext_iff]
      simp [eq_comm]
    simp only [List.map_nil, List.prod_nil, count, coeff_one, hz]
  | cons e l ih =>
    rcases e with ⟨u, v⟩
    simp only [List.map_cons, List.prod_cons, factor,
      sub_mul, coeff_sub, coeff_shift, count]
    congr 1 <;> split <;> simp_all

end Octahedral

open Octahedral in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_468040_R1.H1 := by
  unfold OMA.R_mo_468040_R1.H1
  rw [polynomial_eq, coeff_eq_count]
  decide
