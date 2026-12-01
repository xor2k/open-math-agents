import OMAStatements.S_mo_270853

open scoped BigOperators

namespace OMA.S_mo_270853

/-- At a node, only its own Lagrange basis polynomial contributes to the value.
adapted from `lagrangePoly_eval` in proofs/Erdos145.erdos_145.variants.lt_eleven_thirds.R1.H2.R1.H2.lean -/
private theorem interpolant_at_node {s : Finset ℂ} (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ s) :
    (Lagrange.interpolate s id f).eval z = f z := by
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem z hz]
  · have hself : (Lagrange.basis s id z).eval z = 1 :=
      Lagrange.eval_basis_self (v := id) Function.injective_id.injOn hz
    rw [Polynomial.eval_mul, Polynomial.eval_C, hself, mul_one]
  · intro w _ hw
    have hzero : (Lagrange.basis s id w).eval z = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hw hz
    rw [Polynomial.eval_mul, hzero, mul_zero]

end OMA.S_mo_270853

open OMA.S_mo_270853

theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  classical
  intro m n a b hmn _ v
  let nodes := Finset.univ.image v
  have mem_nodes (z : ℂ) : z ∈ nodes ↔ ∃ i, v i = z := by
    simp [nodes]
  constructor
  · rintro ⟨x, hx⟩
    have consistent (i j : Fin m) (hij : v i = v j) : b i = b j := by
      rw [← hx i, ← hx j, hij]
    refine ⟨consistent, ?_⟩
    intro s hs i
    have hs_nodes : s = nodes := Finset.ext fun z => (hs z).trans (mem_nodes z).symm
    have hcard : s.card ≤ m := by
      rw [hs_nodes]
      simpa [nodes] using (Finset.card_image_le (s := Finset.univ) (f := v))
    let p := Lagrange.interpolate s id (nodeValue v b)
    have hdegree : p.natDegree < n + 1 := by
      apply Nat.lt_succ_of_le
      apply Polynomial.natDegree_le_of_degree_le
      have h := Lagrange.degree_interpolate_lt (nodeValue v b)
        (s := s) (v := id) Function.injective_id.injOn
      exact h.le.trans (WithBot.coe_le_coe.mpr (hcard.trans hmn.le))
    have hi : ∃ k, v k = v i := ⟨i, rfl⟩
    have hvalue : nodeValue v b (v i) = b i := by
      rw [nodeValue, dif_pos hi]
      exact consistent hi.choose i hi.choose_spec
    change (∑ j : Fin (n + 1), v i ^ j.val * p.coeff j.val) = b i
    calc
      (∑ j : Fin (n + 1), v i ^ j.val * p.coeff j.val) = p.eval (v i) := by
        rw [Fin.sum_univ_eq_sum_range (fun j => v i ^ j * p.coeff j),
          Polynomial.eval_eq_sum_range' hdegree]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = nodeValue v b (v i) := interpolant_at_node _ ((hs (v i)).mpr hi)
      _ = b i := hvalue
  · rintro ⟨_, hinterp⟩
    exact ⟨fun j => (Lagrange.interpolate nodes id (nodeValue v b)).coeff j.val,
      hinterp nodes mem_nodes⟩
