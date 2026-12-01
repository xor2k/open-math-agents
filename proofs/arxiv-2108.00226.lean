import OMAStatements.S_arxiv_2108_00226

namespace OMA.ArXiv210800226Proof

open Finset OMA.S_arxiv_2108_00226

private theorem expand_one {R : Type*} [CommSemiring R] {m : ℕ}
    (p : Fin m → R) (x : R) :
    (∏ j, (1 + p j * x)) =
      ∑ a : Fin (m + 1), ((univ : Finset (Fin m)).val.map p).esymm a * x ^ (a : ℕ) := by
  have hcard : ∀ t ∈ (univ : Finset (Fin m)).powerset, t.card ∈ range (m + 1) := by
    intro t _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ t))
  rw [prod_one_add, Fin.sum_univ_eq_sum_range
    (fun a => ((univ : Finset (Fin m)).val.map p).esymm a * x ^ a) (m + 1)]
  calc
    _ = ∑ a ∈ range (m + 1), ∑ t ∈ (univ : Finset (Fin m)).powersetCard a,
        ∏ j ∈ t, p j * x := by
      simp only [powersetCard_eq_filter]
      exact (sum_fiberwise_of_maps_to hcard _).symm
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      rw [esymm_map_val, sum_mul]
      refine sum_congr rfl fun t ht => ?_
      rw [prod_mul_distrib, Finset.prod_const, (mem_powersetCard.mp ht).2]

end OMA.ArXiv210800226Proof

open Finset OMA.S_arxiv_2108_00226 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00226.main := by
  intro R _ m n p v
  simp_rw [ArXiv210800226Proof.expand_one p]
  rw [Fintype.prod_sum]
  calc
    _ = ∑ μ ∈ (univ : Finset (Fin n → Fin (m + 1))).image parts,
        ∑ k ∈ univ.filter (fun k => parts k = μ),
          elementaryProduct p (parts k) * ∏ i, v i ^ (k i : ℕ) := by
      simp only [monomialSymmetric, mul_sum]
      refine sum_congr rfl fun μ _ => sum_congr rfl fun k hk => ?_
      rw [(mem_filter.mp hk).2]
    _ = ∑ k : Fin n → Fin (m + 1),
        elementaryProduct p (parts k) * ∏ i, v i ^ (k i : ℕ) :=
      sum_fiberwise_of_maps_to (fun k hk => mem_image_of_mem parts hk) _
    _ = _ := by
      simp only [elementaryProduct, parts, Multiset.map_map, Function.comp_apply,
        prod_map_val, prod_mul_distrib]
