import OMAStatements.S_arxiv_2011_04915

open OMA.S_arxiv_2011_04915
open scoped BigOperators

private theorem partition_disjointUnion {V W E F : Type*}
    [Fintype V] [Fintype W] [Fintype E] [Fintype F] {K : ℕ}
    (G : Decoration V E K) (H : Decoration W F K) :
    (G.disjointUnion H).partition = G.partition * H.partition := by
  classical
  let _ : DecidableEq (V ⊕ W) := Classical.decEq _
  unfold Decoration.partition
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Fin K))
  intro φ
  simp only [Fintype.prod_sum_type, Decoration.disjointUnion, Sum.elim_inl, Sum.elim_inr,
    Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd]
  exact mul_mul_mul_comm _ _ _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K _ G H _ _ hG hH k
  have hG₀ : G.partition ≠ 0 := fun h => hG (by simp [h])
  have hH₀ : H.partition ≠ 0 := fun h => hH (by simp [h])
  rw [partition_disjointUnion, inverseRootSum, Polynomial.roots_mul (mul_ne_zero hG₀ hH₀),
    Multiset.map_add, Multiset.sum_add]
  rfl
