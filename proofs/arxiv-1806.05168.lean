import OMAStatements.S_arxiv_1806_05168

open OMA.S_arxiv_1806_05168
open scoped BigOperators

lemma merge_lowering_identity {W : Type*} [AddCommGroup W]
    (s : W →+ W) (x : TwoLabels W) :
    merge (lowerTwo s x) =
      lowerOne s (merge x) + turnerMerge x + turnerMerge x := by
  apply Prod.ext <;> simp [merge, lowerOne, lowerTwo, turnerMerge] <;> abel

lemma split_lowering_identity {W : Type*} [AddCommGroup W]
    (s : W →+ W) (y : Labels W) :
    split (lowerOne s y) =
      lowerTwo s (split y) - turnerSplit y - turnerSplit y := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [split, lowerOne, lowerTwo, turnerSplit]

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_05168.main := by
  intro I W T _ _ _ s ν m d hm hd x y B hB
  let M : T := ∑ i, m i (turnerMerge (x i))
  let D : T := ∑ i, d i (turnerSplit (y i))
  have hν : ν (differential m d x y) = ν B + ν B := by
    rw [hB, map_add]
  have hdiff :
      differential m d (fun i => lowerTwo (s i) (x i))
          (fun i => lowerOne (s i) (y i)) =
        ν (differential m d x y) + M + M - D - D := by
    unfold differential
    simp only [merge_lowering_identity, split_lowering_identity, map_add, map_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, map_sum, hm, hd, M, D]
    abel
  refine ⟨ν B + M - D, ν B - D, ?_, ?_⟩
  · rw [hdiff, hν]
    abel
  · change ν B + M - D + ν B = M + D + (ν B - D + (ν B - D))
    abel
