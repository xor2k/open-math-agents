import OMAStatements.S_arxiv_2111_04401

open OMA.S_arxiv_2111_04401
open Finset Set

lemma OMA.partitionWeight_indicator_tsupport_subset {n : ℕ}
    (B : Fin n → ℝ → ℝ) (s : Finset (Fin n)) (A : Set ℝ) :
    tsupport (A.indicator (partitionWeight B s)) ⊆
      ⋃ i ∈ (↑s : Set (Fin n)), tsupport (A.indicator (B i)) := by
  classical
  change closure (Function.support (A.indicator (partitionWeight B s))) ⊆ _
  apply closure_minimal
  · intro x hx
    change A.indicator (partitionWeight B s) x ≠ 0 at hx
    by_contra hout
    apply hx
    by_cases hA : x ∈ A
    · rw [Set.indicator_of_mem hA]
      unfold partitionWeight
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hBi
      apply hout
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
      refine subset_tsupport (A.indicator (B i)) ?_
      change A.indicator (B i) x ≠ 0
      simpa only [Set.indicator_of_mem hA] using hBi
    · simp [Set.indicator_apply, hA]
  · exact isClosed_biUnion_finset (s := s) (fun i _ => isClosed_tsupport (A.indicator (B i)))

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  classical
  intro n m cells B smooth _hcells hpoly hdiff hpartition
  dsimp only
  have hdB : ContDiffOn ℝ 1 (partitionWeight B smooth) (Set.Icc 0 1) := by
    unfold partitionWeight
    exact ContDiffOn.sum (s := smooth) (f := B) hdiff
  have hdOne : ContDiffOn ℝ 1 (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) :=
    contDiffOn_const
  have hpolyB : PolynomialOnCells cells (partitionWeight B smooth) := by
    intro j
    choose p hp using (fun i => hpoly i j)
    refine ⟨∑ i ∈ smooth, p i, ?_⟩
    intro x hx
    change (∑ i ∈ smooth, B i x) = (∑ i ∈ smooth, p i).eval x
    first
    | rw [Polynomial.eval_finsetSum]
    | rw [Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl (fun i _ => hp i hx)
  have hpolyQ : PolynomialOnCells cells (fun x => 1 - partitionWeight B smooth x) := by
    intro j
    obtain ⟨p, hp⟩ := hpolyB j
    refine ⟨1 - p, ?_⟩
    intro x hx
    change 1 - partitionWeight B smooth x = (1 - p).eval x
    rw [Polynomial.eval_sub, Polynomial.eval_one, hp hx]
  refine ⟨hdB, hdOne.sub hdB, hpolyB, hpolyQ,
    OMA.partitionWeight_indicator_tsupport_subset B smooth _, ?_, ?_⟩
  · have hindicator :
        (Set.Icc (0 : ℝ) 1).indicator (fun x => 1 - partitionWeight B smooth x) =
          (Set.Icc (0 : ℝ) 1).indicator (partitionWeight B smoothᶜ) := by
      funext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hx]
        have hsum : partitionWeight B smooth x + partitionWeight B smoothᶜ x = 1 :=
          (Finset.sum_add_sum_compl smooth (fun i => B i x)).trans (hpartition x hx)
        linarith only [hsum]
      · simp [Set.indicator_apply, hx]
    rw [hindicator]
    exact OMA.partitionWeight_indicator_tsupport_subset B smoothᶜ _
  · intro x _
    ring
