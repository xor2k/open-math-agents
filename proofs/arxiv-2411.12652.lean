import OMAStatements.S_arxiv_2411_12652

open OMA.S_arxiv_2411_12652
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn homega
  constructor
  · simp only [Component.excess, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hg, hn, homega]
    ring
  · intro i _
    unfold Component.excess Component.genus
    by_contra h
    have hAttached := (C i).attached
    have hLoops : (C i).loops = 0 := by omega
    have hEpsilon : (C i).epsilon = 0 := by omega
    have hNumbered : (C i).numbered = 0 := by omega
    have hTree := (C i).treeLegs hLoops
    have hOmega : (C i).omega = 2 := by omega
    exact (C i).noOmegaEdge hLoops hEpsilon hNumbered hOmega
