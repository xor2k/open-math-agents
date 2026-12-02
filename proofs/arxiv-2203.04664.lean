import OMAStatements.S_arxiv_2203_04664
import Mathlib

namespace OMA.P2203
open SimpleGraph

lemma fwd (V : Type) [Fintype V] (G : SimpleGraph V) (hT : G.IsTree) (p : V → EuclideanSpace ℝ (Fin 2))
    (hg : ∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)) :
    ∀ u v t, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u t →
        dist (p t) (p u) < dist (p t) (p v) := by
  classical
  intro u v t huv hr
  have hv : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun x => ¬ (G.deleteEdges {s(u, v)}).Reachable u x)
    (fun x => dist (p x) (p t)) ⟨v, by simpa using hv⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hmin
  have hxt : x ≠ t := by
    rintro rfl; exact hx hr
  obtain ⟨y, hxy, hlt⟩ := hg x t hxt
  have hy : (G.deleteEdges {s(u, v)}).Reachable u y := by
    by_contra hy
    have := hmin y hy
    linarith
  by_cases he : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (by rw [h1]) hx
    · rw [h1, h2] at hlt
      rw [_root_.dist_comm (p t) (p u), _root_.dist_comm (p t) (p v)]
      exact hlt
  · exfalso
    apply hx
    have hadj : (G.deleteEdges {s(u, v)}).Adj y x := by
      rw [deleteEdges_adj]
      refine ⟨hxy.symm, ?_⟩
      intro h
      apply he
      rw [Set.mem_singleton_iff] at h
      rw [Sym2.eq_swap]; exact h
    exact hy.trans hadj.reachable

lemma bwd (V : Type) [Fintype V] (G : SimpleGraph V) (hT : G.IsTree) (p : V → EuclideanSpace ℝ (Fin 2))
    (hh : ∀ u v t, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u t →
        dist (p t) (p u) < dist (p t) (p v)) :
    ∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t) := by
  classical
  intro s t hst
  obtain ⟨w⟩ := hT.connected.preconnected s t
  have hpath := w.bypass_isPath
  generalize w.bypass = q at hpath
  cases q with
  | nil => exact absurd rfl hst
  | @cons _ u _ h q =>
    rw [Walk.cons_isPath_iff] at hpath
    obtain ⟨hq, hs⟩ := hpath
    refine ⟨u, h, ?_⟩
    have hedges : ∀ e ∈ q.edges, e ∉ ({s(u, s)} : Set (Sym2 V)) := by
      intro e he hmem
      rw [Set.mem_singleton_iff] at hmem
      subst hmem
      exact hs (q.snd_mem_support_of_mem_edges he)
    have hr : (G.deleteEdges {s(u, s)}).Reachable u t := ⟨q.toDeleteEdges _ hedges⟩
    have := hh u s t h.symm hr
    rw [_root_.dist_comm (p t) (p u), _root_.dist_comm (p t) (p s)] at this
    exact this

end OMA.P2203

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main := by
  intro V _ G hT p
  exact ⟨OMA.P2203.fwd V G hT p, OMA.P2203.bwd V G hT p⟩
