import OMAStatements.S_mo_257015
import Mathlib

namespace OMA.S_mo_257015

lemma good_iff {n : ℕ} (d : ℕ) (m : Mask n) (G : SimpleGraph (Fin n)) (hG : graph m = G)
    [DecidableRel G.Adj] :
    Good d m ↔ G.IsSRGWith n d 0 1 := by
  subst hG
  unfold Good
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro v; convert h1 v
    · intro v w hvw; convert h2 v w hvw
    · intro v w hne hnadj; convert h3 v w hne hnadj
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v; convert h1 v
    · intro v w hvw; convert h2 v w hvw
    · intro v w hne hnadj; convert h3 hne hnadj

lemma gen (n d : ℕ) : (∃ m : Mask n, Good d m) ↔
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsSRGWith n d 0 1 := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨graph m, inferInstance, (good_iff d m _ rfl).1 hm⟩
  · rintro ⟨G, inst, hG⟩
    have hgm : graph (fun i j => decide (G.Adj i j)) = G := by
      ext i j
      simp only [graph, SimpleGraph.fromRel_adj, decide_eq_true_eq]
      constructor
      · rintro ⟨-, h | h⟩
        · exact h
        · exact h.symm
      · intro h; exact ⟨G.ne_of_adj h, Or.inl h⟩
    exact ⟨fun i j => decide (G.Adj i j), (good_iff d _ G hgm).2 hG⟩

end OMA.S_mo_257015

theorem OMA.solution : type_of% @OMA.S_mo_257015.main := by
  unfold OMA.S_mo_257015.search
  rw [decide_eq_true_iff]
  exact OMA.S_mo_257015.gen _ _
