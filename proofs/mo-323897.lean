import OMAStatements.S_mo_323897
import Mathlib

namespace P323897
open OMA.S_mo_323897

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {color : Fin n → Fin n → Fin k} {wanted : Fin n → Fin k}

lemma same_class (hc : ∀ u v, G.Adj u v → color u v = color v u) {M : G.Subgraph}
    (hM : Realizes color wanted M) {u v : Fin n} (h : M.Adj u v) : wanted u = wanted v := by
  rw [← hM.2 u v h, ← hM.2 v u h.symm]
  exact hc u v (M.adj_sub h)

def restr (_hc : ∀ u v, G.Adj u v → color u v = color v u) (M : G.Subgraph)
    (hM : Realizes color wanted M) (a : Fin k) : (colorGraph G color wanted a).Subgraph where
  verts := Set.univ
  Adj u v := M.Adj u.val v.val
  adj_sub {u v} h := by
    refine ⟨M.adj_sub h, ?_, ?_⟩
    · rw [hM.2 _ _ h, u.2]
    · rw [hM.2 _ _ h.symm, v.2]
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => h.symm⟩

def glue (N : (a : Fin k) → (colorGraph G color wanted a).Subgraph) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ a, ∃ hu : wanted u = a, ∃ hv : wanted v = a, (N a).Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub {u v} h := by
    obtain ⟨a, hu, hv, h⟩ := h
    exact ((N a).adj_sub h).1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by
    obtain ⟨a, hu, hv, h⟩ := h
    exact ⟨a, hv, hu, h.symm⟩⟩

lemma restr_perfect (hc : ∀ u v, G.Adj u v → color u v = color v u) (M : G.Subgraph)
    (hM : Realizes color wanted M) (a : Fin k) : (restr hc M hM a).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro u
  obtain ⟨w, hw, huniq⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff (M := M)).1 hM.1 u.val
  have hwa : wanted w = a := by rw [← same_class hc hM hw, u.2]
  refine ⟨⟨w, hwa⟩, hw, ?_⟩
  intro y hy
  exact Subtype.ext (huniq y.val hy)

lemma glue_realizes (N : (a : Fin k) → (colorGraph G color wanted a).Subgraph)
    (hN : ∀ a, (N a).IsPerfectMatching) : Realizes color wanted (glue N) := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨w, hw, huniq⟩ :=
      (SimpleGraph.Subgraph.isPerfectMatching_iff (M := N (wanted u))).1 (hN (wanted u)) ⟨u, rfl⟩
    refine ⟨w.val, ⟨wanted u, rfl, w.2, hw⟩, ?_⟩
    rintro y ⟨a, hu, hy, h⟩
    subst hu
    exact congrArg Subtype.val (huniq ⟨y, hy⟩ h)
  · rintro u v ⟨a, hu, hv, h⟩
    rw [((N a).adj_sub h).2.1, hu]

end P323897

open OMA.S_mo_323897 P323897 in
theorem OMA.solution : type_of% @OMA.S_mo_323897.main := by
  intro n k G color wanted hc
  refine ⟨{
    toFun := fun M a => ⟨restr hc M.1 M.2 a, restr_perfect hc M.1 M.2 a⟩
    invFun := fun N => ⟨glue (fun a => (N a).1), glue_realizes _ (fun a => (N a).2)⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rintro ⟨M, hM⟩
    apply Subtype.ext
    simp only
    ext u v
    · simp only [glue, Set.mem_univ, true_iff]
      exact hM.1.2 u
    · simp only [glue, restr]
      constructor
      · rintro ⟨a, hu, hv, h⟩
        exact h
      · intro h
        exact ⟨wanted u, rfl, (same_class hc hM h).symm, h⟩
  · intro N
    funext a
    apply Subtype.ext
    simp only
    ext u v
    · simp only [restr, Set.mem_univ, true_iff]
      exact (N a).2.2 u
    · simp only [glue, restr]
      constructor
      · rintro ⟨b, hu, hv, h⟩
        have hb : b = a := hu.symm.trans u.2
        subst hb
        exact h
      · intro h
        exact ⟨a, u.2, v.2, h⟩
