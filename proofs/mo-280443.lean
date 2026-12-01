import OMAStatements.S_mo_280443
import Mathlib

/-! We use the Nash–Williams induced-edge criterion discussed by Brendan McKay.
The forest exchange lemmas adapted from `ExchangeStep` and its lemmas in
`oeis-a047212.lean` are extended to allow different permitted edges in each forest. -/

section

open Finset Fintype SimpleGraph Function

namespace NashWilliamsTutte

variable {V : Type*}

/-- Reachability transfers along a map that sends adjacent vertices to reachable ones. -/
theorem reachable_map_of_adj {W : Type*} {A : SimpleGraph V} {B : SimpleGraph W} (g : V → W)
    (h : ∀ a b, A.Adj a b → B.Reachable (g a) (g b)) {a b : V} (hab : A.Reachable a b) :
    B.Reachable (g a) (g b) := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- Disjointness of simple graphs in terms of adjacency. -/
theorem disjoint_iff_adj {A B : SimpleGraph V} :
    Disjoint A B ↔ ∀ a b, A.Adj a b → ¬ B.Adj a b := by
  rw [← disjoint_edgeSet, Set.disjoint_left]
  constructor
  · intro h a b ha hb
    exact h (show s(a, b) ∈ A.edgeSet from ha) hb
  · intro h e
    induction e using Sym2.ind with
    | _ a b => exact fun ha hb ↦ h a b ha hb

/-- The sum of the sizes of pairwise disjoint subsets of a finite set is at most its size. -/
theorem sum_ncard_le_of_pairwise_disjoint {ι α : Type*} [Fintype ι] [Finite α] (A : ι → Set α)
    (B : Set α) (hAB : ∀ i, A i ⊆ B) (hd : Pairwise (Disjoint on A)) :
    ∑ i, (A i).ncard ≤ B.ncard := by
  have h := Set.ncard_iUnion_of_finite (s := A) (fun i ↦ Set.toFinite _) hd
  rw [finsum_eq_sum_of_fintype] at h
  rw [← h]
  exact Set.ncard_le_ncard (Set.iUnion_subset hAB)

/-- A forest on a finite nonempty vertex type has at most `|V| - 1` edges, and exactly `|V| - 1`
only if it is a tree. -/
theorem IsAcyclic.ncard_edgeSet_add_one_le [Finite V] [Nonempty V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) :
    F.edgeSet.ncard + 1 ≤ Nat.card V ∧ (Nat.card V ≤ F.edgeSet.ncard + 1 → F.IsTree) := by
  obtain ⟨T, hFT, hT⟩ := exists_maximal_isAcyclic_of_le_isAcyclic (le_top : F ≤ ⊤) hF
  have hT' : T.IsTree := by
    rw [← maximal_isAcyclic_iff_isTree]
    exact ⟨hT.1.2, fun H hH hle ↦ hT.2 ⟨le_top, hH⟩ hle⟩
  have hcard := (isTree_iff_connected_and_card.1 hT').2
  rw [Nat.card_coe_set_eq] at hcard
  have hsub : F.edgeSet ⊆ T.edgeSet := edgeSet_mono hFT
  have hle : F.edgeSet.ncard ≤ T.edgeSet.ncard := Set.ncard_le_ncard hsub
  refine ⟨by omega, fun h ↦ ?_⟩
  have heq : F.edgeSet = T.edgeSet := Set.eq_of_subset_of_ncard_le hsub (by omega)
  rwa [edgeSet_inj.1 heq]

/-- Deleting an edge of the unique path between `u` and `v` in a forest disconnects `u` from
`v`. -/
theorem not_reachable_deleteEdges_of_mem_edges {F : SimpleGraph V} (hF : F.IsAcyclic) {u v x y : V}
    (p : F.Walk u v) (hp : p.IsPath) (he : s(x, y) ∈ p.edges) :
    ¬ (F.deleteEdges {s(x, y)}).Reachable u v := by
  classical
  rintro ⟨q⟩
  have hq : (q.bypass.mapLe (deleteEdges_le _)).IsPath := (Walk.isPath_mapLe _).2 q.bypass_isPath
  have := (hF.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, hq⟩
  simp only [Subtype.mk.injEq] at this
  rw [this, Walk.edges_mapLe_eq_edges] at he
  have := q.bypass.edges_subset_edgeSet he
  simp [edgeSet_deleteEdges] at this

end NashWilliamsTutte

namespace ColorCappedForests

open Finset Fintype SimpleGraph Function NashWilliamsTutte
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {C : Fin k → SimpleGraph V}
theorem total_update (F : Fin k → SimpleGraph V) (i : Fin k) (X : SimpleGraph V) :
    totalEdges (update F i X) + (F i).edgeSet.ncard = totalEdges F + X.edgeSet.ncard := by
  simp only [totalEdges]
  rw [show (fun j ↦ (update F i X j).edgeSet.ncard) =
      update (fun j ↦ (F j).edgeSet.ncard) i X.edgeSet.ncard from
    funext fun j ↦ apply_update (fun _ (H : SimpleGraph V) ↦ H.edgeSet.ncard) F i X j]
  rw [Finset.sum_update_of_mem (mem_univ i), Finset.sdiff_singleton_eq_erase]
  have := Finset.add_sum_erase univ (fun j ↦ (F j).edgeSet.ncard) (mem_univ i)
  omega

theorem Uncovered.adj_iff {F : Fin k → SimpleGraph V} {u v : V} (h : Uncovered G F u v) {j : Fin k}
    {a b : V} (hab : s(a, b) = s(u, v)) : ¬ (F j).Adj a b := by
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.2 j
  · exact fun h' ↦ h.2 j h'.symm

theorem adj_new {F : SimpleGraph V} {x y u v a b : V}
    (h : (F.deleteEdges {s(x, y)} ⊔ edge u v).Adj a b) :
    (F.Adj a b ∧ s(a, b) ≠ s(x, y)) ∨ s(a, b) = s(u, v) := by
  rcases h with h | h
  · rw [deleteEdges_adj] at h
    exact Or.inl ⟨h.1, h.2⟩
  · rw [edge_adj] at h
    right
    rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/-- Replacing `F i` by a graph `X ≤ G` whose edges are edges of `F i` or uncovered edges keeps
the family valid, provided `X` is acyclic. -/
theorem ValidForests.update {F : Fin k → SimpleGraph V} (hF : ValidForests G C F)
    (i : Fin k) {X : SimpleGraph V}
    (hXG : X ≤ G ⊓ C i) (hX : X.IsAcyclic)
    (hXadj : ∀ a b, X.Adj a b → (F i).Adj a b ∨ ∀ j, ¬ (F j).Adj a b) :
    ValidForests G C (update F i X) := by
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · by_cases hj : j = i
    · subst hj; simpa only [update_self] using And.intro hXG hX
    · simpa [hj] using hF.1 j
  · have key : ∀ j, j ≠ i → Disjoint X (F j) := by
      intro j hji
      rw [disjoint_iff_adj]
      intro a b hab
      rcases hXadj a b hab with h | h
      · exact (disjoint_iff_adj.1 (hF.2 (Ne.symm hji))) a b h
      · exact h j
    by_cases h₁ : j₁ = i
    · subst h₁
      simpa [Ne.symm hj] using key j₂ (Ne.symm hj)
    · by_cases h₂ : j₂ = i
      · subst h₂
        simpa [h₁] using (key j₁ h₁).symm
      · simpa [h₁, h₂] using hF.2 hj

theorem ExchangeStep.valid {F F' : Fin k → SimpleGraph V} (hF : ValidForests G C F)
    (h : ExchangeStep G C F F') :
    ValidForests G C F' := by
  obtain ⟨i, u, v, x, y, huv, huC, hxy, hac, rfl⟩ := h
  refine hF.update i (sup_le ((deleteEdges_le _).trans (hF.1 i).1)
    ((edge_le_iff _).2 (Or.inr ⟨huv.1, huC⟩))) hac fun a b hab ↦ ?_
  rcases adj_new hab with h | h
  · exact Or.inl h.1
  · exact Or.inr fun j ↦ huv.adj_iff h

theorem ExchangeStep.total_eq [Finite V] {F F' : Fin k → SimpleGraph V} (h : ExchangeStep G C F F') :
    totalEdges F' = totalEdges F := by
  obtain ⟨i, u, v, x, y, huv, huC, hxy, hac, rfl⟩ := h
  have h1 := total_update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)
  have hne : u ≠ v := huv.1.ne
  have h2 : ((F i).deleteEdges {s(x, y)} ⊔ edge u v).edgeSet.ncard = (F i).edgeSet.ncard := by
    rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne hne,
      Set.ncard_union_eq (s := (F i).edgeSet \ {s(x, y)})
        (Set.disjoint_singleton_right.2 fun h ↦ huv.2 i h.1) (Set.toFinite _)
        (Set.toFinite _), Set.ncard_singleton]
    exact Set.ncard_sdiff_singleton_add_one (show s(x, y) ∈ (F i).edgeSet from hxy)
      (Set.toFinite _)
  omega

/-- In a family with the maximum total number of edges, the endpoints of an uncovered edge are
joined in every forest. -/
theorem reachable_of_uncovered [Finite V] {F : Fin k → SimpleGraph V} (hF : ValidForests G C F)
    (hmax : ∀ F' : Fin k → SimpleGraph V, ValidForests G C F' → totalEdges F' ≤ totalEdges F)
    {u v : V}
    (huv : Uncovered G F u v) (i : Fin k) (huC : (C i).Adj u v) :
    (F i).Reachable u v := by
  by_contra h
  have hval : ValidForests G C (update F i (F i ⊔ edge u v)) := by
    refine hF.update i (sup_le (hF.1 i).1 ((edge_le_iff _).2 (Or.inr ⟨huv.1, huC⟩)))
      ((hF.1 i).2.sup_edge_of_not_reachable h) fun a b hab ↦ ?_
    rcases hab with hab | hab
    · exact Or.inl hab
    · right
      intro j
      apply huv.adj_iff
      rw [edge_adj] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  have h1 := total_update F i (F i ⊔ edge u v)
  have h2 : (F i ⊔ edge u v).edgeSet.ncard = (F i).edgeSet.ncard + 1 := by
    rw [edgeSet_sup, edgeSet_edge_of_ne huv.1.ne,
      Set.ncard_union_eq
        (Set.disjoint_singleton_right.2 (show s(u, v) ∉ (F i).edgeSet from huv.2 i))
        (Set.toFinite _)
        (Set.toFinite _), Set.ncard_singleton]
  have h3 := hmax _ hval
  omega

theorem ExchangeStep.uncovered {F : Fin k → SimpleGraph V} (hF : ValidForests G C F)
    {i : Fin k} {u v x y : V}
    (huv : Uncovered G F u v) (hxy : (F i).Adj x y) :
    Uncovered G (update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)) x y := by
  refine ⟨((hF.1 i).1 hxy).1, fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    intro h
    rcases adj_new h with h | h
    · exact h.2 rfl
    · exact huv.adj_iff h hxy
  · simp only [update_of_ne hj]
    exact disjoint_iff_adj.1 (hF.2 (Ne.symm hj)) x y hxy


section

theorem exchangeGraph_adj {F₀ : Fin k → SimpleGraph V} {a b : V} :
    (exchangeGraph G C F₀).Adj a b ↔
      ∃ F, Relation.ReflTransGen (ExchangeStep G C) F₀ F ∧ Uncovered G F a b :=
  Iff.rfl

variable [Finite V] {F₀ : Fin k → SimpleGraph V}

theorem reach_valid (hF₀ : ValidForests G C F₀) {F : Fin k → SimpleGraph V} (hF : Relation.ReflTransGen (ExchangeStep G C) F₀ F) :
    ValidForests G C F ∧ totalEdges F = totalEdges F₀ := by
  induction hF with
  | refl => exact ⟨hF₀, rfl⟩
  | tail _ hstep ih => exact ⟨hstep.valid ih.1, hstep.total_eq.trans ih.2⟩

theorem reach_uncovered_reachable (hF₀ : ValidForests G C F₀)
    (hmax : ∀ F : Fin k → SimpleGraph V, ValidForests G C F → totalEdges F ≤ totalEdges F₀) {F : Fin k → SimpleGraph V}
    (hF : Relation.ReflTransGen (ExchangeStep G C) F₀ F) {u v : V}
    (huv : Uncovered G F u v) (i : Fin k) (huC : (C i).Adj u v) :
    (F i ⊓ exchangeGraph G C F₀).Reachable u v := by
  classical
  obtain ⟨hval, htot⟩ := reach_valid hF₀ hF
  have hr := reachable_of_uncovered hval (fun F' hF' ↦ htot ▸ hmax F' hF') huv i huC
  obtain ⟨w⟩ := hr
  set p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  refine ⟨p.transfer _ fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (F i).Adj x y := p.edges_subset_edgeSet he
    refine ⟨hxy, exchangeGraph_adj.2
      ⟨update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v), ?_,
        ExchangeStep.uncovered hval huv hxy⟩⟩
    refine hF.tail ⟨i, u, v, x, y, huv, huC, hxy, ?_, rfl⟩
    exact ((hval.1 i).2.anti (deleteEdges_le _)).sup_edge_of_not_reachable
      (not_reachable_deleteEdges_of_mem_edges (hval.1 i).2 p hp he)

theorem step_reachable_iff (hF₀ : ValidForests G C F₀)
    (hmax : ∀ F : Fin k → SimpleGraph V, ValidForests G C F → totalEdges F ≤ totalEdges F₀) {F F' : Fin k → SimpleGraph V}
    (hF : Relation.ReflTransGen (ExchangeStep G C) F₀ F) (hstep : ExchangeStep G C F F')
    (j : Fin k) (a b : V) :
    (F j ⊓ exchangeGraph G C F₀).Reachable a b ↔ (F' j ⊓ exchangeGraph G C F₀).Reachable a b := by
  classical
  have hF' : Relation.ReflTransGen (ExchangeStep G C) F₀ F' := hF.tail hstep
  have hval := (reach_valid hF₀ hF).1
  obtain ⟨i, u, v, x, y, huv, huC, hxy, hac, rfl⟩ := hstep
  by_cases hj : j = i
  swap
  · simp only [update_of_ne hj]
  subst hj
  simp only [update_self]
  constructor
  · refine reachable_map_of_adj id fun c d hcd ↦ ?_
    by_cases hc : s(c, d) = s(x, y)
    · have h := reach_uncovered_reachable hF₀ hmax hF' (ExchangeStep.uncovered (C := C) hval huv hxy) j (((hval.1 j).1 hxy).2)
      simp only [update_self] at h
      rcases Sym2.eq_iff.1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    · exact Adj.reachable
        ⟨Or.inl (deleteEdges_adj.2 ⟨hcd.1, fun h ↦ hc (Set.mem_singleton_iff.1 h)⟩), hcd.2⟩
  · refine reachable_map_of_adj id fun c d hcd ↦ ?_
    rcases adj_new hcd.1 with h | h
    · exact Adj.reachable ⟨h.1, hcd.2⟩
    · have h' := reach_uncovered_reachable hF₀ hmax hF huv j huC
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h'
      · exact h'.symm

theorem reach_reachable_iff (hF₀ : ValidForests G C F₀)
    (hmax : ∀ F : Fin k → SimpleGraph V, ValidForests G C F → totalEdges F ≤ totalEdges F₀) {F : Fin k → SimpleGraph V}
    (hF : Relation.ReflTransGen (ExchangeStep G C) F₀ F) (j : Fin k) (a b : V) :
    (F j ⊓ exchangeGraph G C F₀).Reachable a b ↔ (F₀ j ⊓ exchangeGraph G C F₀).Reachable a b := by
  induction hF with
  | refl => rfl
  | tail h hstep ih => exact (step_reachable_iff hF₀ hmax h hstep j a b).symm.trans ih


end

theorem exists_forests_core [Finite V] (G : SimpleGraph V) {k : ℕ} (C : Fin k → SimpleGraph V) :
    ∃ (F : Fin k → SimpleGraph V) (H : SimpleGraph V), (∀ i, F i ≤ G ⊓ C i ∧ (F i).IsAcyclic) ∧
      (Pairwise fun i j ↦ Disjoint (F i) (F j)) ∧ H ≤ G ∧
      (∀ i a b, H.Adj a b → (C i).Adj a b → (F i ⊓ H).Reachable a b) ∧
      (∀ a b, G.Adj a b → ¬ H.Adj a b → ∃ i, (F i).Adj a b) := by
  have : Finite (SimpleGraph V) := Finite.of_injective _ fun _ _ h ↦ SimpleGraph.ext h
  have hval0 : ValidForests G C (fun _ : Fin k ↦ (⊥ : SimpleGraph V)) :=
    ⟨fun _ ↦ ⟨bot_le, isAcyclic_bot⟩, fun _ _ _ ↦ disjoint_bot_left⟩
  obtain ⟨F₀, hF₀, hmax⟩ := Set.exists_max_image
    {F : Fin k → SimpleGraph V | ValidForests G C F} totalEdges (Set.toFinite _) ⟨_, hval0⟩
  refine ⟨F₀, exchangeGraph G C F₀, hF₀.1, hF₀.2, fun a b h ↦ ?_, fun i a b hab hC ↦ ?_,
    fun a b hab hH ↦ ?_⟩
  · obtain ⟨_, _, hu⟩ := exchangeGraph_adj.1 h
    exact hu.1
  · obtain ⟨F, hF, hu⟩ := exchangeGraph_adj.1 hab
    exact (reach_reachable_iff hF₀ hmax hF i a b).1 (reach_uncovered_reachable hF₀ hmax hF hu i hC)
  · by_contra h
    exact hH (exchangeGraph_adj.2 ⟨F₀, .refl, hab, fun j hj ↦ h ⟨j, hj⟩⟩)

end ColorCappedForests

open Finset Fintype SimpleGraph
namespace NashWilliamsTutte
/-- **Nash-Williams' arboricity theorem.** The edges of a finite graph can be covered by `k`
forests if and only if every nonempty set `S` of vertices spans at most `k (#S - 1)` edges. -/
theorem arboricity {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V, (∀ i, F i ≤ G ∧ (F i).IsAcyclic) ∧ G = ⨆ i, F i ∧
      Pairwise (fun i j ↦ Disjoint (F i) (F j))) ↔
      ∀ S : Finset V, S.Nonempty → (G.induce (S : Set V)).edgeSet.ncard ≤ k * (#S - 1) := by
  constructor
  · rintro ⟨F, hF, hG, _⟩ S hS
    have : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    have hcardS : Nat.card (S : Set V) = #S := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hsub : (G.induce (S : Set V)).edgeSet ⊆ ⋃ i, ((F i).induce (S : Set V)).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        rw [hG, iSup_adj] at hab
        obtain ⟨i, hi⟩ := hab
        exact Set.mem_iUnion.2 ⟨i, hi⟩
    calc (G.induce (S : Set V)).edgeSet.ncard
        ≤ ∑ i, ((F i).induce (S : Set V)).edgeSet.ncard :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_iUnion_le_of_fintype _)
      _ ≤ ∑ _i : Fin k, (#S - 1) := sum_le_sum fun i _ ↦ by
          have := (IsAcyclic.ncard_edgeSet_add_one_le ((hF i).2.induce (S : Set V))).1
          omega
      _ = k * (#S - 1) := by simp
  · intro hcond
    have := Fintype.ofFinite V
    classical
    obtain ⟨F, H, hF, hdisj, -, hreach₀, hcov⟩ :=
      ColorCappedForests.exists_forests_core G (fun _ : Fin k ↦ ⊤)
    have hreach (i : Fin k) (a b : V) (h : H.Reachable a b) : (F i ⊓ H).Reachable a b :=
      reachable_map_of_adj id (fun c d hcd ↦ hreach₀ i c d hcd hcd.ne) h
    refine ⟨F, fun i ↦ ⟨le_trans (hF i).1 inf_le_left, (hF i).2⟩,
      le_antisymm (fun u v huv ↦ ?_) (iSup_le fun i ↦ le_trans (hF i).1 inf_le_left), hdisj⟩
    rw [iSup_adj]
    by_contra hnot
    have hH : H.Adj u v := by
      by_contra h
      exact hnot (hcov u v huv h)
    let S : Finset V := univ.filter fun w ↦ H.Reachable u w
    have hu : u ∈ S := by simp [S]
    have hv : v ∈ S := by simpa [S] using hH.reachable
    have hcardS : Nat.card (S : Set V) = #S := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hconn : ∀ i, ((F i ⊓ H).induce (S : Set V)).Connected := by
      intro i
      have hS : (S : Set V) = ((F i ⊓ H).connectedComponentMk u).supp := by
        ext w
        simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
          ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        exact ⟨fun h ↦ (hreach i u w h).symm, fun h ↦ (h.mono inf_le_right).symm⟩
      rw [hS]
      exact ((F i ⊓ H).connectedComponentMk u).connected_toSimpleGraph
    let e : Sym2 (S : Set V) := s(⟨u, hu⟩, ⟨v, hv⟩)
    have he : e ∈ (G.induce (S : Set V)).edgeSet := huv
    have h1 := sum_ncard_le_of_pairwise_disjoint
      (fun i ↦ ((F i ⊓ H).induce (S : Set V)).edgeSet) ((G.induce (S : Set V)).edgeSet \ {e})
      (fun i x hx ↦ by
        induction x using Sym2.ind with
        | _ a b =>
          have hab : (F i ⊓ H).Adj a b := hx
          refine ⟨((hF i).1 hab.1).1, fun h ↦ ?_⟩
          rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot ⟨i, hab.1⟩
          · exact hnot ⟨i, hab.1.symm⟩)
      (fun i j hij ↦ by
        rw [Function.onFun, disjoint_edgeSet, disjoint_iff_adj]
        intro a b hi hj
        exact disjoint_iff_adj.1 (hdisj hij) a b hi.1 hj.1)
    have h2 := Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)
    have h3 := hcond S ⟨u, hu⟩
    have h4 : ∑ _i : Fin k, (#S - 1) ≤ ∑ i, ((F i ⊓ H).induce (S : Set V)).edgeSet.ncard :=
      sum_le_sum fun i _ ↦ by
        have := (hconn i).card_vert_le_card_edgeSet_add_one
        rw [Nat.card_coe_set_eq (((F i ⊓ H).induce (S : Set V)).edgeSet), hcardS] at this
        omega
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
    omega


end NashWilliamsTutte


end

namespace OMA.KalaiProof

open Finset SimpleGraph EdgeDisjointUnion
open scoped BigOperators

section Graph
variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma sorted_mem {F : Finset (V × V)} (hF : F ⊆ graphUniverse V) {e : V × V}
    (he : e ∈ F) : e.1 < e.2 := (mem_filter.mp (hF he)).2

omit [Fintype V] in
private lemma sorted_sym_inj {a b : V × V} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (h : s(a.1, a.2) = s(b.1, b.2)) : a = b := by
  rcases Sym2.eq_iff.mp h with h | h
  · exact Prod.ext h.1 h.2
  · exact (lt_asymm ha (h.2.symm ▸ h.1.symm ▸ hb)).elim

private noncomputable def orderedEdges (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact (graphUniverse V).filter fun e => G.Adj e.1 e.2

private lemma mem_orderedEdges {G : SimpleGraph V} {e : V × V} :
    e ∈ orderedEdges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  simp [orderedEdges, graphUniverse]

private lemma card_orderedEdges (G : SimpleGraph V) : (orderedEdges G).card = G.edgeSet.ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun e _ => s(e.1, e.2))
  · exact fun e he => (mem_orderedEdges.mp he).2
  · exact fun a b ha hb h => sorted_sym_inj (mem_orderedEdges.mp ha).1 (mem_orderedEdges.mp hb).1 h
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have h : G.Adj a b := he
      rcases lt_or_gt_of_ne h.ne with hab | hba
      · exact ⟨(a,b), mem_orderedEdges.mpr ⟨hab,h⟩, rfl⟩
      · exact ⟨(b,a), mem_orderedEdges.mpr ⟨hba,h.symm⟩, Sym2.eq_swap⟩

private lemma orderedEdges_pairGraph {F : Finset (V × V)} (hF : F ⊆ graphUniverse V) :
    orderedEdges (pairGraph F hF) = F := by
  ext ⟨a,b⟩
  rw [mem_orderedEdges]
  change (a < b ∧ ((a,b) ∈ F ∨ (b,a) ∈ F)) ↔ (a,b) ∈ F
  exact ⟨fun ⟨hab,h⟩ => h.elim id (fun h' => (lt_asymm hab (sorted_mem hF h')).elim),
    fun h => ⟨sorted_mem hF h, Or.inl h⟩⟩

private lemma card_pairGraph {F : Finset (V × V)} (hF : F ⊆ graphUniverse V) :
    (pairGraph F hF).edgeSet.ncard = F.card := by
  rw [← card_orderedEdges, orderedEdges_pairGraph]

private lemma card_induce (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard = (internalEdges (orderedEdges G) S).card := by
  classical
  rw [← card_orderedEdges]
  refine Finset.card_bij (fun e _ => (e.1.val,e.2.val)) ?_ ?_ ?_
  · rintro ⟨a,b⟩ he
    have he' := mem_orderedEdges.mp he
    exact mem_filter.mpr ⟨mem_orderedEdges.mpr he', a.property, b.property⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ he
    obtain ⟨he',ha,hb⟩ := mem_filter.mp he
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩), mem_orderedEdges.mpr ⟨(mem_orderedEdges.mp he').1, (mem_orderedEdges.mp he').2⟩, rfl⟩

private lemma card_graphUniverse :
    (graphUniverse V).card = (Fintype.card V).choose 2 := by
  classical
  have he : orderedEdges (⊤ : SimpleGraph V) = graphUniverse V := by
    ext ⟨a,b⟩
    simp only [mem_orderedEdges, top_adj, graphUniverse, mem_filter, mem_univ, true_and]
    exact ⟨And.left, fun h => ⟨h,h.ne⟩⟩
  rw [← he, card_orderedEdges, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]

private lemma card_inside (S : Finset V) : (inside S).card = S.card.choose 2 := by
  classical
  have he : orderedEdges (⊤ : SimpleGraph V) = graphUniverse V := by
    ext ⟨a,b⟩
    simp only [mem_orderedEdges, top_adj, graphUniverse, mem_filter, mem_univ, true_and]
    exact ⟨And.left, fun h => ⟨h,h.ne⟩⟩
  rw [show inside S = internalEdges (graphUniverse V) S from rfl, ← he, ← card_induce]
  rw [show (⊤ : SimpleGraph V).induce (S : Set V) = ⊤ by ext a b; simp]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_edgeFinset_top_eq_card_choose_two]
  exact congrArg (fun x : ℕ => x.choose 2) (Fintype.card_coe S)

private lemma ncard_induce_eq {G : SimpleGraph V} {S : Finset V}
    (hS : ∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S) :
    (G.induce (S : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  rw [card_induce, ← card_orderedEdges]
  exact congrArg Finset.card (filter_eq_self.mpr fun e he => hS e.1 e.2 (mem_orderedEdges.mp he).2)

omit [Fintype V] [LinearOrder V] in
private lemma finite_card_induce (S : Finset V) : Nat.card (S : Set V) = S.card := by
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

end Graph

section Counting
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private lemma powerset_filter_subsets (s : Finset α) (p : α → Prop) [DecidablePred p] :
    s.powerset.filter (fun t => ∀ a ∈ t, p a) = (s.filter p).powerset := by
  ext t
  simp only [mem_filter, mem_powerset, subset_iff]
  constructor
  · exact fun h a ha => ⟨h.1 ha, h.2 a ha⟩
  · exact fun h => ⟨fun a ha => (h ha).1, fun a ha => (h ha).2⟩

private lemma sum_signed_subsets (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ t ∈ s.powerset, if (∀ a ∈ t, p a) then (-1 : ℤ) ^ t.card else 0) =
      if s.filter p = ∅ then 1 else 0 := by
  rw [← sum_filter, powerset_filter_subsets, sum_powerset_neg_one_pow_card]

private lemma delta_insert (g : Finset α → ℤ) (s : Finset α) (a : α) (ha : a ∉ s) :
    delta g (insert a s) = delta (fun t => g (insert a t) - g t) s := by
  simp only [delta]
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have hnt : a ∉ t := fun h => ha (mem_powerset.mp ht h)
  have hcard := card_le_card (mem_powerset.mp ht)
  rw [card_insert_of_notMem ha, card_insert_of_notMem hnt,
    show s.card + 1 - t.card = s.card - t.card + 1 by omega,
    show s.card + 1 - (t.card + 1) = s.card - t.card by omega, pow_succ]
  ring

private lemma sum_delta (g : Finset α → ℤ) (s : Finset α) :
    (∑ t ∈ s.powerset, delta g t) = g s := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp [delta]
  | insert a s ha ih =>
    rw [sum_powerset_insert ha, ih]
    have h : (∑ t ∈ s.powerset, delta g (insert a t)) =
        ∑ t ∈ s.powerset, delta (fun u => g (insert a u) - g u) t :=
      sum_congr rfl fun t ht => delta_insert g t a fun h => ha (mem_powerset.mp ht h)
    rw [h, ih]
    ring

end Counting
end OMA.KalaiProof


namespace OMA.KalaiProof
open Finset Polynomial KalaiTuple TwoTreePacking
open scoped BigOperators

private lemma digitExpr_succ (B : ℕ) {k : ℕ} (q : Fin (k+1) → ℕ) :
    digitExpr B q = q 0 + B * digitExpr B (fun i => q i.succ) := by
  rw [digitExpr, Fin.sum_univ_succ, digitExpr, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply sum_congr rfl
  intros
  ring

private lemma digitExpr_inj (B : ℕ) {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, p i < B) (hq : ∀ i, q i < B) (h : digitExpr B p = digitExpr B q) : p = q := by
  induction k with
  | zero => exact funext (fun i => i.elim0)
  | succ k ih =>
    rw [digitExpr_succ, digitExpr_succ] at h
    have h0 := congrArg (· % B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] at h0
    have hB : 0 < B := (Nat.zero_le _).trans_lt (hp 0)
    have ht := congrArg (· / B) h
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hp 0),
      Nat.div_eq_of_lt (hq 0), zero_add] at ht
    exact funext (Fin.cases h0 fun i => congrFun (ih (fun j => hp j.succ) (fun j => hq j.succ) ht) i)

/- The exponent of a coloring records the number of its edges of each color
in base one more than the number of available edges. -/
section TreePolynomial
variable {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}

omit [DecidableEq E] in
private lemma numEdges_le (c : E → Option (Fin k)) (i : Fin k) :
    numEdges c i ≤ Fintype.card E := by
  exact (card_filter_le _ _).trans_eq card_univ

omit [DecidableEq E] in
private lemma color_exponent (B : ℕ) (c : E → Option (Fin k)) :
    ∑ e, edgeStep B (c e) = digitExpr B (numEdges c) := by
  classical
  have he (e : E) : edgeStep B (c e) =
      ∑ i : Fin k, if c e = some i then B ^ i.val else 0 := by
    cases h : c e with
    | none => simp [edgeStep]
    | some i => simp [edgeStep]
  simp only [he, sum_comm (s := (univ : Finset E)), digitExpr]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

private lemma edgePolynomial_sum (allow : E → Fin k → Prop) :
    edgePolynomial allow = ∑ c : E → Option (Fin k),
      if admissible allow c then X ^ digitExpr (Fintype.card E+1) (numEdges c) else 0 := by
  classical
  let B := Fintype.card E + 1
  have hprod (c : E → Option (Fin k)) :
      (∏ e : E, localFactor allow B e (c e)) =
        if admissible allow c then (X : ℤ[X]) ^ digitExpr B (numEdges c) else 0 := by
    by_cases h : admissible allow c
    · rw [if_pos h, ← color_exponent, ← prod_pow_eq_pow_sum]
      apply prod_congr rfl
      intro e _
      cases he : c e with
      | none => simp [localFactor, edgeStep]
      | some i => simp [localFactor, edgeStep, h e i he]
    · rw [if_neg h]
      simp only [admissible, not_forall] at h
      obtain ⟨e, i, he, hi⟩ := h
      exact prod_eq_zero (mem_univ e) (by simp [he, localFactor, hi])
  change edgePolynomial allow = ∑ c : E → Option (Fin k),
    if admissible allow c then X ^ digitExpr B (numEdges c) else 0
  simp_rw [← hprod]
  rw [← Fintype.prod_sum]
  simp [edgePolynomial, Fintype.sum_option, localFactor, B]

private lemma edge_coeff (allow : E → Fin k → Prop) (q : Fin k → ℕ)
    (hq : ∀ i, q i ≤ Fintype.card E) :
    (edgePolynomial allow).coeff (digitExpr (Fintype.card E+1) q) =
      ∑ c : E → Option (Fin k), if admissible allow c ∧ (∀ i, numEdges c i = q i) then 1 else 0 := by
  classical
  rw [edgePolynomial_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro c _
  have hd : digitExpr (Fintype.card E+1) q = digitExpr (Fintype.card E+1) (numEdges c) ↔
      ∀ i, numEdges c i = q i := by
    constructor
    · intro h i
      exact congrFun (digitExpr_inj _ (fun i => Nat.lt_succ_of_le (numEdges_le c i))
        (fun i => Nat.lt_succ_of_le (hq i)) h.symm) i
    · intro h
      rw [funext h]
  by_cases hc : admissible allow c <;> simp [hc, coeff_X_pow, hd]

end TreePolynomial

section TreeCuts
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {ab : E → V × V} {F : Finset E} {W : Finset V}

omit [Fintype E] [Fintype V] [DecidableEq E] in
private lemma reach_mem_iff {A : Finset V} (hA : ∀ e ∈ F, ¬ cutCross ab A e)
    {x y : V} (h : Reach ab F x y) : x ∈ A ↔ y ∈ A := by
  induction h with
  | nil => rfl
  | @tail y z e _ he hj ih =>
    rw [ih]
    have h' := hA e he
    rcases hj with hj | hj <;> simp only [cutCross, hj] at h'
    all_goals tauto

omit [Fintype E] [Fintype V] [DecidableEq E] in
private lemma connected_iff_cross (hne : W.Nonempty) (hends : AllEnds ab F W) :
    TwoTreePacking.Connected ab F W ↔
      ∀ A ⊆ W, A.Nonempty → A ≠ W → ∃ e ∈ F, cutCross ab A e := by
  classical
  constructor
  · intro hc A hAW ha hne'
    by_contra h
    push Not at h
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy,hyn⟩ := not_subset.mp (fun h => hne' (Subset.antisymm hAW h))
    exact hyn ((reach_mem_iff h (hc.2 x (hAW hx) y hy)).mp hx)
  · intro h
    refine ⟨hne, fun x hx y hy => ?_⟩
    by_contra hn
    let A := W.filter (Reach ab F x)
    have hAx : x ∈ A := mem_filter.mpr ⟨hx, .nil⟩
    have hAy : y ∉ A := fun hy' => hn (mem_filter.mp hy').2
    obtain ⟨e,he,hcross⟩ := h A (filter_subset _ _) ⟨x,hAx⟩ (fun h' => hAy (h' ▸ hy))
    obtain ⟨h₁,h₂⟩ := hends e he
    rcases hcross with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact hb (mem_filter.mpr ⟨h₂, .tail (mem_filter.mp ha).2 he (Or.inl rfl)⟩)
    · exact hb (mem_filter.mpr ⟨h₁, .tail (mem_filter.mp ha).2 he (Or.inr rfl)⟩)

variable {k : ℕ}

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
private lemma admissible_treeBase (W : Fin k → Finset V) (c : E → Option (Fin k)) :
    admissible (treeBase ab W) c ↔ ∀ i, AllEnds ab (selected c i) (W i) := by
  simp only [admissible, AllEnds, selected, mem_filter, mem_univ, true_and, treeBase]
  exact ⟨fun h i e he => h e i he, fun h e i he => h i e he⟩

omit [DecidableEq E] in
private lemma tree_cross (W : Fin k → Finset V) (c : E → Option (Fin k))
    (hne : ∀ i, (W i).Nonempty) (hbase : admissible (treeBase ab W) c) :
    (∀ cut ∈ treeCuts W, crossed (treeBlock ab) cut c) ↔
      ∀ i, TwoTreePacking.Connected ab (selected c i) (W i) := by
  have he (i : Fin k) (A : Finset V) : crossed (treeBlock ab) (i,A) c ↔
      ∃ e ∈ selected c i, cutCross ab A e := by
    simp only [crossed, treeBlock, selected, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨e,j,hj,hji,hcut⟩ => ⟨e,hji ▸ hj,hcut⟩,
      fun ⟨e,hi,hcut⟩ => ⟨e,i,hi,rfl,hcut⟩⟩
  simp_rw [connected_iff_cross (hne _) ((admissible_treeBase W c).mp hbase _)]
  constructor
  · intro h i A hAW hA hn
    apply (he i A).mp
    exact h (i,A) (by simp [treeCuts,hAW,hA,hn])
  · rintro h ⟨i,A⟩ hA
    have hA' : A ⊆ W i ∧ A.Nonempty ∧ A ≠ W i := by simpa [treeCuts] using hA
    exact (he i A).mpr (h i A hA'.1 hA'.2.1 hA'.2.2)

open scoped Classical in
private lemma treeCoefficient_sum (W : Fin k → Finset V)
    (hw : ∀ i, (W i).Nonempty) (hq : ∀ i, (W i).card - 1 ≤ Fintype.card E) :
    treeCoefficient ab W =
      ∑ c : E → Option (Fin k), if
        (∀ i, AllEnds ab (selected c i) (W i) ∧
          TwoTreePacking.Connected ab (selected c i) (W i) ∧
          (selected c i).card = (W i).card - 1) then 1 else 0 := by
  classical
  rw [treeCoefficient, if_pos ⟨hw,hq⟩]
  simp_rw [edge_coeff _ _ hq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  let base := treeBase ab W
  let blocks := treeBlock (k := k) ab
  let cuts := treeCuts W
  have hD (D : Finset (Fin k × Finset V)) :
      admissible (afterCuts base blocks D) c ↔
        admissible base c ∧ ∀ cut ∈ D, ¬ crossed blocks cut c := by
    simp only [admissible, afterCuts, crossed]
    aesop
  change (∑ D ∈ cuts.powerset, (-1 : ℤ)^D.card *
    (if admissible (afterCuts base blocks D) c ∧
      ∀ i, numEdges c i = (W i).card - 1 then 1 else 0)) = _
  simp only [hD]
  by_cases h : admissible base c ∧ ∀ i, numEdges c i = (W i).card - 1
  · have heq (D : Finset (Fin k × Finset V)) :
        (admissible base c ∧ (∀ cut ∈ D, ¬ crossed blocks cut c)) ∧
          (∀ i, numEdges c i = (W i).card - 1) ↔
          ∀ cut ∈ D, ¬ crossed blocks cut c := by simp [h.1,h.2]
    simp only [heq, mul_ite, mul_one, mul_zero]
    refine (Eq.trans ?_ (sum_signed_subsets cuts (fun cut => ¬ crossed blocks cut c))).trans ?_
    · apply sum_congr rfl
      intro D _
      first | rfl | split_ifs <;> rfl
    have hc : (cuts.filter fun cut => ¬ crossed blocks cut c) = ∅ ↔
        ∀ i, TwoTreePacking.Connected ab (selected c i) (W i) := by
      rw [← tree_cross W c hw h.1]
      simp [cuts, blocks, Finset.filter_eq_empty_iff]
    have ha := (admissible_treeBase W c).mp h.1
    have hcard : ∀ i, (selected c i).card = (W i).card - 1 := h.2
    simp [hc, ha, hcard]
  · have heq (D : Finset (Fin k × Finset V)) :
        ¬ ((admissible base c ∧ (∀ cut ∈ D, ¬ crossed blocks cut c)) ∧
          (∀ i, numEdges c i = (W i).card - 1)) := fun h' => h ⟨h'.1.1,h'.2⟩
    have hn : ¬ (∀ i, AllEnds ab (selected c i) (W i) ∧
          TwoTreePacking.Connected ab (selected c i) (W i) ∧
          (selected c i).card = (W i).card - 1) :=
      fun h' => h ⟨(admissible_treeBase W c).mpr (fun i => (h' i).1), fun i => (h' i).2.2⟩
    simp only [heq, if_false, mul_zero, sum_const_zero, hn]

end TreeCuts
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset SimpleGraph NashWilliamsTutte ColorCappedForests
open scoped BigOperators

section Restrict
variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

private lemma reach_induce_closed (hS : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S)
    {a b : (S : Set V)} (h : G.Reachable a b) : (G.induce (S : Set V)).Reachable a b := by
  obtain ⟨p⟩ := h
  have liftWalk {x y : V} (w : G.Walk x y) (hx : x ∈ S) (hy : y ∈ S) :
      (G.induce (S : Set V)).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
    induction w with
    | nil => exact Reachable.refl _
    | cons hadj _ ih =>
      exact (Adj.reachable (G := G.induce (S : Set V)) (u := ⟨_,hx⟩)
        (v := ⟨_,hS _ hx _ hadj⟩) hadj).trans (ih _ hy)
  exact liftWalk p a.property b.property

private lemma acyclic_of_induce (hS : ∀ a b, G.Adj a b → a ∈ S ∧ b ∈ S)
    (h : (G.induce (S : Set V)).IsAcyclic) : G.IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  let a' : (S : Set V) := ⟨a,(hS a b hab).1⟩
  let b' : (S : Set V) := ⟨b,(hS a b hab).2⟩
  have hh : (G.induce (S : Set V)).IsBridge s(a',b') :=
    isAcyclic_iff_forall_adj_isBridge.mp h hab
  have heq : (G.deleteEdges {s(a,b)}).induce (S : Set V) =
      (G.induce (S : Set V)).deleteEdges {s(a',b')} := by
    ext c d
    simp only [induce_adj, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    simp [a', b', Subtype.ext_iff]
  rw [isBridge_iff]
  intro hreach
  apply isBridge_iff.mp hh
  rw [← heq]
  exact reach_induce_closed (fun c _ d hcd => (hS c d (deleteEdges_le _ hcd)).2) hreach

end Restrict

section Rank
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Each label class of a forest contributes at most its size minus one edges.
Equality holds when every class is connected. -/
private lemma label_rank {G : SimpleGraph V} (hG : G.IsAcyclic) (f : V → V)
    (hf : ∀ a b, G.Adj a b → f a = f b) :
    G.edgeSet.ncard ≤ Nat.card V - (univ.image f).card ∧
      ((∀ a b, f a = f b → G.Reachable a b) →
        G.edgeSet.ncard = Nat.card V - (univ.image f).card) := by
  classical
  let A := univ.image f
  let S (w : V) := univ.filter (fun v => f v = w)
  have hS (w) (hw : w ∈ A) : (S w).Nonempty := by
    obtain ⟨v,_,hv⟩ := mem_image.mp hw
    exact ⟨v,by simp [S,hv]⟩
  have hm {w v} (h : v ∈ S w) : f v = w := (mem_filter.mp h).2
  have hcardV : (∑ w ∈ A, (S w).card) = Fintype.card V :=
    (card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := A)
      (fun v hv => mem_image_of_mem f hv)).symm.trans card_univ
  have hsum : (∑ w ∈ A, ((S w).card - 1)) + A.card = Nat.card V := by
    rw [show A.card = ∑ _ ∈ A, (1 : ℕ) by simp, ← sum_add_distrib,
      Nat.card_eq_fintype_card, ← hcardV]
    exact sum_congr rfl fun w hw => Nat.sub_add_cancel (card_pos.mpr (hS w hw))
  have hcardE : G.edgeSet.ncard = ∑ w ∈ A, (G.induce (S w : Set V)).edgeSet.ncard := by
    rw [← card_orderedEdges, card_eq_sum_card_fiberwise (t := A)
      (f := fun e : V × V => f e.1) (fun e _ => mem_image_of_mem f (mem_univ e.1))]
    apply sum_congr rfl
    intro w _
    rw [card_induce]
    congr 1
    ext e
    simp only [EdgeDisjointUnion.internalEdges, mem_filter, S, mem_univ, true_and]
    exact and_congr_right fun he => ⟨fun heq => ⟨heq, (hf _ _ (mem_orderedEdges.mp he).2).symm.trans heq⟩, And.left⟩
  have hA : (∑ w ∈ A, ((S w).card - 1)) = Nat.card V - A.card := by omega
  change _ ≤ Nat.card V - A.card ∧ (_ → _ = Nat.card V - A.card)
  rw [← hA, hcardE]
  constructor
  · apply sum_le_sum
    intro w hw
    let : Nonempty (S w : Set V) := ⟨⟨(hS w hw).choose, (hS w hw).choose_spec⟩⟩
    have h := (IsAcyclic.ncard_edgeSet_add_one_le (hG.induce (S w : Set V))).1
    rw [finite_card_induce] at h
    omega
  · intro hconn
    apply sum_congr rfl
    intro w hw
    let : Nonempty (S w : Set V) := ⟨⟨(hS w hw).choose, (hS w hw).choose_spec⟩⟩
    have hc : (G.induce (S w : Set V)).Connected := ⟨fun a b =>
      reach_induce_closed (fun x hx y hxy => mem_filter.mpr
        ⟨mem_univ y, (hf x y hxy).symm.trans (hm hx)⟩) (hconn a b ((hm a.property).trans (hm b.property).symm))⟩
    have h := (isTree_iff_connected_and_card.mp ⟨hc,hG.induce (S w : Set V)⟩).2
    rw [Nat.card_coe_set_eq, finite_card_induce] at h
    omega

private lemma forestCover_iff_profiles (G : SimpleGraph V) {k : ℕ} (C : Fin k → SimpleGraph V) :
    (∃ F : Fin k → SimpleGraph V, ColorCappedForests.ValidForests G C F ∧ G = ⨆ i, F i) ↔
      ∀ f : Fin k → V → V, (profiled G C f).edgeSet.ncard ≤ budget f := by
  classical
  constructor
  · rintro ⟨F, hF, hcov⟩ f
    have hsub : (profiled G C f).edgeSet ⊆ ⋃ i, (F i ⊓ profiled G C f).edgeSet := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro he
        have ha : (profiled G C f).Adj a b := he
        have hG := ha.1
        rw [hcov, iSup_adj] at hG
        obtain ⟨i,hi⟩ := hG
        exact Set.mem_iUnion.mpr ⟨i, show (F i ⊓ profiled G C f).Adj a b from ⟨hi,ha⟩⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum fun i _ => ?_))
    exact (label_rank (G := F i ⊓ profiled G C f) ((hF.1 i).2.anti inf_le_left)
      (f i) (fun a b h => h.2.2 i (((hF.1 i).1 h.1).2))).1
  · intro hpass
    obtain ⟨F,H,hF,hdisj,hHG,hreach,houtside⟩ := ColorCappedForests.exists_forests_core G C
    refine ⟨F, ⟨hF,hdisj⟩, le_antisymm (fun a b hab => ?_) (iSup_le fun i =>
      (hF i).1.trans inf_le_left)⟩
    rw [iSup_adj]
    by_contra hn
    have habH : H.Adj a b := by
      by_contra h
      exact hn (houtside a b hab h)
    let K (i : Fin k) := F i ⊓ H
    let rep (i : Fin k) (c : (K i).ConnectedComponent) : V := c.exists_rep.choose
    have hrep (i) (c : (K i).ConnectedComponent) : (K i).connectedComponentMk (rep i c) = c :=
      c.exists_rep.choose_spec
    let f (i : Fin k) (x : V) := rep i ((K i).connectedComponentMk x)
    have heq (i) (x y : V) : f i x = f i y ↔ (K i).Reachable x y := by
      constructor
      · intro h
        apply ConnectedComponent.exact
        rw [← hrep i ((K i).connectedComponentMk x), ← hrep i ((K i).connectedComponentMk y)]
        exact congrArg ((K i).connectedComponentMk) h
      · intro h
        exact congrArg (rep i) (ConnectedComponent.sound h)
    have hprof : H ≤ profiled G C f := fun x y hxy =>
      ⟨hHG hxy, fun i hi => (heq i x y).mpr (hreach i x y hxy hi)⟩
    have hrank : (∑ i, (K i).edgeSet.ncard) = budget f := by
      apply Finset.sum_congr rfl
      intro i _
      exact (label_rank ((hF i).2.anti inf_le_left) (f i)
        (fun x y h => (heq i x y).mpr h.reachable)).2 (fun x y => (heq i x y).mp)
    have hs : (∑ i, (K i).edgeSet.ncard) ≤ (H.edgeSet \ {s(a,b)}).ncard :=
      sum_ncard_le_of_pairwise_disjoint _ _
        (fun i e he => ⟨edgeSet_mono inf_le_right he, fun h => by
          have ha : s(a,b) ∈ (K i).edgeSet := Set.mem_singleton_iff.mp h ▸ he
          exact hn ⟨i, ha.1⟩⟩)
        (fun i j hij => (disjoint_edgeSet.mpr ((hdisj hij).mono inf_le_left inf_le_left)))
    have hd := Set.ncard_sdiff_singleton_add_one
      (show s(a,b) ∈ H.edgeSet from habH) (Set.toFinite _)
    have hh := (Set.ncard_le_ncard (edgeSet_mono hprof) (Set.toFinite _)).trans (hpass f)
    omega

omit [LinearOrder V] in
private lemma sum_ncard_of_cover {G : SimpleGraph V} {k : ℕ} {F : Fin k → SimpleGraph V}
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) (hc : G = ⨆ i, F i) :
    G.edgeSet.ncard = ∑ i, (F i).edgeSet.ncard := by
  have hu : G.edgeSet = ⋃ i, (F i).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b => simp [hc, iSup_adj]
  rw [hu, Set.ncard_iUnion_of_finite (s := fun i => (F i).edgeSet) (fun _ => Set.toFinite _)
      (fun _ _ h => disjoint_edgeSet.mpr (hd h)),
    finsum_eq_sum_of_fintype]

private lemma all_tight {k : ℕ} {a b : Fin k → ℕ} (h : ∀ i, a i ≤ b i)
    (hs : ∑ i, a i = ∑ i, b i) (i : Fin k) : a i = b i := by
  by_contra hn
  have hl := Finset.sum_lt_sum (fun j _ => h j) ⟨i, mem_univ i, lt_of_le_of_ne (h i) hn⟩
  exact hl.ne hs

end Rank
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset SimpleGraph EdgeDisjointUnion KalaiTuple TwoTreePacking NashWilliamsTutte
open scoped BigOperators

section TreeGraph
variable {n : ℕ}

private def edgeEmbedding (n : ℕ) : KEdge n ↪ Fin n × Fin n := ⟨Subtype.val, Subtype.val_injective⟩

private def edgeGraph (F : Finset (KEdge n)) : SimpleGraph (Fin n) :=
  pairGraph (F.map (edgeEmbedding n)) (fun e he => by
    obtain ⟨a,_,rfl⟩ := mem_map.mp he
    exact a.property)

private lemma edgeGraph_adj {F : Finset (KEdge n)} {a b : Fin n} :
    (edgeGraph F).Adj a b ↔ ∃ e ∈ F, Joins ends e a b := by
  change ((a,b) ∈ F.map (edgeEmbedding n) ∨ (b,a) ∈ F.map (edgeEmbedding n)) ↔ _
  simp only [mem_map, edgeEmbedding, Function.Embedding.coeFn_mk, Joins, ends]
  aesop

private lemma sym_of_joins {e : KEdge n} {a b : Fin n} (he : Joins ends e a b) :
    s((ends e).1,(ends e).2) = s(a,b) := by
  rcases he with h | h <;> rw [h]
  exact Sym2.eq_swap

private lemma sym_ends_inj {e e' : KEdge n} (h : s((ends e).1,(ends e).2) = s((ends e').1,(ends e').2)) :
    e = e' :=
  Subtype.ext (sorted_sym_inj (mem_filter.mp e.property).2 (mem_filter.mp e'.property).2 h)

private lemma edgeGraph_erase (F : Finset (KEdge n)) (e : KEdge n) :
    edgeGraph (F.erase e) = (edgeGraph F).deleteEdges {s((ends e).1,(ends e).2)} := by
  ext a b
  rw [edgeGraph_adj, deleteEdges_adj, edgeGraph_adj]
  simp only [mem_erase, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e',⟨hne,he'⟩,hj⟩
    exact ⟨⟨e',he',hj⟩, fun h => hne (sym_ends_inj ((sym_of_joins hj).trans h))⟩
  · rintro ⟨⟨e',he',hj⟩,hne⟩
    exact ⟨e',⟨fun h => hne ((sym_of_joins hj).symm.trans (congrArg (fun f : KEdge n => s((ends f).1,(ends f).2)) h)),he'⟩,hj⟩

private lemma reach_trans {E V : Type*} [DecidableEq E] {ab : E → V × V} {F : Finset E}
    {a b c : V} (hab : Reach ab F a b) (hbc : Reach ab F b c) : Reach ab F a c := by
  induction hbc with
  | nil => exact hab
  | tail _ he hj ih => exact .tail ih he hj

private lemma edgeGraph_reach {F : Finset (KEdge n)} {a b : Fin n} :
    (edgeGraph F).Reachable a b ↔ Reach ends F a b := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .nil
    | cons hadj _ ih =>
      obtain ⟨e,he,hj⟩ := edgeGraph_adj.mp hadj
      exact reach_trans (.tail .nil he hj) ih
  · intro h
    induction h with
    | nil => exact .refl _
    | tail _ he hj ih => exact ih.trans (edgeGraph_adj.mpr ⟨_,he,hj⟩).reachable

private lemma edgeGraph_acyclic {F : Finset (KEdge n)} :
    (edgeGraph F).IsAcyclic ↔ CycleFree ends F := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  constructor
  · intro h e he
    have hb : ¬ ((edgeGraph F).deleteEdges {s((ends e).1,(ends e).2)}).Reachable
        (ends e).1 (ends e).2 := isBridge_iff.mp (h (edgeGraph_adj.mpr ⟨e,he,Or.inl rfl⟩))
    rw [← edgeGraph_erase, edgeGraph_reach] at hb
    exact hb
  · intro h a b hab
    obtain ⟨e,he,hj⟩ := edgeGraph_adj.mp hab
    have hn : ¬ ((edgeGraph F).deleteEdges {s((ends e).1,(ends e).2)}).Reachable
        (ends e).1 (ends e).2 := by rw [← edgeGraph_erase, edgeGraph_reach]; exact h e he
    apply isBridge_iff.mpr
    rcases hj with hh | hh
    · simpa only [hh] using hn
    · simpa only [hh, Sym2.eq_swap (a := b) (b := a), reachable_comm (u := b) (v := a)] using hn

private lemma edgeGraph_card (F : Finset (KEdge n)) : (edgeGraph F).edgeSet.ncard = F.card := by
  rw [edgeGraph, card_pairGraph, card_map]

private lemma end_mem {F : Finset (KEdge n)} {W : Finset (Fin n)} (h : AllEnds ends F W) :
    ∀ a b, (edgeGraph F).Adj a b → a ∈ W ∧ b ∈ W := by
  intro a b ha
  obtain ⟨e,he,hj⟩ := edgeGraph_adj.mp ha
  have hh := h e he
  rcases hj with hr | hr
  · simpa only [Inside, hr] using hh
  · exact And.symm (by simpa only [Inside, hr] using hh)

private lemma tree_iff_card_connected {F : Finset (KEdge n)} {W : Finset (Fin n)} :
    SpanningTree ends F W ↔
      AllEnds ends F W ∧ TwoTreePacking.Connected ends F W ∧ F.card = W.card - 1 := by
  unfold SpanningTree
  refine and_congr_right fun hends => ?_
  have hE := end_mem hends
  have hncard := ncard_induce_eq hE
  rw [edgeGraph_card] at hncard
  have hconn : (edgeGraph F |>.induce (W : Set (Fin n))).Connected ↔
      TwoTreePacking.Connected ends F W := by
    constructor
    · intro hc
      have hnon := hc.nonempty
      obtain ⟨w⟩ := hnon
      refine ⟨⟨w.val,w.property⟩, fun a ha b hb => edgeGraph_reach.mp ?_⟩
      exact reachable_map_of_adj Subtype.val
        (fun _ _ h => (show (edgeGraph F).Adj _ _ from h).reachable)
        (hc.preconnected ⟨a,ha⟩ ⟨b,hb⟩)
    · rintro ⟨⟨w,hw⟩,h⟩
      have : Nonempty (W : Set (Fin n)) := ⟨⟨w,hw⟩⟩
      exact ⟨fun a b => reach_induce_closed (fun x _ y ha => (hE x y ha).2)
        (edgeGraph_reach.mpr (h a a.property b b.property))⟩
  constructor
  · rintro ⟨hc,hcf⟩
    have ht : (edgeGraph F |>.induce (W : Set (Fin n))).IsTree :=
      ⟨hconn.mpr hc, (edgeGraph_acyclic.mpr hcf).induce _⟩
    have hcard := (isTree_iff_connected_and_card.mp ht).2
    rw [Nat.card_coe_set_eq, hncard, finite_card_induce] at hcard
    exact ⟨hc, by omega⟩
  · rintro ⟨hc,hcard⟩
    have ht : (edgeGraph F |>.induce (W : Set (Fin n))).IsTree := by
      refine isTree_iff_connected_and_card.mpr ⟨hconn.mpr hc, ?_⟩
      rw [Nat.card_coe_set_eq, hncard, finite_card_induce]
      have := card_pos.mpr hc.1
      omega
    exact ⟨hc, edgeGraph_acyclic.mp (acyclic_of_induce hE ht.isAcyclic)⟩

end TreeGraph

section TupleCounts
variable {E : Type*} [Fintype E] [DecidableEq E] {k n : ℕ}

omit [Fintype E] [DecidableEq E] in
private lemma paint_some {F : Fin k → Finset E} (hF : disjointLayers F) {e : E} {i : Fin k} :
    paint F e = some i ↔ e ∈ F i := by
  classical
  unfold paint
  split
  · rename_i h
    have he := h.choose_spec
    simp only [Option.some.injEq]
    refine ⟨fun hh => hh ▸ he, fun hi => ?_⟩
    by_contra hn
    exact Finset.disjoint_left.mp (hF hn) he hi
  · rename_i h
    exact ⟨by simp, fun hi => (h ⟨i,hi⟩).elim⟩

omit [DecidableEq E] in
private lemma selected_disjoint (c : E → Option (Fin k)) : disjointLayers (selected c) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hi hj
  simp only [selected, mem_filter, mem_univ, true_and] at hi hj
  exact hij (Option.some.inj (hi.symm.trans hj))

omit [DecidableEq E] in
private lemma selected_paint {F : Fin k → Finset E} (hF : disjointLayers F) :
    selected (paint F) = F := by
  funext i
  ext e
  simpa only [selected, mem_filter, mem_univ, true_and] using paint_some hF (e := e) (i := i)

omit [DecidableEq E] in
private lemma paint_selected (c : E → Option (Fin k)) : paint (selected c) = c := by
  funext e
  cases he : paint (selected c) e with
  | some i =>
    have h := (paint_some (selected_disjoint c)).mp he
    simpa [selected, eq_comm] using h
  | none =>
    cases hc : c e with
    | none => rfl
    | some i =>
      have h : e ∈ selected c i := by simp [selected,hc]
      rw [(paint_some (selected_disjoint c)).mpr h] at he
      contradiction

private lemma count_by_color (ab : E → Fin n × Fin n) (W : Fin k → Finset (Fin n)) :
    treeColorCount ab W = orderedTreeTupleCount ab W := by
  classical
  unfold treeColorCount orderedTreeTupleCount
  refine card_bij' (fun c _ => selected c) (fun F _ => paint F) ?_ ?_ ?_ ?_
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _, selected_disjoint c, (mem_filter.mp hc).2⟩
  · intro F hF
    obtain ⟨hd,h⟩ := (mem_filter.mp hF).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [selected_paint hd] using h⟩
  · exact fun c _ => paint_selected c
  · exact fun F hF => selected_paint (mem_filter.mp hF).2.1

private lemma treeCoefficient_correct (W : Fin k → Finset (Fin n)) :
    treeCoefficient (ends (n:=n)) W = (orderedTreeTupleCount ends W : ℤ) := by
  classical
  rw [← count_by_color]
  by_cases h : (∀ i, (W i).Nonempty) ∧ (∀ i, (W i).card - 1 ≤ Fintype.card (KEdge n))
  · rw [treeCoefficient_sum W h.1 h.2, treeColorCount, ← sum_boole]
    simp only [tree_iff_card_connected]
  · rw [treeCoefficient, if_neg h, treeColorCount, filter_eq_empty_iff.mpr]
    · simp
    · intro c _ hc
      apply h
      have ht i := tree_iff_card_connected.mp (hc i)
      exact ⟨fun i => (ht i).2.1.1, fun i => (ht i).2.2 ▸ card_le_univ _⟩

private lemma q1 (n k : ℕ) : (T n k : ℤ) =
    treeCoefficient (ends (n:=n)) (fun _ : Fin k => (univ : Finset (Fin n))) := by
  rw [T, treeCoefficient_correct]

private lemma q3 (n k : ℕ) : (R n k : ℤ) =
    ∑ W ∈ (univ : Finset (Fin k → Finset (Fin n))).filter Q3Sizes,
      treeCoefficient (ends (n:=n)) W := by
  classical
  simp only [treeCoefficient_correct]
  rw [R, q3Count, ← sum_boole, Fintype.sum_prod_type, sum_filter]
  apply sum_congr rfl
  intro W _
  by_cases h : Q3Sizes W
  · rw [if_pos h, orderedTreeTupleCount, ← sum_boole]
    simp [h]
  · simp [h]

end TupleCounts
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset SimpleGraph EdgeDisjointUnion KalaiDistinct ColorCappedForests NashWilliamsTutte
open scoped BigOperators

section Capacity
variable {E J : Type*} [DecidableEq E] [DecidableEq J] [Fintype J]
open MvPolynomial

omit [DecidableEq J] in
private lemma expVec_none (n : ℕ) (a : J → ℕ) : expVec n a none = n := by
  simp [expVec,Finsupp.equivFunOnFinite_symm_apply_apply]

omit [DecidableEq J] in
private lemma expVec_some (n : ℕ) (a : J → ℕ) (j : J) : expVec n a (some j) = a j := by
  simp [expVec,Finsupp.equivFunOnFinite_symm_apply_apply]

omit [DecidableEq J] in
private lemma prod_edgePoly (B : J → Finset E) (S : Finset E) :
    (∏ e ∈ S, edgePoly B e) =
      monomial (expVec S.card (fun j => (S ∩ B j).card)) (1 : ℤ) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : expVec (∅ : Finset E).card (fun j => ((∅ : Finset E) ∩ B j).card) = 0 := by
      ext j
      cases j <;> simp [expVec_none,expVec_some]
    rw [prod_empty, h, monomial_zero', map_one]
  | insert e S he ih =>
    rw [prod_insert he, ih, edgePoly, monomial_mul, one_mul]
    apply congrArg (fun d => monomial d (1 : ℤ))
    apply Finsupp.ext
    intro j
    cases j with
    | none => simp [expVec_none, card_insert_of_notMem he, add_comm]
    | some j =>
      simp only [Finsupp.add_apply, expVec_some]
      by_cases h : e ∈ B j
      · rw [if_pos h, inter_comm (insert e S), inter_insert_of_mem h,
          card_insert_of_notMem (fun hn => he (mem_inter.mp hn).2), inter_comm (B j)]
        omega
      · rw [if_neg h, zero_add, inter_comm (insert e S), inter_insert_of_notMem h, inter_comm (B j)]

private lemma capacityCoeff_count (U : Finset E) (B : J → Finset E) (b : J → ℕ) (L : ℕ) :
    capacityCoeff U B b L =
      ∑ S ∈ U.powerset, if S.card = L ∧ ∀ j, (S ∩ B j).card ≤ b j then 1 else 0 := by
  classical
  unfold capacityCoeff
  have hprod : (∏ e ∈ U, (1 + edgePoly B e)) =
      ∑ S ∈ U.powerset, monomial (expVec S.card (fun j => (S ∩ B j).card)) (1 : ℤ) := by
    simp only [add_comm (1 : MvPolynomial (Option J) ℤ), prod_add_one, prod_edgePoly]
  rw [hprod, sum_mul, coeff_sum]
  apply sum_congr rfl
  intro S _
  rw [slackPoly, mul_sum, coeff_sum]
  simp only [monomial_mul, one_mul, coeff_monomial]
  let a (j : J) := (S ∩ B j).card
  let valid (w : ∀ j, Fin (b j + 1)) :=
    expVec S.card a + expVec 0 (fun j => (w j).val) = expVec L b
  have hw (w) : valid w ↔ S.card = L ∧ ∀ j, a j + (w j).val = b j := by
    constructor
    · intro h
      refine ⟨?_, fun j => ?_⟩
      · simpa [expVec_none] using congrArg (fun p : Option J →₀ ℕ => p none) h
      · simpa [expVec_some] using congrArg (fun p : Option J →₀ ℕ => p (some j)) h
    · intro ⟨h₁,h₂⟩
      apply Finsupp.ext
      intro j
      cases j with
      | none => simp [expVec_none,h₁]
      | some j => simpa [expVec_some] using h₂ j
  change (∑ w : ∀ j, Fin (b j + 1), if valid w then (1 : ℤ) else 0) =
    if S.card = L ∧ ∀ j, a j ≤ b j then 1 else 0
  by_cases h : S.card = L ∧ ∀ j, a j ≤ b j
  · let w₀ (j : J) : Fin (b j + 1) := ⟨b j - a j, by omega⟩
    have hw₀ : valid w₀ := (hw _).mpr ⟨h.1,fun j => Nat.add_sub_of_le (h.2 j)⟩
    rw [if_pos h, sum_eq_single w₀]
    · simp [hw₀]
    · intro w _ hne
      rw [if_neg]
      intro hw'
      apply hne
      funext j
      apply Fin.ext
      have := ((hw w).mp hw').2 j
      change (w j).val = b j - a j
      omega
    · simp
  · rw [if_neg h]
    apply sum_eq_zero
    intro w _
    rw [if_neg]
    intro hv
    exact h ⟨((hw w).mp hv).1, fun j => by have := ((hw w).mp hv).2 j; omega⟩

end Capacity

section Distinct
variable {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}

private lemma profilePass_iff {F : Finset (V × V)} (hF : F ⊆ graphUniverse V) (S : Plan V k) :
    ProfilePass F S ↔
      ∃ T : Fin k → SimpleGraph V,
        ColorCappedForests.ValidForests (pairGraph F hF) (fun i => permitted (S i)) T ∧
        pairGraph F hF = ⨆ i, T i := by
  classical
  rw [forestCover_iff_profiles]
  unfold ProfilePass
  have hf (f : Labeling V k) :
      orderedEdges (profiled (pairGraph F hF) (fun i => permitted (S i)) f) =
        F ∩ profileMask S f := by
    ext ⟨a,b⟩
    rw [mem_orderedEdges, mem_inter, profileMask, mem_filter]
    change (a < b ∧ ((a,b) ∈ F ∨ (b,a) ∈ F) ∧
      (∀ i, a ≠ b ∧ a ∈ S i ∧ b ∈ S i → f i a = f i b)) ↔ _
    constructor
    · rintro ⟨h,hh,hp⟩
      exact ⟨hh.elim id (fun h' => (lt_asymm h (sorted_mem hF h')).elim),
        mem_filter.mpr ⟨mem_univ _, h⟩, fun i ha hb => hp i ⟨h.ne,ha,hb⟩⟩
    · rintro ⟨ha,hU,h⟩
      exact ⟨sorted_mem hF ha, Or.inl ha, fun i hi => h i hi.2.1 hi.2.2⟩
  simp_rw [← card_orderedEdges, hf]

private lemma combined_iff {F : Finset (V × V)} (hF : F ⊆ graphUniverse V) (S : Plan V k)
    (hS : ∀ i, (S i).Nonempty) :
    Combined (pairGraph F hF) S ↔ F.card = EdgesNeeded S ∧ ProfilePass F S := by
  rw [profilePass_iff hF]
  constructor
  · rintro ⟨T,hT,hd,hcov⟩
    refine ⟨?_, T, ⟨fun i => ⟨(hT i).1, ?_⟩, hd⟩, hcov⟩
    · rw [← card_pairGraph hF, sum_ncard_of_cover hd hcov, EdgesNeeded]
      apply sum_congr rfl
      intro i _
      have hcard := (isTree_iff_connected_and_card.mp (hT i).2).2
      rw [Nat.card_coe_set_eq, ncard_induce_eq (fun a b h => ((hT i).1 h).2.2),
        finite_card_induce] at hcard
      omega
    · exact acyclic_of_induce (fun a b h => ((hT i).1 h).2.2) (hT i).2.isAcyclic
  · rintro ⟨hcard,T,hT,hcov⟩
    refine ⟨T,fun i => ⟨(hT.1 i).1,?_⟩,hT.2,hcov⟩
    have hn (i : Fin k) :
        ((T i).induce (S i : Set V)).edgeSet.ncard = (T i).edgeSet.ncard :=
      ncard_induce_eq (fun a b h => ((hT.1 i).1 h).2.2)
    have hbound (i : Fin k) : (T i).edgeSet.ncard ≤ (S i).card - 1 := by
      have : Nonempty (S i : Set V) := ⟨⟨(hS i).choose,(hS i).choose_spec⟩⟩
      have h := (IsAcyclic.ncard_edgeSet_add_one_le ((hT.1 i).2.induce (S i : Set V))).1
      rw [hn,finite_card_induce] at h
      omega
    have hs : ∑ i, (T i).edgeSet.ncard = EdgesNeeded S := by
      rw [← sum_ncard_of_cover hT.2 hcov, card_pairGraph hF, hcard]
    have hEq := all_tight hbound hs i
    have : Nonempty (S i : Set V) := ⟨⟨(hS i).choose,(hS i).choose_spec⟩⟩
    apply (IsAcyclic.ncard_edgeSet_add_one_le ((hT.1 i).2.induce (S i : Set V))).2
    rw [hn,finite_card_induce,hEq]
    have := card_pos.mpr (hS i)
    omega

private lemma q4union_iff {F : Finset (V × V)} (hF : F ⊆ graphUniverse V)
    (hk : k ≤ Fintype.card V) :
    IsQ4Union k F ↔ F.card = TotalEdges V k ∧ (goodPlans (k := k) F).Nonempty := by
  have hplan (S : Plan V k) (h : S ∈ plans V k) :
      (∀ i, (S i).Nonempty) ∧ EdgesNeeded S = TotalEdges V k := by
    have h' : ∀ i, (S i).card = Fintype.card V - i.val := by simpa [plans] using h
    refine ⟨fun i => card_pos.mp (by rw [h' i]; have := i.isLt; omega), ?_⟩
    simp [EdgesNeeded,TotalEdges,h']
  constructor
  · rintro ⟨_,S,hS,h⟩
    have h' := (combined_iff hF S (hplan S hS).1).mp h
    exact ⟨h'.1.trans (hplan S hS).2, S, mem_filter.mpr ⟨hS,h'.2⟩⟩
  · rintro ⟨hc,S,hS⟩
    obtain ⟨hp,hpass⟩ := mem_filter.mp hS
    exact ⟨hF,S,hp,(combined_iff hF S (hplan S hp).1).mpr
      ⟨hc.trans (hplan S hp).2.symm,hpass⟩⟩

private lemma intersectionCoeff_count (H : Finset (Plan V k)) :
    intersectionCoeff H =
      ∑ F ∈ (graphUniverse V).powerset, if F.card = TotalEdges V k ∧
        (∀ S ∈ H, ProfilePass F S) then 1 else 0 := by
  classical
  rw [intersectionCoeff, capacityCoeff_count]
  apply sum_congr rfl
  intro F _
  have h : (∀ j : Constraint H, (F ∩ profileMask j.1.val j.2).card ≤ budget j.2) ↔
      ∀ S ∈ H, ProfilePass F S :=
    ⟨fun h S hS f => h (⟨S,hS⟩, f), fun h j => h j.1.val j.1.property j.2⟩
  simp only [h]

private lemma count_good_subsets {α : Type*} [DecidableEq α] (A : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ H ∈ A.powerset.filter Finset.Nonempty,
      -((-1 : ℤ)^H.card) * (if ∀ a ∈ H, p a then 1 else 0)) =
      if (A.filter p).Nonempty then 1 else 0 := by
  have hf : (A.powerset.filter Finset.Nonempty).filter (fun H => ∀ a ∈ H, p a) =
      (A.filter p).powerset.erase ∅ := by
    ext H
    simp only [mem_filter, mem_erase, ← powerset_filter_subsets A p, nonempty_iff_ne_empty]
    tauto
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, hf, sum_neg_distrib]
  have h := add_sum_erase (A.filter p).powerset (fun H => (-1 : ℤ)^H.card)
    (mem_powerset.mpr (empty_subset (A.filter p)))
  rw [sum_powerset_neg_one_pow_card] at h
  simp only [card_empty, pow_zero] at h
  by_cases hn : (A.filter p).Nonempty
  · rw [if_pos hn, if_neg (nonempty_iff_ne_empty.mp hn)] at *
    omega
  · rw [if_neg hn, if_pos (not_nonempty_iff_eq_empty.mp hn)] at *
    omega

private lemma q4 (n k : ℕ) : (Q4Count (Fin n) k : ℤ) =
    if k = 0 then 1 else if k ≤ n then
      ∑ H ∈ ((plans (Fin n) k).powerset.filter Finset.Nonempty),
        -((-1 : ℤ)^H.card) * intersectionCoeff H
    else 0 := by
  classical
  by_cases h0 : k = 0
  · subst k
    rw [if_pos rfl, Q4Count]
    have h : ((graphUniverse (Fin n)).powerset.filter (IsQ4Union 0)) = {∅} := by
      ext F
      simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨hF, _, S, hS, T, _, _, hc⟩
        have hb : pairGraph F hF = ⊥ := by simpa only [iSup_of_empty] using hc
        have := card_pairGraph hF
        rw [hb] at this
        simpa using this.symm
      · rintro rfl
        have hF : (∅ : Finset (Fin n × Fin n)) ⊆ graphUniverse (Fin n) := empty_subset _
        let S : Plan (Fin n) 0 := fun i => i.elim0
        refine ⟨hF,hF,S,by simp only [plans,mem_filter,mem_univ,true_and]; exact fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
          fun i => i.elim0,?_⟩
        rw [iSup_of_empty]
        ext a b
        simp [pairGraph]
    simp [h]
  · rw [if_neg h0]
    by_cases hk : k ≤ n
    · rw [if_pos hk, Q4Count, ← sum_boole]
      simp_rw [intersectionCoeff_count, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro F hF
      simp only [q4union_iff (mem_powerset.mp hF) (by simpa using hk)]
      by_cases he : F.card = TotalEdges (Fin n) k
      · simp only [he, true_and]
        refine (count_good_subsets (plans (Fin n) k) (ProfilePass F)).symm.trans ?_
        apply sum_congr rfl
        intro H _
        first | rfl | split_ifs <;> rfl
      · simp [he]
    · rw [if_neg hk,Q4Count,filter_eq_empty_iff.mpr]
      · simp
      · intro F _ hF
        obtain ⟨hF,S,hS,T,hT,_,_⟩ := hF
        let i : Fin k := ⟨n, by omega⟩
        have hs : ∀ i, (S i).card = n - i.val := by simpa [plans] using hS
        have hi : S i = ∅ := card_eq_zero.mp (by simp [hs,i])
        obtain ⟨v⟩ := (hT i).2.connected.nonempty
        have hv := v.property
        simp [hi] at hv

end Distinct
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset SimpleGraph EdgeDisjointUnion NashWilliamsTutte
open scoped BigOperators

private lemma twice_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ n => simpa [mul_comm] using (Nat.add_one_mul_choose_eq n 1).symm

section ArboricityCount
variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma present_subset (U : Finset (V × V)) : present U ⊆ graphUniverse V := sdiff_subset

private lemma present_present {U : Finset (V × V)} (hU : U ⊆ graphUniverse V) :
    present (present U) = U := Finset.sdiff_sdiff_eq_self hU

private lemma packed_iff_arboricity {k : ℕ} {F : Finset (V × V)} (hF : F ⊆ graphUniverse V)
    (hn : 0 < Fintype.card V) (hc : F.card = k * (Fintype.card V - 1)) :
    HasKTrees k F ↔ arboricityTest k (present F) := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  have htest := (arboricity (pairGraph F hF) k)
  simp only [card_induce, orderedEdges_pairGraph hF] at htest
  have ht : arboricityTest k (present F) ↔
      ∀ R : Finset V, R.Nonempty → (internalEdges F R).card ≤ k * (R.card - 1) := by
    simp only [arboricityTest, present_present hF, ← card_pos]
    exact ⟨fun h R => h R (mem_powerset.mpr (subset_univ _)), fun h R _ => h R⟩
  rw [ht, ← htest]
  constructor
  · rintro ⟨_,T,hT,hcov,hd⟩
    exact ⟨T,fun i => ⟨(hT i).1,(hT i).2.isAcyclic⟩,hcov,hd⟩
  · rintro ⟨F₁,h₁,hcov,hd⟩
    refine ⟨hF,F₁,fun i => ⟨(h₁ i).1,?_⟩,hcov,hd⟩
    have hbound (i : Fin k) :=
      (IsAcyclic.ncard_edgeSet_add_one_le (h₁ i).2).1
    have ha (i : Fin k) : (F₁ i).edgeSet.ncard ≤ Fintype.card V - 1 := by
      have h := hbound i
      rw [Nat.card_eq_fintype_card] at h
      omega
    have hs : (∑ i, (F₁ i).edgeSet.ncard) = ∑ _i : Fin k, (Fintype.card V - 1) := by
      rw [← sum_ncard_of_cover hd hcov, card_pairGraph hF, hc]
      simp
    apply (IsAcyclic.ncard_edgeSet_add_one_le (h₁ i).2).2
    rw [all_tight ha hs i, Nat.card_eq_fintype_card]
    omega

private lemma card_incident_add_compl (F : Finset (V × V)) (S : Finset V) :
    (incident F S).card + (internalEdges F (univ \ S)).card = F.card := by
  classical
  have he : internalEdges F (univ \ S) = F.filter (fun e => ¬ (e.1 ∈ S ∨ e.2 ∈ S)) := by
    ext e
    simp [internalEdges, not_or]
  rw [he]
  exact card_filter_add_card_filter_not _

private lemma incidence_iff {F : Finset (V × V)} {k : ℕ} {S : Finset V}
    (hc : F.card = k * (Fintype.card V - 1)) (hS : S.card < Fintype.card V) :
    k * S.card ≤ (incident F S).card ↔
      (internalEdges F (univ \ S)).card ≤ k * ((univ \ S).card - 1) := by
  have hcard : (univ \ S : Finset V).card = Fintype.card V - S.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have hmul : k * ((univ \ S : Finset V).card - 1) + k * S.card = F.card := by
    rw [hc, ← mul_add, hcard]
    congr 1
    omega
  have h := card_incident_add_compl F S
  omega

private lemma arboricity_iff_restricted (k : ℕ) (U : Finset (V × V))
    (hc : (present U).card = k * (Fintype.card V - 1)) :
    arboricityTest k U ↔ passRestricted k (Fintype.card V - 2*k) U univ := by
  constructor
  · intro ha S _ hS hs
    have hS' : S.card < Fintype.card V := by omega
    apply (incidence_iff hc hS').mpr
    exact ha (univ \ S) (mem_powerset.mpr (subset_univ _)) (by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega)
  · intro h R _ hr
    by_cases hr' : R.card ≤ 2*k
    · have hsub : internalEdges (present U) R ⊆ inside R := by
        intro e he
        have he' := mem_filter.mp he
        exact mem_filter.mpr ⟨present_subset U he'.1, he'.2⟩
      apply (card_le_card hsub).trans
      rw [card_inside]
      have hh := Nat.mul_le_mul_right (R.card - 1) hr'
      rw [← twice_choose_two, mul_assoc] at hh
      omega
    · let S : Finset V := univ \ R
      have hRS : univ \ S = R := Finset.sdiff_sdiff_eq_self (subset_univ _)
      have hcard : S.card = Fintype.card V - R.card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ]
      have hS' : S.card < Fintype.card V := by
        have := card_le_univ R
        omega
      have hpass : k * S.card ≤ (incident (present U) S).card := by
        by_cases hs : S.card = 0
        · simp [hs]
        · exact h S (mem_powerset.mpr (subset_univ _)) (by omega) (by omega)
      simpa only [hRS] using (incidence_iff hc hS').mp hpass

private def otherEnd (v : V) (e : V × V) : V := if e.1 = v then e.2 else e.1

omit [Fintype V] in
private lemma mem_incident_single {F : Finset (V × V)} {e : V × V} {v : V} :
    e ∈ incident F {v} ↔ e ∈ F ∧ (e.1 = v ∨ e.2 = v) := by
  simp [incident]

omit [Fintype V] in
private lemma otherEnd_inj (v : V) {e f : V × V}
    (he : e.1 < e.2) (hf : f.1 < f.2) (h₁ : e.1 = v ∨ e.2 = v)
    (h₂ : f.1 = v ∨ f.2 = v) (h : otherEnd v e = otherEnd v f) : e = f := by
  have hsym (x : V × V) (hx : x.1 < x.2) (hv : x.1 = v ∨ x.2 = v) :
      s(x.1,x.2) = s(v,otherEnd v x) := by
    rcases hv with h' | h'
    · simp [otherEnd,h']
    · have hne : x.1 ≠ v := h'.symm ▸ hx.ne
      rw [otherEnd,if_neg hne,← h']
      exact Sym2.eq_swap
  exact sorted_sym_inj he hf (calc
    s(e.1,e.2) = s(v,otherEnd v e) := hsym _ he h₁
    _ = s(v,otherEnd v f) := by rw [h]
    _ = s(f.1,f.2) := (hsym _ hf h₂).symm)

omit [Fintype V] in
private lemma otherEnd_mem_of_incident {F : Finset (V × V)} {v : V} {S : Finset V}
    {e : V × V} (hv : v ∉ S) (he : e ∈ incident F {v}) (hS : e ∈ incident F S) :
    otherEnd v e ∈ S := by
  have h := (mem_filter.mp hS).2
  rcases (mem_incident_single.mp he).2 with hl | hr
  · simpa [otherEnd,hl,hv] using h
  · have h' : e.1 ∈ S := h.elim id (fun h' => (hv (hr ▸ h')).elim)
    simpa [otherEnd,show e.1 ≠ v from fun hh => hv (hh ▸ h')] using h'

private lemma card_incident_complete (v : V) :
    (incident (graphUniverse V) {v}).card = Fintype.card V - 1 := by
  rw [← card_univ, ← card_erase_of_mem (mem_univ v)]
  refine card_bij (fun e _ => otherEnd v e) ?_ ?_ ?_
  · intro e he
    have ⟨he',hev⟩ := mem_incident_single.mp he
    have h := sorted_mem (Subset.refl _) he'
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    rcases hev with hl | hr
    · simpa [otherEnd,hl] using (hl ▸ h).ne.symm
    · have hne : e.1 ≠ v := hr ▸ h.ne
      simp [otherEnd,hne]
  · intro e he f hf hh
    have h₁ := mem_incident_single.mp he
    have h₂ := mem_incident_single.mp hf
    exact otherEnd_inj v (sorted_mem (Subset.refl _) h₁.1)
      (sorted_mem (Subset.refl _) h₂.1) h₁.2 h₂.2 hh
  · intro a ha
    have hne := (mem_erase.mp ha).1
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(a,v),mem_incident_single.mpr ⟨by simp [graphUniverse,h],Or.inr rfl⟩,by
        simp [otherEnd,hne]⟩
    · exact ⟨(v,a),mem_incident_single.mpr ⟨by simp [graphUniverse,h],Or.inl rfl⟩,by
        simp [otherEnd]⟩

/-- In a smallest set failing the incidence bound, each vertex has fewer
than `k` neighbors outside the set. -/
private lemma passRestricted_mark (k d : ℕ) (U : Finset (V × V)) :
    passRestricted k d U (mark k d U) ↔ passRestricted k d U univ := by
  classical
  constructor
  · intro h
    by_contra hn
    let F := present U
    let bad := (univ : Finset V).powerset.filter fun S =>
      0 < S.card ∧ S.card ≤ d-1 ∧ (incident F S).card < k*S.card
    have hb : bad.Nonempty := by
      unfold passRestricted at hn
      push Not at hn
      obtain ⟨S,hS,h₁,h₂,hbad⟩ := hn
      exact ⟨S,mem_filter.mpr ⟨hS,h₁,h₂,hbad⟩⟩
    obtain ⟨S,hS,hmin⟩ := exists_min_image bad card hb
    obtain ⟨_,hpos,hsize,hfail⟩ := mem_filter.mp hS
    have hSmark : S ⊆ mark k d U := by
      intro v hv
      let A := S.erase v
      have ha : A.card + 1 = S.card := by
        rw [card_erase_of_mem hv]
        omega
      have hpass : k*A.card ≤ (incident F A).card := by
        by_contra hn'
        have hApos : 0 < A.card := Nat.pos_of_ne_zero (fun hh => by simp [hh] at hn')
        have hbad : A ∈ bad :=
          mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hApos,by omega,by omega⟩
        have := hmin A hbad
        omega
      let Iv := incident F {v}
      let Ia := incident F A
      have he : incident F S = (Iv \ Ia) ∪ Ia := by
        rw [sdiff_union_self_eq_union]
        ext e
        simp only [Iv,Ia,incident,mem_filter,mem_union,mem_singleton,A,mem_erase]
        grind
      have heq : (incident F S).card = (Iv \ Ia).card + Ia.card := by
        rw [he,card_union_of_disjoint sdiff_disjoint]
      have hcap : (Iv ∩ Ia).card ≤ A.card := by
        apply card_le_card_of_injOn (otherEnd v)
        · intro e he
          exact otherEnd_mem_of_incident (notMem_erase _ _) (mem_inter.mp he).1 (mem_inter.mp he).2
        · intro e he f hf hh
          have h₁ := mem_incident_single.mp (mem_inter.mp he).1
          have h₂ := mem_incident_single.mp (mem_inter.mp hf).1
          exact otherEnd_inj v (sorted_mem (present_subset U) h₁.1)
            (sorted_mem (present_subset U) h₂.1) h₁.2 h₂.2 hh
      have hcard := card_inter_add_card_sdiff Iv Ia
      have hmul : k*S.card = k*A.card + k := by rw [← ha,mul_add,mul_one]
      unfold mark
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      change Iv.card + 3 ≤ k + d
      change k * A.card ≤ Ia.card at hpass
      rw [heq, hmul] at hfail
      omega
    have hpass := h S (mem_powerset.mpr hSmark) hpos hsize
    exact hfail.not_ge hpass
  · intro h S _ hs hl
    exact h S (mem_powerset.mpr (subset_univ _)) hs hl

private lemma incidence_complement (U : Finset (V × V)) (hU : U ⊆ graphUniverse V) (v : V) :
    (incident (present U) {v}).card + (incident U {v}).card = Fintype.card V - 1 := by
  rw [← card_incident_complete v]
  have he : incident (present U) {v} = incident (graphUniverse V) {v} \ incident U {v} := by
    ext e
    simp [mem_incident_single,present]
    tauto
  rw [he,card_sdiff_add_card_eq_card]
  exact fun e he => mem_incident_single.mpr
    ⟨hU (mem_incident_single.mp he).1,(mem_incident_single.mp he).2⟩

private lemma sum_incidence (U : Finset (V × V)) (hU : U ⊆ graphUniverse V) :
    (∑ v : V, (incident U {v}).card) = 2 * U.card := by
  classical
  have hh (v : V) : (incident U {v}).card =
      ∑ e ∈ U, if e.1 = v ∨ e.2 = v then (1 : ℕ) else 0 := by
    simpa only [incident, mem_singleton, Nat.cast_id] using
      (sum_boole (R:=ℕ) (fun e : V × V => e.1 = v ∨ e.2 = v) U).symm
  simp_rw [hh]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ U, (2 : ℕ) := sum_congr rfl fun e he => by
      have hne : e.1 ≠ e.2 := (sorted_mem hU he).ne
      have heq (v : V) : (if e.1 = v ∨ e.2 = v then (1 : ℕ) else 0) =
          (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
        by_cases h₁ : e.1 = v <;> by_cases h₂ : e.2 = v <;> simp_all
      simp [heq,sum_add_distrib]
    _ = _ := by simp [mul_comm]

private lemma mark_small (k d : ℕ) (U : Finset (V × V)) (hU : U ⊆ graphUniverse V)
    (hn : Fintype.card V = 2*k+d) (hd : 0 < d) (hc : 2*U.card = d*(Fintype.card V - 1)) :
    (mark k d U).card < 3*d := by
  by_cases hs : Fintype.card V < 3*d
  · exact (card_le_univ _).trans_lt hs
  · have hl : (k+2)*(mark k d U).card ≤ 2*U.card := by
      rw [← sum_incidence U hU, show (k+2)*(mark k d U).card =
          ∑ _ ∈ mark k d U, (k+2) by simp [mul_comm]]
      refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (subset_univ _) )
      have hdeg := (mem_filter.mp (show v ∈ mark k d U from hv)).2
      have h := incidence_complement U hU v
      omega
    have hn' : Fintype.card V - 1 < 3*(k+2) := by omega
    have hlt := Nat.mul_lt_mul_of_pos_left hn' hd
    have heq : d*(3*(k+2)) = (k+2)*(3*d) := by ring
    rw [heq, ← hc] at hlt
    have hlt' := hl.trans_lt hlt
    exact Nat.lt_of_mul_lt_mul_left hlt'

end ArboricityCount
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset EdgeDisjointUnion
open scoped BigOperators

section MarkedVertices
variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma sum_degrees_on (G : Finset (V × V)) (S : Finset V) (hG : G ⊆ graphUniverse V) :
    ∑ v ∈ S, (incident G {v}).card = (incident G S).card + (internalEdges G S).card := by
  classical
  have h₁ (v : V) : (incident G {v}).card =
      ∑ e ∈ G, if e.1 = v ∨ e.2 = v then (1 : ℕ) else 0 := by
    simpa only [incident,mem_singleton,Nat.cast_id] using
      (sum_boole (R:=ℕ) (fun e : V × V => e.1 = v ∨ e.2 = v) G).symm
  simp_rw [h₁]
  rw [sum_comm]
  have hh : (∑ e ∈ G, if e.1 ∈ S ∨ e.2 ∈ S then (1 : ℕ) else 0) = (incident G S).card :=
    sum_boole _ _
  have hk : (∑ e ∈ G, if e.1 ∈ S ∧ e.2 ∈ S then (1 : ℕ) else 0) = (internalEdges G S).card :=
    sum_boole _ _
  rw [← hh, ← hk, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hne := (sorted_mem hG he).ne
  have heq (v : V) : (if e.1 = v ∨ e.2 = v then (1 : ℕ) else 0) =
      (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
    by_cases h₁ : e.1 = v <;> by_cases h₂ : e.2 = v <;> simp_all
  simp only [heq, sum_add_distrib, sum_ite_eq]
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> simp [h₁,h₂]

private lemma kind_unique {k d degree : ℕ} {c c' : Kind d}
    (hc : kindMatches k d c degree) (hc' : kindMatches k d c' degree) : c = c' := by
  cases c <;> cases c' <;> simp_all [kindMatches, ← Fin.val_inj]

private lemma exists_kind {k d deg : ℕ} (hd : 2 ≤ d) :
    (∃ c : Kind d, kindMatches k d c deg) ↔ deg + 3 ≤ k+d := by
  constructor
  · rintro ⟨c,hc⟩
    cases c with
    | none => simp only [kindMatches] at hc; omega
    | some i => simp only [kindMatches] at hc; have := i.isLt; omega
  · intro h
    by_cases hlt : deg < k
    · exact ⟨none,hlt⟩
    · exact ⟨some ⟨deg-k,by omega⟩,by simp [kindMatches]; omega⟩

private lemma kind_surplus {k d deg : ℕ} {c : Kind d}
    (hc : kindMatches k d c deg) (hn : c ≠ none) : deg = k + surplus c := by
  cases c with
  | none => exact (hn rfl).elim
  | some i => exact hc

private lemma localPass_iff {k d : ℕ} (hd : 2 ≤ d) {U : Finset (V × V)} {T A : Finset V}
    (hAT : A ⊆ T) (c : T → Kind d)
    (hkind : ∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card) :
    localPass d T (U ∩ inside T) c A ↔ passRestricted k d U A := by
  classical
  let G := present U
  have hinside (S : Finset V) (hST : S ⊆ T) :
      inside S \ (U ∩ inside T) = internalEdges G S := by
    ext e
    simp only [inside, internalEdges, G, present, mem_sdiff, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨he,ha,hb⟩,hn⟩
      exact ⟨⟨he,fun hu => hn ⟨hu,he,hST ha,hST hb⟩⟩,ha,hb⟩
    · rintro ⟨⟨he,hn⟩,ha,hb⟩
      exact ⟨⟨he,ha,hb⟩,fun hu => hn hu.1⟩
  have hcast (S : Finset V) (hST : S ⊆ T) (f : V → ℕ) :
      (∑ v : T, if v.val ∈ S then f v.val else 0) = ∑ v ∈ S, f v := by
    rw [← sum_subtype T (fun _ => Iff.rfl) (fun x => if x ∈ S then f x else 0),
      ← sum_filter]
    congr 1
    ext v
    exact ⟨fun hv => (mem_filter.mp hv).2, fun hv => mem_filter.mpr ⟨hST hv,hv⟩⟩
  have htest (hn : ∀ v : T, v.val ∈ A → c v ≠ none)
      (S : Finset V) (hSA : S ⊆ A) :
      (inside S \ (U ∩ inside T)).card ≤ (∑ v : T, if v.val ∈ S then surplus (c v) else 0) ↔
        k*S.card ≤ (incident G S).card := by
    have hST := hSA.trans hAT
    have heq :
        (∑ v ∈ S, (incident G {v}).card) =
          k*S.card + (∑ v : T, if v.val ∈ S then surplus (c v) else 0) := by
      have hk : (∑ v : T, if v.val ∈ S then k else 0) = k*S.card := by
        rw [hcast S hST (fun _ => k)]
        simp [mul_comm]
      rw [← hcast S hST (fun v => (incident G {v}).card), ← hk, ← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases hv : v.val ∈ S
      · simpa only [if_pos hv] using kind_surplus (hkind v) (hn v (hSA hv))
      · simp [hv]
    rw [sum_degrees_on G S (present_subset U)] at heq
    rw [hinside S hST]
    omega
  constructor
  · rintro ⟨hn,h⟩ S hS hp hs
    exact (htest hn S (mem_powerset.mp hS)).mp (h S hS hp hs)
  · intro h
    have hn (v : T) (hv : v.val ∈ A) : c v ≠ none := by
      intro he
      have hbad := h {v.val} (mem_powerset.mpr (singleton_subset_iff.mpr hv))
        (by simp) (by simpa using show 1 ≤ d-1 by omega)
      have hv' := hkind v
      rw [he] at hv'
      simp only [kindMatches] at hv'
      exact (not_le_of_gt hv') (by simpa only [card_singleton,mul_one] using hbad)
    exact ⟨hn,fun S hS hp hs => (htest hn S (mem_powerset.mp hS)).mpr (h S hS hp hs)⟩

open scoped Classical in
private lemma sum_kind_weights {k d : ℕ} (hd : 2 ≤ d) (U : Finset (V × V)) (T : Finset V) :
    (∑ c : T → Kind d, if ∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card
      then localWeight d T (U ∩ inside T) c else 0) =
        if T ⊆ mark k d U then delta (fun A => if passRestricted k d U A then 1 else 0) T else 0 := by
  classical
  let good (c : T → Kind d) := ∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card
  have hmark : (∃ c, good c) ↔ T ⊆ mark k d U := by
    constructor
    · rintro ⟨c,h⟩ v hv
      exact mem_filter.mpr ⟨mem_univ _, (exists_kind hd).mp ⟨c ⟨v,hv⟩,h ⟨v,hv⟩⟩⟩
    · intro h
      have he (v : T) : ∃ c : Kind d, kindMatches k d c (incident (present U) {v.val}).card :=
        (exists_kind hd).mpr (mem_filter.mp (h v.property)).2
      exact ⟨fun v => (he v).choose,fun v => (he v).choose_spec⟩
  change (∑ c, if good c then _ else _) = _
  by_cases h : T ⊆ mark k d U
  · obtain ⟨c,hc⟩ := hmark.mpr h
    rw [if_pos h,sum_eq_single c]
    · rw [if_pos hc]
      unfold localWeight delta
      apply sum_congr rfl
      intro A hA
      simp only [localPass_iff hd (mem_powerset.mp hA) c hc]
    · intro c' _ hn
      exact if_neg (fun h' => hn (funext fun v => kind_unique (h' v) (hc v)))
    · simp
  · rw [if_neg h]
    exact sum_eq_zero fun c _ => if_neg (fun hc => h (hmark.mp ⟨c,hc⟩))

end MarkedVertices
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset Polynomial EdgeDisjointUnion
open scoped BigOperators

section FiberProducts
variable {E J : Type*} [DecidableEq E] [DecidableEq J] [Fintype J]

private lemma prod_fiber_subsets (S : Finset E) (tag : E → J) (f : J → ℕ → ℤ[X]) :
    (∏ j, ∑ R ∈ (fiber tag S j).powerset, f j R.card) =
      ∑ R ∈ S.powerset, ∏ j, f j (fiber tag R j).card := by
  classical
  let Choices := (j : J) → ↥(fiber tag S j).powerset
  let join (c : Choices) := univ.biUnion (fun j => (c j).val)
  have hj (c : Choices) (j : J) : fiber tag (join c) j = (c j).val := by
    ext e
    simp only [fiber, mem_filter, join, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,hi⟩,hej⟩
      have h := mem_filter.mp (mem_powerset.mp (c i).property hi)
      exact (h.2.symm.trans hej) ▸ hi
    · intro he
      exact ⟨⟨j,he⟩,(mem_filter.mp (mem_powerset.mp (c j).property he)).2⟩
  have hs (R : Finset E) (hR : R ∈ S.powerset) (j : J) : fiber tag R j ∈ (fiber tag S j).powerset :=
    mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp hR))
  have hU (R : Finset E) : univ.biUnion (fiber tag R) = R := by
    ext e
    simp [fiber, mem_biUnion]
  have hprod : (∏ j, ∑ R ∈ (fiber tag S j).powerset, f j R.card) =
      ∏ j, ∑ R : ↥(fiber tag S j).powerset, f j R.val.card := by
    apply prod_congr rfl
    intro j _
    exact sum_subtype _ (fun _ => Iff.rfl) _
  rw [hprod, Fintype.prod_sum]
  refine sum_bij' (fun (c : Choices) _ => join c)
    (fun R hR j => ⟨fiber tag R j,hs R hR j⟩) ?_ ?_ ?_ ?_ ?_
  · intro c _
    apply mem_powerset.mpr
    intro e he
    obtain ⟨j,_,hj'⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (mem_powerset.mp (c j).property hj')).1
  · simp
  · intro c _
    exact funext (fun j => Subtype.ext (hj c j))
  · exact fun R _ => hU R
  · intro c _
    simp_rw [hj]

omit [DecidableEq E] in
private lemma binomialBlock_subsets (S : Finset E) (p : ℕ → Prop) [DecidablePred p] :
    binomialBlock S.card p = ∑ R ∈ S.powerset, if p R.card then (X : ℤ[X])^R.card else 0 := by
  rw [binomialBlock, sum_powerset_apply_card (fun b => if p b then (X : ℤ[X]) ^ b else 0)]
  apply sum_congr rfl
  intro b _
  by_cases hb : p b <;> simp [hb,nsmul_eq_mul]

private lemma binomialBlock_true (m : ℕ) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ b, p b) :
    binomialBlock m p = (1+X : ℤ[X])^m := by
  let S := range m
  have hS : S.card = m := card_range m
  rw [← hS,binomialBlock_subsets]
  simp only [hp,if_true]
  rw [add_comm (1 : ℤ[X]), ← prod_const, prod_add_one]
  simp

private lemma split_powerset_sum (U I : Finset E) (hI : I ⊆ U)
    (f : Finset E → Finset E → ℤ) :
    (∑ F ∈ I.powerset, ∑ R ∈ (U \ I).powerset, f F R) =
      ∑ W ∈ U.powerset, f (W ∩ I) (W \ I) := by
  classical
  rw [← sum_product' _ _ f]
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun W _ => (W ∩ I,W \ I)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := mem_product.mp hp
    apply mem_powerset.mpr
    exact union_subset ((mem_powerset.mp hp'.1).trans hI)
      ((mem_powerset.mp hp'.2).trans sdiff_subset)
  · intro W hW
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hW) (Subset.refl _))⟩
  · rintro ⟨F,R⟩ hp
    have hF := mem_powerset.mp (mem_product.mp hp).1
    have hR := mem_powerset.mp (mem_product.mp hp).2
    apply Prod.ext
    · ext e
      simp only [mem_inter,mem_union]
      have h : e ∈ R → e ∉ I := fun h => (mem_sdiff.mp (hR h)).2
      tauto
    · ext e
      simp only [mem_sdiff,mem_union]
      have h : e ∈ R → e ∉ I := fun h => (mem_sdiff.mp (hR h)).2
      tauto
  · intro W _
    rw [union_comm,sdiff_union_inter]
  · rintro ⟨F,R⟩ hp
    have hF := mem_powerset.mp (mem_product.mp hp).1
    have hR := mem_powerset.mp (mem_product.mp hp).2
    have hi : (F ∪ R) ∩ I = F := by
      ext e
      simp only [mem_inter,mem_union]
      have h : e ∈ R → e ∉ I := fun h => (mem_sdiff.mp (hR h)).2
      tauto
    have hr : (F ∪ R) \ I = R := by
      ext e
      simp only [mem_sdiff,mem_union]
      have h : e ∈ R → e ∉ I := fun h => (mem_sdiff.mp (hR h)).2
      tauto
    simp [hi,hr]

end FiberProducts

section Rows
variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma row_fiber_some {T : Finset V} {R : Finset (V × V)} (v : T)
    (hR : R ⊆ graphUniverse V \ inside T) :
    fiber (rowTag T) R (some v) = incident R {v.val} := by
  ext e
  simp only [fiber,mem_filter,mem_incident_single]
  apply and_congr_right
  intro he
  have hout := (mem_sdiff.mp (hR he)).2
  by_cases ha : e.1 ∈ T
  · have hb : e.2 ∉ T := fun hb => hout (mem_filter.mpr ⟨(mem_sdiff.mp (hR he)).1,ha,hb⟩)
    have hne : e.2 ≠ v.val := fun hh => hb (hh ▸ v.property)
    simp [rowTag,ha,hne,Subtype.ext_iff]
  · by_cases hb : e.2 ∈ T
    · have hne : e.1 ≠ v.val := fun hh => ha (hh ▸ v.property)
      simp [rowTag,ha,hb,hne,Subtype.ext_iff]
    · have hne₁ : e.1 ≠ v.val := fun hh => ha (hh ▸ v.property)
      have hne₂ : e.2 ≠ v.val := fun hh => hb (hh ▸ v.property)
      simp [rowTag,ha,hb,hne₁,hne₂]

private lemma card_row_none (T : Finset V) :
    (fiber (rowTag T) (graphUniverse V \ inside T) none).card =
      (Fintype.card V - T.card).choose 2 := by
  have he : fiber (rowTag T) (graphUniverse V \ inside T) none = inside (univ \ T) := by
    ext ⟨a,b⟩
    simp only [fiber,inside,mem_filter,mem_sdiff,mem_univ,true_and]
    have hrow : rowTag T (a,b) = none ↔ a ∉ T ∧ b ∉ T := by
      by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [rowTag,ha,hb]
    rw [hrow]
    tauto
  rw [he,card_inside,card_sdiff_of_subset (subset_univ _),card_univ]

private lemma card_row_some (T : Finset V) (v : T) :
    (fiber (rowTag T) (graphUniverse V \ inside T) (some v)).card = Fintype.card V - T.card := by
  rw [row_fiber_some v (Subset.refl _), ← card_univ, ← card_sdiff_of_subset (subset_univ T)]
  refine card_bij (fun e _ => otherEnd v.val e) ?_ ?_ ?_
  · intro e he
    have hp := mem_incident_single.mp he
    have hE := mem_sdiff.mp hp.1
    apply mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hn
    apply hE.2
    apply mem_filter.mpr
    refine ⟨hE.1,?_⟩
    rcases hp.2 with h | h
    · exact ⟨h ▸ v.property, by simpa [otherEnd,h] using hn⟩
    · have hne : e.1 ≠ v.val := h ▸ (sorted_mem (Subset.refl _) hE.1).ne
      exact ⟨by simpa [otherEnd,hne] using hn, h ▸ v.property⟩
  · intro e he f hf hh
    have hp := mem_incident_single.mp he
    have hq := mem_incident_single.mp hf
    exact otherEnd_inj v.val (sorted_mem sdiff_subset hp.1) (sorted_mem sdiff_subset hq.1) hp.2 hq.2 hh
  · intro w hw
    have hn := (mem_sdiff.mp hw).2
    have hne : w ≠ v.val := fun h => hn (h ▸ v.property)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(w,v.val),mem_incident_single.mpr ⟨?_,Or.inr rfl⟩,by simp [otherEnd,hne]⟩
      simp [inside,graphUniverse,h,hn]
    · refine ⟨(v.val,w),mem_incident_single.mpr ⟨?_,Or.inl rfl⟩,by simp [otherEnd]⟩
      simp [inside,graphUniverse,h,hn]

private lemma row_allow_degree {k d : ℕ} {T : Finset V} {F R : Finset (V × V)}
    (hF : F ⊆ inside T) (hR : R ⊆ graphUniverse V \ inside T) (c : T → Kind d) :
    (∀ j, rowAllow k d T F c j (fiber (rowTag T) R j).card) ↔
      ∀ v : T, kindMatches k d (c v) (incident (present (F ∪ R)) {v.val}).card := by
  have hFU : F ⊆ graphUniverse V := hF.trans (filter_subset _ _)
  have hU : F ∪ R ⊆ graphUniverse V := union_subset hFU (hR.trans sdiff_subset)
  have hrow (v : T) :
      (incident (F ∪ R) {v.val}).card =
        (incident F {v.val}).card + (fiber (rowTag T) R (some v)).card := by
    have hd' : Disjoint (incident F {v.val}) (incident R {v.val}) := by
      apply Finset.disjoint_left.mpr
      intro e he hn
      exact (mem_sdiff.mp (hR (mem_incident_single.mp hn).1)).2
        (hF (mem_incident_single.mp he).1)
    have hu : incident (F ∪ R) {v.val} = incident F {v.val} ∪ incident R {v.val} := by
      simp only [incident,filter_union]
    rw [row_fiber_some v hR,hu,card_union_of_disjoint hd']
  have he (v : T) : Fintype.card V - 1 - ((incident F {v.val}).card +
      (fiber (rowTag T) R (some v)).card) =
      (incident (present (F ∪ R)) {v.val}).card := by
    have h := incidence_complement (F ∪ R) hU v.val
    rw [hrow v] at h
    omega
  constructor
  · intro h v
    have hv := h (some v)
    rwa [rowAllow,he v] at hv
  · intro h j
    cases j with
    | none => trivial
    | some v => simpa only [rowAllow,he v] using h v

/-- An omitted edge outside the induced graph on the marked vertices
belongs either to one marked vertex's row or to the graph on the unmarked vertices. -/
private lemma row_coeff {k d D : ℕ} (T : Finset V) (F : Finset (V × V))
    (hF : F ⊆ inside T) (c : T → Kind d) :
    ((X : ℤ[X])^F.card * ((1+X) ^ (Fintype.card V - T.card).choose 2 *
          ∏ v : T, binomialBlock (Fintype.card V - T.card) (rowAllow k d T F c (some v)))).coeff D =
      ∑ R ∈ (graphUniverse V \ inside T).powerset, if (F ∪ R).card = D ∧
        (∀ v : T, kindMatches k d (c v) (incident (present (F ∪ R)) {v.val}).card)
        then 1 else 0 := by
  classical
  let S := graphUniverse V \ inside T
  let f (j : Option T) (b : ℕ) : ℤ[X] := if rowAllow k d T F c j b then X^b else 0
  have hr : (1+X : ℤ[X]) ^ (Fintype.card V - T.card).choose 2 *
      (∏ v : T, binomialBlock (Fintype.card V - T.card) (rowAllow k d T F c (some v))) =
      ∑ R ∈ S.powerset, ∏ j, f j (fiber (rowTag T) R j).card := by
    rw [← prod_fiber_subsets S (rowTag T) f, Fintype.prod_option]
    have hf (j : Option T) :
        (∑ R ∈ (fiber (rowTag T) S j).powerset, f j R.card) =
          binomialBlock (fiber (rowTag T) S j).card (rowAllow k d T F c j) :=
      (binomialBlock_subsets _ _).symm
    simp only [hf]
    dsimp only [S]
    rw [card_row_none, binomialBlock_true _ (rowAllow k d T F c none) (fun _ => trivial)]
    simp only [card_row_some]
  rw [hr,mul_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro R hR
  have hR' : R ⊆ S := mem_powerset.mp hR
  have hc : F.card + R.card = (F ∪ R).card :=
    (card_union_of_disjoint (disjoint_sdiff_self_right.mono hF hR')).symm
  have hs : (∑ j, (fiber (rowTag T) R j).card) = R.card :=
    (card_eq_sum_card_fiberwise (t := univ) (f := rowTag T) (fun _ _ => mem_univ _)).symm
  let good := ∀ j, rowAllow k d T F c j (fiber (rowTag T) R j).card
  have hg := row_allow_degree (k:=k) hF hR' c
  by_cases h : good
  · have h' := hg.mp h
    have hp : (∏ j, f j (fiber (rowTag T) R j).card) = (X : ℤ[X])^R.card := by
      rw [← hs, ← prod_pow_eq_pow_sum]
      apply prod_congr rfl
      intro j _
      exact if_pos (h j)
    rw [hp, ← pow_add, hc, coeff_X_pow]
    by_cases he : (F ∪ R).card = D
    · rw [if_pos he.symm, if_pos ⟨he,h'⟩]
    · rw [if_neg (Ne.symm he), if_neg (fun h₀ => he h₀.1)]
  · have hp : (∏ j, f j (fiber (rowTag T) R j).card) = 0 := by
      obtain ⟨j,hj⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ j) (if_neg hj)
    rw [hp,mul_zero,coeff_zero,if_neg (fun h₀ => h (hg.mpr h₀.2))]

end Rows
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset Polynomial EdgeDisjointUnion
open scoped BigOperators

section Truncation
variable {V : Type*} [Fintype V] [LinearOrder V]

omit [LinearOrder V] in
private lemma twice_deficiency (k d : ℕ) (hn : Fintype.card V = 2*k+d) :
    2 * deficiency V d = d * (Fintype.card V - 1) := by
  let m := Fintype.card V
  have h := twice_choose_two m
  have h' : m * (m-1) = 2*(k*(m-1)) + d*(m-1) := calc
    m * (m-1) = (2*k+d)*(m-1) := congrArg (fun v => v*(m-1)) hn
    _ = _ := by ring
  change 2 * (d*(m-1)/2) = d*(m-1)
  omega

private lemma truncated_count (k d : ℕ) (hn : Fintype.card V = 2*k+d) (hd : 2 ≤ d) :
    explicitTruncatedSum V k d =
      ∑ U ∈ (graphUniverse V).powersetCard (deficiency V d),
        if passRestricted k d U univ then 1 else 0 := by
  classical
  let D := deficiency V d
  let E := graphUniverse V
  let small := (univ : Finset V).powerset.filter (fun T => T.card < 3*d)
  unfold explicitTruncatedSum
  have hexpand (T : Finset V) :
      (∑ F ∈ (inside T).powerset, ∑ c : T → Kind d, localWeight d T F c *
        (((X : ℤ[X])^F.card *
          ((1+X) ^ (Fintype.card V - T.card).choose 2 *
            ∏ v : T, binomialBlock (Fintype.card V - T.card)
              (rowAllow k d T F c (some v)))).coeff D)) =
      ∑ U ∈ E.powersetCard D, ∑ c : T → Kind d,
        if ∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card
        then localWeight d T (U ∩ inside T) c else 0 := by
    let term (F R : Finset (V × V)) (c : T → Kind d) : ℤ :=
      if (F ∪ R).card = D ∧
        (∀ v : T, kindMatches k d (c v) (incident (present (F ∪ R)) {v.val}).card)
      then localWeight d T F c else 0
    calc
      _ = ∑ F ∈ (inside T).powerset, ∑ R ∈ (E \ inside T).powerset, ∑ c : T → Kind d, term F R c := by
        apply sum_congr rfl
        intro F hF
        rw [sum_comm]
        apply sum_congr rfl
        intro c _
        rw [row_coeff T F (mem_powerset.mp hF), mul_sum]
        apply sum_congr rfl
        intro R _
        dsimp only [term]
        split_ifs <;> simp_all
      _ = ∑ U ∈ E.powerset, ∑ c : T → Kind d, term (U ∩ inside T) (U \ inside T) c :=
        split_powerset_sum E (inside T) (filter_subset _ _) (fun F R => ∑ c, term F R c)
      _ = _ := by
        rw [powersetCard_eq_filter, sum_filter]
        apply sum_congr rfl
        intro U _
        have hu : U ∩ inside T ∪ U \ inside T = U := by rw [union_comm,sdiff_union_inter]
        by_cases hc : U.card = D <;> simp only [term, hu,hc,true_and,false_and,if_false,if_true,sum_const_zero]
  change (∑ T ∈ small, _) = _
  refine (sum_congr rfl fun T _ => hexpand T).trans ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro U hU
  simp_rw [sum_kind_weights hd]
  let M := mark k d U
  let g (A : Finset V) : ℤ := if passRestricted k d U A then 1 else 0
  have hsmall : M.card < 3*d := mark_small k d U (mem_powersetCard.mp hU).1 hn (by omega)
    (by rw [(mem_powersetCard.mp hU).2]; exact twice_deficiency (V:=V) k d hn)
  have hf : small.filter (fun T => T ⊆ M) = M.powerset := by
    ext T
    simp only [small,mem_filter,mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨⟨subset_univ _,(card_le_card h).trans_lt hsmall⟩,h⟩⟩
  change (∑ T ∈ small, if T ⊆ M then delta g T else 0) = _
  rw [← sum_filter, hf,sum_delta]
  simp only [g, M, passRestricted_mark]

private lemma complement_count (k d : ℕ) (hn : Fintype.card V = 2*k+d) (hpos : 0 < Fintype.card V) :
    (sk V k : ℤ) =
      ∑ U ∈ (graphUniverse V).powersetCard (deficiency V d),
        if passRestricted k d U univ then 1 else 0 := by
  classical
  let E := graphUniverse V
  let m := k*(Fintype.card V-1)
  let D := deficiency V d
  have hE : E.card = m + D := by
    have h := twice_choose_two (Fintype.card V)
    have hd := twice_deficiency (V:=V) k d hn
    have heq : Fintype.card V * (Fintype.card V-1) =
        2*m + d*(Fintype.card V-1) := by
      conv_lhs => congr; rw [hn]
      dsimp [m]
      ring
    rw [card_graphUniverse]
    omega
  rw [sk, ← sum_boole]
  change (∑ F ∈ E.powersetCard m, if HasKTrees k F then (1 : ℤ) else 0) = _
  have hp {U : Finset (V × V)} (hU : U ⊆ E) :
      (present U).card = E.card - U.card := card_sdiff_of_subset hU
  refine sum_bij' (fun F _ => present F) (fun U _ => present U) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hf,hm⟩ := mem_powersetCard.mp hF
    exact mem_powersetCard.mpr ⟨present_subset _,by rw [hp hf,hm,hE]; omega⟩
  · intro U hU
    obtain ⟨hu,hm⟩ := mem_powersetCard.mp hU
    exact mem_powersetCard.mpr ⟨present_subset _,by rw [hp hu,hm,hE]; omega⟩
  · exact fun _ hF => present_present (mem_powersetCard.mp hF).1
  · exact fun _ hU => present_present (mem_powersetCard.mp hU).1
  · intro F hF
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hF
    have ht := arboricity_iff_restricted k (present F) (by rw [present_present hsub]; exact hc)
    have hn' : Fintype.card V - 2*k = d := by omega
    simp only [hn'] at ht
    simp only [packed_iff_arboricity hsub hpos hc,ht]

private lemma q2 (n k : ℕ) (hn : 2 ≤ n) : (sk (Fin n) k : ℤ) =
    if n < 2*k then 0 else if n ≤ 2*k+1 then ((n.choose 2).choose (k*(n-1)) : ℤ)
    else explicitTruncatedSum (Fin n) k (n-2*k) := by
  classical
  by_cases hl : n < 2*k
  · rw [if_pos hl,sk]
    have hlt : (graphUniverse (Fin n)).card < k*(n-1) := by
      rw [card_graphUniverse,Fintype.card_fin]
      have h := twice_choose_two n
      have hh := Nat.mul_lt_mul_of_pos_right hl (show 0 < n-1 by omega)
      rw [mul_assoc] at hh
      omega
    rw [Fintype.card_fin, powersetCard_eq_empty.mpr hlt]
    simp
  · rw [if_neg hl]
    let d := n-2*k
    have hnd : Fintype.card (Fin n) = 2*k+d := by simp [d]; omega
    have hpos : 0 < Fintype.card (Fin n) := by simp; omega
    rw [complement_count k d hnd hpos]
    by_cases hr : n ≤ 2*k+1
    · rw [if_pos hr]
      have hp (U : Finset (Fin n × Fin n)) : passRestricted k d U univ := by
        intro S _ hS hS'
        have hd : d ≤ 1 := by dsimp [d]; omega
        omega
      simp only [hp, if_true,sum_const,nsmul_eq_mul, mul_one,card_powersetCard,card_graphUniverse,Fintype.card_fin]
      norm_cast
      have hD := twice_deficiency (V:=Fin n) k d hnd
      have hE := twice_choose_two n
      have heq : n*(n-1) = 2*(k*(n-1)) + d*(n-1) := by
        conv_lhs => congr; rw [← Fintype.card_fin n, hnd]
        ring
      simp only [Fintype.card_fin] at hD
      have hc : n.choose 2 = k*(n-1) + deficiency (Fin n) d := by omega
      rw [← Nat.choose_symm (by omega : k*(n-1) ≤ n.choose 2)]
      congr 1
      omega
    · rw [if_neg hr]
      exact (truncated_count k d hnd (by dsimp [d]; omega)).symm

end Truncation
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset SimpleGraph KalaiTuple TwoTreePacking
open scoped BigOperators

section ForestComponents
variable {n : ℕ}

private lemma reach_mono_edges {E V : Type*} [DecidableEq E] {ab : E → V × V} {F F' : Finset E}
    (h : F ⊆ F') {x y : V} (hr : Reach ab F x y) : Reach ab F' x y := by
  induction hr with
  | nil => exact .nil
  | tail _ he hj ih => exact .tail ih (h he) hj

private lemma join_in_block {E V : Type*} [DecidableEq V] {ab : E → V × V} {e : E} {x y : V}
    {B : Finset V} (h : Joins ab e x y) (hx : x ∈ B) (hy : y ∈ B) : Inside ab B e := by
  rcases h with h | h
  · simpa only [Inside,h] using And.intro hx hy
  · simpa only [Inside,h] using And.intro hy hx

private lemma reach_inside {E V : Type*} [DecidableEq E] [DecidableEq V]
    {ab : E → V × V} {F : Finset E} {B : Finset V}
    (hclosed : ∀ e ∈ F, ¬ cutCross ab B e) {x y : V} (hx : x ∈ B) (h : Reach ab F x y) :
    Reach ab (edgesInside ab F B) x y := by
  induction h with
  | nil => exact .nil
  | @tail y z e hp he hj ih =>
    have hy := (reach_mem_iff hclosed hp).mp hx
    have hz := (reach_mem_iff hclosed (Reach.tail hp he hj)).mp hx
    exact .tail ih (mem_filter.mpr ⟨he,join_in_block hj hy hz⟩) hj

private lemma component_mem {F : Finset (KEdge n)} {x y : Fin n} :
    y ∈ component ends F (univ : Finset (Fin n)) x ↔ (edgeGraph F).Reachable x y := by
  simp [component,edgeGraph_reach]

private lemma component_eq {F : Finset (KEdge n)} {x y : Fin n}
    (h : (edgeGraph F).Reachable x y) : component ends F (univ : Finset (Fin n)) x = component ends F (univ : Finset (Fin n)) y := by
  ext z
  simp only [component_mem]
  exact ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩

private lemma component_parts (F : Finset (KEdge n)) : IsParts (partsOf ends F (univ : Finset (Fin n))) (univ : Finset (Fin n)) := by
  classical
  constructor
  · intro B hB
    obtain ⟨x,_,rfl⟩ := mem_image.mp hB
    exact ⟨x,component_mem.mpr (.refl _)⟩
  · intro A hA B hB hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    obtain ⟨y,_,rfl⟩ := mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hn (component_eq ((component_mem.mp hz).trans (component_mem.mp hz').symm))
  · apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr ⟨component ends F (univ : Finset (Fin n)) x, mem_image_of_mem _ (mem_univ _),
      component_mem.mpr (.refl _)⟩

private lemma component_owns (F : Finset (KEdge n)) : Owns ends (partsOf ends F (univ : Finset (Fin n))) F := by
  classical
  intro e he
  let x := (ends e).1
  refine ⟨component ends F (univ : Finset (Fin n)) x,mem_image_of_mem _ (mem_univ _),?_⟩
  exact ⟨component_mem.mpr (.refl _), component_mem.mpr
    (edgeGraph_adj.mpr ⟨e,he,Or.inl rfl⟩).reachable⟩

private lemma block_eq {P : Finset (Finset (Fin n))} (hP : IsParts P (univ : Finset (Fin n))) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) {x : Fin n} (ha : x ∈ A) (hb : x ∈ B) : A = B := by
  by_contra hn
  exact Finset.disjoint_left.mp (hP.disjoint hA hB hn) ha hb

private lemma component_closed {P : Finset (Finset (Fin n))} {F : Finset (KEdge n)} {B : Finset (Fin n)}
    (hP : IsParts P (univ : Finset (Fin n))) (hOwn : Owns ends P F) (hB : B ∈ P) :
    ∀ e ∈ F, ¬ cutCross ends B e := by
  intro e he hc
  obtain ⟨A,hA,hends⟩ := hOwn e he
  rcases hc with h | h
  · exact h.2 ((block_eq hP hA hB hends.1 h.1) ▸ hends.2)
  · exact h.2 ((block_eq hP hA hB hends.2 h.1) ▸ hends.1)

private lemma component_block_tree {F : Finset (KEdge n)} (hF : CycleFree ends F)
    {B : Finset (Fin n)} (hB : B ∈ partsOf ends F (univ : Finset (Fin n))) :
    SpanningTree ends (edgesInside ends F B) B := by
  have hP := component_parts F
  have hclosed := component_closed hP (component_owns F) hB
  refine ⟨fun e he => (mem_filter.mp he).2,⟨hP.nonempty B hB,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hB
    exact reach_inside hclosed hx (edgeGraph_reach.mp ((component_mem.mp hx).symm.trans (component_mem.mp hy)))
  · intro e he hc
    exact hF e (mem_filter.mp he).1
      (reach_mono_edges (erase_subset_erase e (filter_subset _ _)) hc)

private lemma partition_edge_count {P : Finset (Finset (Fin n))} {F : Finset (KEdge n)}
    (hP : IsParts P (univ : Finset (Fin n))) (hOwn : Owns ends P F)
    (ht : ∀ B ∈ P, SpanningTree ends (edgesInside ends F B) B) :
    F.card + P.card = n := by
  classical
  have hcov : P.biUnion (edgesInside ends F) = F := by
    ext e
    constructor
    · intro he
      obtain ⟨B,hB,he'⟩ := mem_biUnion.mp he
      exact (mem_filter.mp he').1
    · intro he
      obtain ⟨B,hB,hends⟩ := hOwn e he
      exact mem_biUnion.mpr ⟨B,hB, mem_filter.mpr ⟨he,hends⟩⟩
  have hd : (P : Set (Finset (Fin n))).PairwiseDisjoint (edgesInside ends F) := by
    intro A hA B hB hn
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact hn (block_eq hP hA hB (mem_filter.mp he).2.1 (mem_filter.mp he').2.1)
  have hcard : ∑ B ∈ P, B.card = n := by
    calc
      _ = (P.biUnion id).card := (card_biUnion hP.disjoint).symm
      _ = _ := by rw [hP.cover,card_univ,Fintype.card_fin]
  rw [← hcov, card_biUnion hd, show P.card = ∑ _ ∈ P, (1 : ℕ) by simp, ← sum_add_distrib]
  refine Eq.trans ?_ hcard
  apply sum_congr rfl
  intro B hB
  have h := (tree_iff_card_connected.mp (ht B hB)).2.2
  have := card_pos.mpr (hP.nonempty B hB)
  omega

private lemma partition_recover {P : Finset (Finset (Fin n))} {F : Finset (KEdge n)}
    (hP : IsParts P (univ : Finset (Fin n))) (hOwn : Owns ends P F)
    (ht : ∀ B ∈ P, SpanningTree ends (edgesInside ends F B) B) :
    partsOf ends F (univ : Finset (Fin n)) = P ∧ CycleFree ends F := by
  classical
  have hb (B : Finset (Fin n)) (hB : B ∈ P) (x : Fin n) (hx : x ∈ B) :
      component ends F (univ : Finset (Fin n)) x = B := by
    ext y
    simp only [component_mem,edgeGraph_reach]
    exact ⟨fun hy => (reach_mem_iff (component_closed hP hOwn hB) hy).mp hx,
      fun hy => reach_mono_edges (filter_subset _ _) ((ht B hB).2.1.2 x hx y hy)⟩
  constructor
  · ext B
    simp only [partsOf,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      have hx : x ∈ P.biUnion id := by rw [hP.cover]; exact mem_univ _
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hx
      rw [hb A hA x ha]
      exact hA
    · intro hB
      obtain ⟨x,hx⟩ := hP.nonempty B hB
      exact ⟨x,hb B hB x hx⟩
  · intro e he hreach
    obtain ⟨B,hB,hends⟩ := hOwn e he
    have hi := reach_inside (fun e' he' => component_closed hP hOwn hB e' (mem_of_mem_erase he'))
      hends.1 hreach
    have heq : edgesInside ends (F.erase e) B = (edgesInside ends F B).erase e := by
      ext a
      simp only [edgesInside,mem_filter,mem_erase]
      tauto
    rw [heq] at hi
    exact (ht B hB).2.2 e (mem_filter.mpr ⟨he,hends⟩) hi

end ForestComponents

section ForestTuples
variable {n k : ℕ}

private lemma forest_parts {F : Fin k → Finset (KEdge n)} (hF : validForests ends F) :
    validParts (componentFamily ends F) := by
  intro i
  obtain ⟨hi,hcard,hacyc⟩ := hF.2 i
  have hP := component_parts (F i)
  refine ⟨hi,?_ ,hP⟩
  have h := partition_edge_count hP (component_owns (F i)) (fun _ => component_block_tree hacyc)
  change (partsOf ends (F i) (univ : Finset (Fin n))).card = i.val+1
  simp only [Fintype.card_fin] at hi hcard
  omega

private lemma flat_blockAt (P : Fin k → Finset (Finset (Fin n))) (i : Fin k) (B : P i) :
    flat P (blockAt P i B) = B.val := by
  simp [flat,blockAt]

private lemma index_blockAt (P : Fin k → Finset (Finset (Fin n))) (j : Fin (Fintype.card (BlockIndex P))) :
    blockAt P ((blockIndex P).symm j).val.1
      ⟨((blockIndex P).symm j).val.2,((blockIndex P).symm j).property⟩ = j := by
  exact (blockIndex P).apply_symm_apply j

private lemma join_split {P : Fin k → Finset (Finset (Fin n))} {F : Fin k → Finset (KEdge n)}
    (hOwn : ∀ i, Owns ends (P i) (F i)) :
    joinLayers P (splitLayers ends P F) = F := by
  classical
  funext i
  ext e
  simp only [joinLayers,mem_biUnion,mem_attach,true_and]
  have heq (B : P i) :
      splitLayers ends P F (blockAt P i B) = edgesInside ends (F i) B.val := by
    simp [splitLayers,blockAt,flat]
  simp only [heq,edgesInside,mem_filter]
  constructor
  · rintro ⟨B,he,_⟩
    exact he
  · intro he
    obtain ⟨B,hB,hh⟩ := hOwn i e he
    exact ⟨⟨B,hB⟩,he,hh⟩

private lemma split_disjoint {P : Fin k → Finset (Finset (Fin n))} {F : Fin k → Finset (KEdge n)}
    (hP : validParts P) (hF : disjointLayers F) :
    disjointLayers (splitLayers ends P F) := by
  intro a b hab
  let A := (blockIndex P).symm a
  let B := (blockIndex P).symm b
  apply Finset.disjoint_left.mpr
  intro e he he'
  have ha : e ∈ F A.val.1 ∧ Inside ends A.val.2 e := mem_filter.mp he
  have hb : e ∈ F B.val.1 ∧ Inside ends B.val.2 e := mem_filter.mp he'
  by_cases h : A.val.1 = B.val.1
  · have hB : B.val.2 ∈ P A.val.1 := h.symm ▸ B.property
    have hval := block_eq (hP A.val.1).2.2 A.property hB ha.2.1 hb.2.1
    exact hab ((blockIndex P).symm.injective (Subtype.ext (Prod.ext h hval)))
  · exact Finset.disjoint_left.mp (hF h) ha.1 hb.1

private lemma edgesInside_join {P : Fin k → Finset (Finset (Fin n))}
    {T : Fin (Fintype.card (BlockIndex P)) → Finset (KEdge n)} (hP : validParts P)
    (ht : ∀ j, SpanningTree ends (T j) (flat P j)) (i : Fin k) (B : P i) :
    edgesInside ends (joinLayers P T i) B.val = T (blockAt P i B) := by
  ext e
  constructor
  · intro he
    obtain ⟨hj,hb⟩ := mem_filter.mp he
    obtain ⟨A,_,ha⟩ := mem_biUnion.mp hj
    have hh : Inside ends A.val e := by simpa only [flat_blockAt] using (ht (blockAt P i A)).1 e ha
    have heq := block_eq (hP i).2.2 A.property B.property hh.1 hb.1
    have hAB : A = B := Subtype.ext heq
    exact hAB ▸ ha
  · intro he
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨B,mem_attach _ _,he⟩,
      by simpa only [flat_blockAt] using (ht (blockAt P i B)).1 e he⟩

private lemma join_forest {P : Fin k → Finset (Finset (Fin n))}
    {T : Fin (Fintype.card (BlockIndex P)) → Finset (KEdge n)} (hP : validParts P)
    (hd : disjointLayers T) (ht : ∀ j, SpanningTree ends (T j) (flat P j)) :
    validForests ends (joinLayers P T) ∧ componentFamily ends (joinLayers P T) = P := by
  have ho (i : Fin k) : Owns ends (P i) (joinLayers P T i) := by
    intro e he
    obtain ⟨B,_,hb⟩ := mem_biUnion.mp he
    exact ⟨B.val,B.property,by simpa only [flat_blockAt] using (ht (blockAt P i B)).1 e hb⟩
  have htree (i : Fin k) (B : Finset (Fin n)) (hB : B ∈ P i) :
      SpanningTree ends (edgesInside ends (joinLayers P T i) B) B := by
    rw [edgesInside_join hP ht i ⟨B,hB⟩]
    simpa only [flat_blockAt] using ht (blockAt P i ⟨B,hB⟩)
  have hr (i : Fin k) := partition_recover (hP i).2.2 (ho i) (htree i)
  refine ⟨⟨?_,fun i => ?_⟩,funext fun i => (hr i).1⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨A,_,ha⟩ := mem_biUnion.mp he
    obtain ⟨B,_,hb⟩ := mem_biUnion.mp he'
    have hne : blockAt P i A ≠ blockAt P j B := fun h =>
      hij (congrArg (fun p : BlockIndex P => p.val.1) ((blockIndex P).injective h))
    exact Finset.disjoint_left.mp (hd hne) ha hb
  · obtain ⟨hi,hcard,hpart⟩ := hP i
    have h := partition_edge_count hpart (ho i) (htree i)
    refine ⟨hi, ?_, (hr i).2⟩
    rw [Fintype.card_fin]
    omega

/-- Splitting each forest into its component trees and taking their union
are inverse for a prescribed family of vertex partitions. -/
private lemma forest_fiber_card {P : Fin k → Finset (Finset (Fin n))} (hP : validParts P) :
    (forestFiber ends P).card = orderedTreeTupleCount ends (flat P) := by
  classical
  unfold orderedTreeTupleCount forestFiber
  refine card_bij' (fun F _ => splitLayers ends P F) (fun T _ => joinLayers P T) ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hF,hP'⟩ := (mem_filter.mp hF).2
    refine mem_filter.mpr ⟨mem_univ _,split_disjoint hP hF.1,?_⟩
    intro j
    exact component_block_tree (hF.2 ((blockIndex P).symm j).val.1).2.2
      (by
        change flat P j ∈ componentFamily ends F ((blockIndex P).symm j).val.1
        rw [hP']
        exact ((blockIndex P).symm j).property)
  · intro T hT
    obtain ⟨hd,ht⟩ := (mem_filter.mp hT).2
    exact mem_filter.mpr ⟨mem_univ _,join_forest hP hd ht⟩
  · intro F hF
    obtain ⟨_,heq⟩ := (mem_filter.mp hF).2
    apply join_split
    rw [← heq]
    exact fun i => component_owns (F i)
  · intro T hT
    have ht := (mem_filter.mp hT).2.2
    funext j
    let p := (blockIndex P).symm j
    let B : P p.val.1 := ⟨p.val.2,p.property⟩
    exact (edgesInside_join hP ht p.val.1 B).trans (congrArg T (index_blockAt P j))

end ForestTuples
end OMA.KalaiProof


namespace OMA.KalaiProof

open Finset KalaiTuple
open scoped BigOperators

private lemma forest_weighted (n k : ℕ) (w : (Fin k → Finset (Finset (Fin n))) → ℕ) :
    (∑ F' ∈ forestTuples (ends (n:=n)), (w (componentFamily ends F') : ℤ)) =
      ∑ P ∈ partsTuples (Fin n) k, (w P : ℤ) * treeCoefficient ends (flat P) := by
  classical
  have hm (F' : Fin k → Finset (KEdge n)) (hF : F' ∈ forestTuples ends) :
      componentFamily ends F' ∈ partsTuples (Fin n) k :=
    mem_filter.mpr ⟨mem_univ _,forest_parts (mem_filter.mp hF).2⟩
  refine ((sum_fiberwise_of_maps_to hm (fun F' => (w (componentFamily ends F') : ℤ))).symm).trans ?_
  apply sum_congr rfl
  intro P hP
  have h := (mem_filter.mp hP).2
  have heq : ((forestTuples (k:=k) (ends (n:=n))).filter (fun F' => componentFamily ends F' = P)) =
      forestFiber ends P := by
    ext F'
    simp [forestTuples,forestFiber]
  calc
    _ = ∑ F' ∈ forestFiber (ends (n:=n)) P, (w P : ℤ) := by
      rw [heq]
      apply sum_congr rfl
      intro F' hF
      rw [(mem_filter.mp hF).2.2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,forest_fiber_card h,treeCoefficient_correct,mul_comm]

private lemma q5 (n k : ℕ) : (F n k : ℤ) =
    ∑ P ∈ partsTuples (Fin n) k, treeCoefficient (ends (n:=n)) (flat P) := by
  simpa [F] using forest_weighted n k (fun _ => 1)

private lemma card_fixed_roots {n k : ℕ} (P : Fin k → Finset (Finset (Fin n))) :
    Fintype.card (FixedRootAssignments P) =
      ∏ p : BlockIndex P, if p.val.1.val = 0 then 1 else p.val.2.card := by
  rw [Fintype.card_pi]
  apply prod_congr rfl
  intro p _
  rw [← Nat.card_eq_fintype_card]
  unfold FirstUnmarked
  split <;> simp [Nat.card_eq_fintype_card]

private lemma q6free (n k : ℕ) : (Gfree n k : ℤ) =
    ∑ P ∈ partsTuples (Fin n) k,
      ((∏ p : BlockIndex P, p.val.2.card : ℕ) : ℤ) * treeCoefficient (ends (n:=n)) (flat P) := by
  unfold Gfree rootedTuplesFree
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_pi,Fintype.card_coe]
  rw [univ_eq_attach]
  have h := sum_attach (forestTuples (k:=k) (ends (n:=n))) (fun F' =>
    ((∏ p : BlockIndex (componentFamily ends F'), p.val.2.card : ℕ) : ℤ))
  exact h.trans (forest_weighted n k (fun P => ∏ p : BlockIndex P, p.val.2.card))

private lemma q6fixed (n k : ℕ) : (GfirstUnmarked n k : ℤ) =
    ∑ P ∈ partsTuples (Fin n) k,
      ((∏ p : BlockIndex P, if p.val.1.val = 0 then 1 else p.val.2.card : ℕ) : ℤ) *
        treeCoefficient (ends (n:=n)) (flat P) := by
  unfold GfirstUnmarked rootedTuplesFixed
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [card_fixed_roots]
  rw [univ_eq_attach]
  exact (sum_attach (forestTuples (k:=k) (ends (n:=n))) (fun F' =>
    (((∏ p : BlockIndex (componentFamily ends F'),
      if p.val.1.val = 0 then 1 else p.val.2.card) : ℕ) : ℤ))).trans
      (forest_weighted n k (fun P => ∏ p : BlockIndex P, if p.val.1.val = 0 then 1 else p.val.2.card))

end OMA.KalaiProof

theorem OMA.solution : type_of% @OMA.S_mo_280443.main :=
  ⟨KalaiProof.q1, KalaiProof.q2, KalaiProof.q3, KalaiProof.q4, KalaiProof.q5,
    KalaiProof.q6free, KalaiProof.q6fixed⟩
