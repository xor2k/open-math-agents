import OMAStatements.S_mo_186126
import Mathlib

open OMA.S_mo_186126
open CorridorCount CorridorGrid CorridorSampling
open scoped Classical

namespace OMACorridorProof

lemma partition_card {α : Type*} (A : Finset α) (p q no yes : α → Prop)
    [DecidablePred p] [DecidablePred no] [DecidablePred yes]
    (hn : ∀ x, no x ↔ p x ∧ ¬ q x)
    (hy : ∀ x, yes x ↔ p x ∧ q x) :
    (A.filter p).card = (A.filter no).card + (A.filter yes).card := by
  have hs : A.filter yes ⊆ A.filter p := by
    intro x hx
    obtain ⟨hxA, hxy⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxA, ((hy x).mp hxy).1⟩
  have he : A.filter p \ A.filter yes = A.filter no := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, hn, hy]
    tauto
  simpa only [he] using (Finset.card_sdiff_add_card_eq_card hs).symm

section

variable {E : Type*} [DecidableEq E]

lemma fits_required (T : Finset E) (e : E) (required deleted : List E) :
    fits T (e :: required) deleted ↔ fits T required deleted ∧ e ∈ T := by
  simp only [fits, List.forall_mem_cons]
  tauto

lemma fits_deleted (T : Finset E) (e : E) (required deleted : List E) :
    fits T required (e :: deleted) ↔ fits T required deleted ∧ e ∉ T := by
  simp only [fits, List.forall_mem_cons]
  tauto

lemma fits_append (T : Finset E) (r₁ r₂ d₁ d₂ : List E) :
    fits T (r₁ ++ r₂) (d₁ ++ d₂) ↔ fits T r₁ d₁ ∧ fits T r₂ d₂ := by
  simp only [fits, List.forall_mem_append]
  tauto

lemma force_correct (A : Finset (Finset E)) (oracle : List E → ℤ)
    (hOracle : ∀ d, oracle d = ((A.filter (fun T => fits T [] d)).card : ℤ))
    (required deleted : List E) :
    force oracle required deleted = ((A.filter (fun T => fits T required deleted)).card : ℤ) := by
  induction required generalizing deleted with
  | nil =>
      simpa only [force] using hOracle deleted
  | cons e required ih =>
      rw [force, ih deleted, ih (e :: deleted)]
      have h := partition_card A
        (fun T => fits T required deleted) (fun T => e ∈ T)
        (fun T => fits T required (e :: deleted)) (fun T => fits T (e :: required) deleted)
        (fun T => fits_deleted T e required deleted)
        (fun T => fits_required T e required deleted)
      omega

lemma avoid_correct (A : Finset (Finset E)) (oracle : List E → ℤ)
    (hOracle : ∀ d, oracle d = ((A.filter (fun T => fits T [] d)).card : ℤ))
    (bs : List (List E × List E)) (required deleted : List E) :
    avoid oracle bs required deleted =
      ((A.filter (fun T => (∀ b ∈ bs, ¬ fits T b.1 b.2) ∧ fits T required deleted)).card : ℤ) := by
  induction bs generalizing required deleted with
  | nil =>
      simpa [avoid] using force_correct A oracle hOracle required deleted
  | cons b bs ih =>
      rw [avoid, ih required deleted, ih (b.1 ++ required) (b.2 ++ deleted)]
      have h := partition_card A
        (fun T => (∀ p ∈ bs, ¬ fits T p.1 p.2) ∧ fits T required deleted)
        (fun T => fits T b.1 b.2)
        (fun T => (∀ p ∈ b :: bs, ¬ fits T p.1 p.2) ∧ fits T required deleted)
        (fun T => (∀ p ∈ bs, ¬ fits T p.1 p.2) ∧ fits T (b.1 ++ required) (b.2 ++ deleted))
        (by
          intro T
          simp only [List.forall_mem_cons]
          tauto)
        (by
          intro T
          simp only [fits_append]
          tauto)
      omega

lemma decode_correct (A : Finset (Finset E)) (ways : List E → List E → ℕ)
    (hWays : ∀ r d, ways r d = (A.filter (fun T => fits T r d)).card)
    (es required deleted : List E)
    (hCover : ∀ T ∈ A.filter (fun T => fits T required deleted),
      ∀ e ∈ T, e ∈ es ∨ e ∈ required) :
    (∀ i, i < ways required deleted →
      decode ways es required deleted i ∈ A.filter (fun T => fits T required deleted)) ∧
    (∀ i j, i < ways required deleted → j < ways required deleted →
      decode ways es required deleted i = decode ways es required deleted j → i = j) := by
  induction es generalizing required deleted with
  | nil =>
      have heq : ∀ T ∈ A.filter (fun T => fits T required deleted),
          T = required.toFinset := by
        intro T hT
        apply Finset.ext
        intro e
        constructor
        · intro he
          apply List.mem_toFinset.mpr
          simpa using hCover T hT e he
        · intro he
          exact (Finset.mem_filter.mp hT).2.1 e (List.mem_toFinset.mp he)
      have hsmall : ways required deleted ≤ 1 := by
        rw [hWays]
        apply Finset.card_le_one.mpr
        intro T hT U hU
        exact (heq T hT).trans (heq U hU).symm
      constructor
      · intro i hi
        have hpos : 0 < (A.filter (fun T => fits T required deleted)).card := by
          rw [← hWays required deleted]
          omega
        obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
        rw [decode, ← heq T hT]
        exact hT
      · intro i j hi hj _
        omega
  | cons e es ih =>
      have hsum : ways required deleted =
          ways required (e :: deleted) + ways (e :: required) deleted := by
        rw [hWays required deleted, hWays required (e :: deleted),
          hWays (e :: required) deleted]
        exact partition_card A
          (fun T => fits T required deleted) (fun T => e ∈ T)
          (fun T => fits T required (e :: deleted)) (fun T => fits T (e :: required) deleted)
          (fun T => fits_deleted T e required deleted)
          (fun T => fits_required T e required deleted)
      have hCoverOmit : ∀ T ∈ A.filter (fun T => fits T required (e :: deleted)),
          ∀ x ∈ T, x ∈ es ∨ x ∈ required := by
        intro T hT x hx
        obtain ⟨hA, hf⟩ := Finset.mem_filter.mp hT
        obtain ⟨hf, he⟩ := (fits_deleted T e required deleted).mp hf
        rcases hCover T (Finset.mem_filter.mpr ⟨hA, hf⟩) x hx with hxs | hxr
        · rcases List.mem_cons.mp hxs with rfl | hxs
          · exact (he hx).elim
          · exact Or.inl hxs
        · exact Or.inr hxr
      have hCoverTake : ∀ T ∈ A.filter (fun T => fits T (e :: required) deleted),
          ∀ x ∈ T, x ∈ es ∨ x ∈ e :: required := by
        intro T hT x hx
        obtain ⟨hA, hf⟩ := Finset.mem_filter.mp hT
        have hf' := ((fits_required T e required deleted).mp hf).1
        rcases hCover T (Finset.mem_filter.mpr ⟨hA, hf'⟩) x hx with hxs | hxr
        · rcases List.mem_cons.mp hxs with hxe | hxs
          · exact Or.inr (List.mem_cons.mpr (Or.inl hxe))
          · exact Or.inl hxs
        · exact Or.inr (List.mem_cons.mpr (Or.inr hxr))
      obtain ⟨memOmit, injOmit⟩ := ih required (e :: deleted) hCoverOmit
      obtain ⟨memTake, injTake⟩ := ih (e :: required) deleted hCoverTake
      have omitEdge : ∀ i, i < ways required (e :: deleted) →
          e ∉ decode ways es required (e :: deleted) i := by
        intro i hi
        have hf := (Finset.mem_filter.mp (memOmit i hi)).2
        exact ((fits_deleted _ e required deleted).mp hf).2
      have takeEdge : ∀ i, i < ways (e :: required) deleted →
          e ∈ decode ways es (e :: required) deleted i := by
        intro i hi
        have hf := (Finset.mem_filter.mp (memTake i hi)).2
        exact ((fits_required _ e required deleted).mp hf).2
      constructor
      · intro i hi
        by_cases h : i < ways required (e :: deleted)
        · simp only [decode, if_pos h]
          obtain ⟨hA, hf⟩ := Finset.mem_filter.mp (memOmit i h)
          exact Finset.mem_filter.mpr ⟨hA, ((fits_deleted _ e required deleted).mp hf).1⟩
        · have hi' : i - ways required (e :: deleted) < ways (e :: required) deleted := by
            omega
          simp only [decode, if_neg h]
          obtain ⟨hA, hf⟩ := Finset.mem_filter.mp (memTake _ hi')
          exact Finset.mem_filter.mpr ⟨hA, ((fits_required _ e required deleted).mp hf).1⟩
      · intro i j hi hj hij
        by_cases hio : i < ways required (e :: deleted)
        · by_cases hjo : j < ways required (e :: deleted)
          · simp only [decode, if_pos hio, if_pos hjo] at hij
            exact injOmit i j hio hjo hij
          · simp only [decode, if_pos hio, if_neg hjo] at hij
            have hj' : j - ways required (e :: deleted) < ways (e :: required) deleted := by
              omega
            exfalso
            apply omitEdge i hio
            rw [hij]
            exact takeEdge _ hj'
        · have hi' : i - ways required (e :: deleted) < ways (e :: required) deleted := by
            omega
          by_cases hjo : j < ways required (e :: deleted)
          · simp only [decode, if_neg hio, if_pos hjo] at hij
            exfalso
            apply omitEdge j hjo
            rw [← hij]
            exact takeEdge _ hi'
          · simp only [decode, if_neg hio, if_neg hjo] at hij
            have hj' : j - ways required (e :: deleted) < ways (e :: required) deleted := by
              omega
            have heq := injTake _ _ hi' hj' hij
            omega

end

section

variable {r c : ℕ}

lemma tree_subset {T : Finset (Edge r c)} (hT : T ∈ trees r c) :
    T ⊆ gridEdges r c :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1

lemma ordinary_correct (r c : ℕ) (deleted : List (Edge r c)) :
    ordinaryTreeCount r c deleted =
      (((trees r c).filter (fun T => fits T [] deleted)).card : ℤ) := by
  unfold ordinaryTreeCount
  apply congrArg (fun A : Finset (Finset (Edge r c)) => (A.card : ℤ))
  ext T
  simp only [trees, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, htree⟩
    refine ⟨⟨?_, htree⟩, ?_⟩
    · intro e he
      exact (Finset.mem_sdiff.mp (hsub he)).1
    · refine ⟨by simp, ?_⟩
      intro e hed he
      exact (Finset.mem_sdiff.mp (hsub he)).2 (List.mem_toFinset.mpr hed)
  · rintro ⟨⟨hsub, htree⟩, hfit⟩
    refine ⟨?_, htree⟩
    intro e he
    exact Finset.mem_sdiff.mpr ⟨hsub he, fun hd => hfit.2 e (List.mem_toFinset.mp hd) he⟩

lemma edge_adj {T : Finset (Edge r c)} {v w : Cell r c} :
    (edgeGraph T).Adj v w ↔ s(v, w) ∈ T ∧ v ≠ w := by
  simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

lemma grid_edge {v w : Cell r c} :
    s(v, w) ∈ gridEdges r c ↔ (grid r c).Adj v w := by
  simp only [gridEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]

lemma pattern_deleted {v a b : Cell r c} {e : Edge r c} :
    e ∈ (pattern v a b).2 ↔
      ∃ w, ((grid r c).Adj v w ∧ w ≠ a ∧ w ≠ b) ∧ s(v, w) = e := by
  simp only [pattern, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]

lemma pattern_fits {T : Finset (Edge r c)} {v a b : Cell r c}
    (hT : T ⊆ gridEdges r c) (hop : opposite v a b) :
    fits T (pattern v a b).1 (pattern v a b).2 ↔
      ∀ w, (edgeGraph T).Adj v w ↔ w = a ∨ w = b := by
  constructor
  · intro hf w
    constructor
    · intro hw
      by_cases ha : w = a
      · exact Or.inl ha
      by_cases hb : w = b
      · exact Or.inr hb
      have he := (edge_adj.mp hw).1
      have hg := grid_edge.mp (hT he)
      exact (hf.2 _ (pattern_deleted.mpr ⟨w, ⟨hg, ha, hb⟩, rfl⟩) he).elim
    · rintro (rfl | rfl)
      · exact edge_adj.mpr ⟨hf.1 _ (by simp [pattern]), (grid r c).ne_of_adj hop.1⟩
      · exact edge_adj.mpr ⟨hf.1 _ (by simp [pattern]), (grid r c).ne_of_adj hop.2.1⟩
  · intro h
    constructor
    · intro e he
      change e ∈ [s(v, a), s(v, b)] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (edge_adj.mp ((h a).mpr (Or.inl rfl))).1
      · exact (edge_adj.mp ((h b).mpr (Or.inr rfl))).1
    · intro e he heT
      obtain ⟨w, ⟨hg, ha, hb⟩, rfl⟩ := pattern_deleted.mp he
      exact ((h w).mp (edge_adj.mpr ⟨heT, (grid r c).ne_of_adj hg⟩)).elim ha hb

lemma mem_patterns {p : List (Edge r c) × List (Edge r c)} :
    p ∈ patterns r c ↔
      ∃ t : Cell r c × Cell r c × Cell r c,
        opposite t.1 t.2.1 t.2.2 ∧ pattern t.1 t.2.1 t.2.2 = p := by
  simp only [patterns, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]

lemma corridor_iff {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c) :
    hasCorridor T ↔ ∃ p ∈ patterns r c, fits T p.1 p.2 := by
  constructor
  · rintro ⟨v, a, b, hop, h⟩
    exact ⟨pattern v a b, mem_patterns.mpr ⟨(v, a, b), hop, rfl⟩,
      (pattern_fits hT hop).mpr h⟩
  · rintro ⟨p, hp, hf⟩
    obtain ⟨⟨v, a, b⟩, hop, rfl⟩ := mem_patterns.mp hp
    exact ⟨v, a, b, hop, (pattern_fits hT hop).mp hf⟩

lemma grid_count_correct (r c : ℕ) (required deleted : List (Edge r c)) :
    corridorCount r c required deleted =
      (((corridorFreeTrees r c).filter (fun T => fits T required deleted)).card : ℤ) := by
  unfold corridorCount
  rw [avoid_correct (trees r c) (ordinaryTreeCount r c) (ordinary_correct r c)]
  apply congrArg (fun A : Finset (Finset (Edge r c)) => (A.card : ℤ))
  ext T
  simp only [corridorFreeTrees, Finset.mem_filter]
  constructor
  · rintro ⟨hT, havoid, hf⟩
    refine ⟨⟨hT, ?_⟩, hf⟩
    intro hc
    obtain ⟨p, hp, hpf⟩ := (corridor_iff (tree_subset hT)).mp hc
    exact havoid p hp hpf
  · rintro ⟨⟨hT, hc⟩, hf⟩
    exact ⟨hT, fun p hp hpf => hc ((corridor_iff (tree_subset hT)).mpr ⟨p, hp, hpf⟩), hf⟩

end

end OMACorridorProof

theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  refine ⟨OMACorridorProof.grid_count_correct r c, ?_⟩
  let A := corridorFreeTrees r c
  let ways : List (Edge r c) → List (Edge r c) → ℕ :=
    fun required deleted => (corridorCount r c required deleted).toNat
  have hWays : ∀ required deleted,
      ways required deleted = (A.filter (fun T => fits T required deleted)).card := by
    intro required deleted
    simp [ways, A, OMACorridorProof.grid_count_correct]
  have hFull : A.filter (fun T => fits T [] []) = A := by
    ext T
    simp [fits]
  have hCover : ∀ T ∈ A.filter (fun T => fits T [] []),
      ∀ e ∈ T, e ∈ (gridEdges r c).toList ∨ e ∈ ([] : List (Edge r c)) := by
    intro T hT e he
    have hAT : T ∈ A := (Finset.mem_filter.mp hT).1
    have hTree : T ∈ trees r c := (Finset.mem_filter.mp hAT).1
    exact Or.inl (Finset.mem_toList.mpr (OMACorridorProof.tree_subset hTree he))
  obtain ⟨hMem, hInj⟩ :=
    OMACorridorProof.decode_correct A ways hWays (gridEdges r c).toList [] [] hCover
  have hBound (i : Fin A.card) : i.val < ways [] [] := by
    simpa only [hWays [] [], hFull] using i.isLt
  have hValid (i : Fin A.card) : decode ways (gridEdges r c).toList [] [] i.val ∈ A := by
    simpa only [hFull] using hMem i.val (hBound i)
  let f : Fin A.card → ↥A := fun i =>
    ⟨decode ways (gridEdges r c).toList [] [] i.val, hValid i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply hInj i.val j.val (hBound i) (hBound j)
    exact congrArg Subtype.val hij
  have hsurj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv (f := f) A.equivFin.symm).mp hinj
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => rfl⟩
