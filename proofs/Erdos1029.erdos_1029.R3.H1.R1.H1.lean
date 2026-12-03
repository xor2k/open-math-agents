import OMAReductions.R_Erdos1029_erdos_1029_R3_H1_R1
import Mathlib

/-!
# Critical Ramsey graphs and clique deletion

The least Ramsey size gives a critical graph one vertex below it. Deleting a vertex from
each forbidden clique leaves an induced subgraph below the corresponding Ramsey size.
-/

open Finset SimpleGraph

private def ramseySizes (a b : ℕ) : Set ℕ :=
  {n | ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)}

private theorem classicalRamsey_eq_sInf_ramseySizes (a b : ℕ) :
    classicalRamsey a b = sInf (ramseySizes a b) := by
  simp only [ramseySizes, classicalRamsey, graphRamsey,
    not_and_or, not_cliqueFree_iff_top_isContained]

-- The two-color argument generalizes `forcesClique_choose` from the R3 reduction by @Saschadss.
private theorem ramseySizes_nonempty (a b : ℕ) : (ramseySizes a b).Nonempty := by
  classical
  refine ⟨(b + a).choose b, ?_⟩
  intro G hG
  let color (s : Finset (Fin ((b + a).choose b))) := decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose b a color univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (card_pair hxy)
    exact (G.compl_adj x y).2 ⟨hxy, by simpa [color, hxy] using hc⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (card_pair hxy)
    simpa [color, hxy] using hc

private theorem card_lt_classicalRamsey {V : Type} [Fintype V] {a b : ℕ}
    {G : SimpleGraph V} (ha : G.CliqueFree a) (hb : Gᶜ.CliqueFree b) :
    Fintype.card V < classicalRamsey a b := by
  have hRamsey : classicalRamsey a b ∈ ramseySizes a b := by
    rw [classicalRamsey_eq_sInf_ramseySizes]
    exact Nat.sInf_mem (ramseySizes_nonempty a b)
  by_contra! hSize
  let e := (Fin.castLEEmb hSize).trans (Fintype.equivFin V).symm.toEmbedding
  let f := SimpleGraph.Embedding.comap e G
  exact hRamsey (G.comap e) ⟨ha.comap f.isContained, hb.comap f.complEquiv.isContained⟩

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H1 := by
  constructor
  · intro a ha
    let G : SimpleGraph (Fin 0) := ⊥
    have hEmpty : Fintype.card (Fin 0) < a := by
      simpa only [Fintype.card_fin] using Nat.lt_of_succ_le ha
    have hPos : 1 ≤ classicalRamsey a a := by
      apply Nat.succ_le_of_lt
      simpa only [Fintype.card_fin] using card_lt_classicalRamsey
        (cliqueFree_of_card_lt (G := G) hEmpty) (cliqueFree_of_card_lt (G := Gᶜ) hEmpty)
    refine ⟨hPos, ?_⟩
    by_contra hNo
    have hMem : classicalRamsey a a - 1 ∈ ramseySizes a a :=
      fun H hH => hNo ⟨H, hH⟩
    have hLe := Nat.sInf_le hMem
    rw [← classicalRamsey_eq_sInf_ramseySizes] at hLe
    omega
  · intro M B a b G ha hb hBad
    let cliques (H : SimpleGraph (Fin M)) [DecidableRel H.Adj] (n : ℕ) :=
      ((univ : Finset (Fin M)).powersetCard n).filter
        (fun S : Finset (Fin M) => H.IsClique (S : Set (Fin M)))
    have memCliques {H : SimpleGraph (Fin M)} [DecidableRel H.Adj] {n : ℕ}
        {S : Finset (Fin M)} :
        S ∈ cliques H n ↔ H.IsNClique n S := by
      simp only [cliques, mem_filter, mem_powersetCard, subset_univ,
        true_and, isNClique_iff, and_comm]
    change (cliques G a).card + (cliques Gᶜ b).card ≤ B at hBad
    let bad := cliques G a ∪ cliques Gᶜ b
    have hNonempty (S : bad) : (S : Finset (Fin M)).Nonempty := by
      apply card_pos.mp
      rcases mem_union.mp S.property with hRed | hBlue
      · rw [(memCliques.mp hRed).card_eq]
        exact Nat.lt_of_succ_le ha
      · rw [(memCliques.mp hBlue).card_eq]
        exact Nat.lt_of_succ_le hb
    let pick (S : bad) : Fin M := (hNonempty S).choose
    let removed := bad.attach.image pick
    let remaining := removedᶜ
    have hFree {H : SimpleGraph (Fin M)} [DecidableRel H.Adj] {n : ℕ}
        (h : cliques H n ⊆ bad) :
        (H.induce (remaining : Set (Fin M))).CliqueFree n := by
      rw [H.cliqueFree_induce_iff]
      intro S hSubset hS
      let S' : bad := ⟨S, h (memCliques.mpr hS)⟩
      have hPicked : pick S' ∈ S := (hNonempty S').choose_spec
      have hRemoved : pick S' ∈ removed := mem_image_of_mem pick (mem_attach _ _)
      exact (mem_compl.mp (hSubset hPicked)) hRemoved
    let H : SimpleGraph remaining := G.induce (remaining : Set (Fin M))
    have hCompl : Hᶜ = Gᶜ.induce (remaining : Set (Fin M)) := by
      ext x y
      change (x ≠ y ∧ ¬ G.Adj ↑x ↑y) ↔ ((x : Fin M) ≠ ↑y ∧ ¬ G.Adj ↑x ↑y)
      exact and_congr (not_congr Subtype.ext_iff) Iff.rfl
    have hRed : H.CliqueFree a := hFree (H := G) subset_union_left
    have hBlue : Hᶜ.CliqueFree b := by
      rw [hCompl]
      exact hFree (H := Gᶜ) subset_union_right
    have hRemoved : removed.card ≤ B := calc
      removed.card ≤ bad.attach.card := card_image_le
      _ = bad.card := card_attach
      _ ≤ B := (card_union_le _ _).trans hBad
    have hRemaining : M - B ≤ Fintype.card remaining := by
      rw [Fintype.card_coe]
      change M - B ≤ (removedᶜ).card
      rw [card_compl, Fintype.card_fin]
      exact Nat.sub_le_sub_left hRemoved M
    exact hRemaining.trans_lt (card_lt_classicalRamsey hRed hBlue)
