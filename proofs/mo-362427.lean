import OMAStatements.S_mo_362427

open OMA.S_mo_362427

namespace OMA

private def cycleFour : SimpleGraph (Fin 4) where
  Adj a b := (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)
  symm := by
    constructor
    intro a b h
    exact h.symm
  loopless := by
    constructor
    intro a h
    rcases h with h | h <;> omega

private instance cycleFourDecidable : DecidableRel cycleFour.Adj :=
  fun a b => inferInstanceAs
    (Decidable ((a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)))

private lemma cycleFourDegree : ∀ a, cycleFour.degree a = 2 := by decide

private lemma cycleFourTriangle :
    ∀ a b c, cycleFour.Adj a b → cycleFour.Adj b c → ¬ cycleFour.Adj c a := by
  decide

private lemma cycleFourConnected : cycleFour.Connected := by
  have hreach : ∀ a b, cycleFour.Reachable a b := by
    intro a b
    have ha : cycleFour.Reachable a 0 := by
      fin_cases a
      · exact SimpleGraph.Reachable.refl _
      · exact (show cycleFour.Adj (1 : Fin 4) 2 by decide).reachable.trans
          (show cycleFour.Adj (2 : Fin 4) 0 by decide).reachable
      · exact (show cycleFour.Adj (2 : Fin 4) 0 by decide).reachable
      · exact (show cycleFour.Adj (3 : Fin 4) 0 by decide).reachable
    have hb : cycleFour.Reachable b 0 := by
      fin_cases b
      · exact SimpleGraph.Reachable.refl _
      · exact (show cycleFour.Adj (1 : Fin 4) 2 by decide).reachable.trans
          (show cycleFour.Adj (2 : Fin 4) 0 by decide).reachable
      · exact (show cycleFour.Adj (2 : Fin 4) 0 by decide).reachable
      · exact (show cycleFour.Adj (3 : Fin 4) 0 by decide).reachable
    exact ha.trans hb.symm
  exact ⟨hreach⟩

private lemma cardEdgesOfDegreeTwo {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ a, G.degree a = 2) :
    G.edgeFinset.card = Fintype.card V := by
  have hs := G.sum_degrees_eq_twice_card_edges
  simp [h] at hs
  omega

private lemma fourVertices {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : CircleFlag G) : 4 ≤ Fintype.card V := by
  classical
  rcases h with ⟨hc, hd, ht⟩
  obtain ⟨v⟩ := hc.nonempty
  have hv : (G.neighborFinset v).card = 2 := hd v
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hv
  have hva : G.Adj v a := by
    have hm : a ∈ G.neighborFinset v := by simp [he]
    simpa only [SimpleGraph.mem_neighborFinset] using hm
  have hvb : G.Adj v b := by
    have hm : b ∈ G.neighborFinset v := by simp [he]
    simpa only [SimpleGraph.mem_neighborFinset] using hm
  have ha : (G.neighborFinset a).card = 2 := hd a
  obtain ⟨x, y, hxy, he'⟩ := Finset.card_eq_two.mp ha
  have hax : G.Adj a x := by
    have hm : x ∈ G.neighborFinset a := by simp [he']
    simpa only [SimpleGraph.mem_neighborFinset] using hm
  have hay : G.Adj a y := by
    have hm : y ∈ G.neighborFinset a := by simp [he']
    simpa only [SimpleGraph.mem_neighborFinset] using hm
  obtain ⟨c, hcv, hac⟩ : ∃ c, c ≠ v ∧ G.Adj a c := by
    by_cases hx : x = v
    · exact ⟨y, fun hy => hxy (hx.trans hy.symm), hay⟩
    · exact ⟨x, hx, hax⟩
  have hcb : c ≠ b := by
    intro heq
    subst c
    exact ht v a b hva hac hvb.symm
  have hav : a ≠ v := hva.symm.ne
  have hbv : b ≠ v := hvb.symm.ne
  have hca : c ≠ a := hac.symm.ne
  have hcard : ({c, a, b, v} : Finset V).card = 4 := by
    simp [hca, hcb, hcv, hab, hav, hbv]
  rw [← hcard]
  exact Finset.card_le_univ _

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_362427.main := by
  constructor
  · refine ⟨OMA.cycleFour, OMA.cycleFourDecidable, ?_, ?_⟩
    · exact ⟨OMA.cycleFourConnected, OMA.cycleFourDegree, OMA.cycleFourTriangle⟩
    · simpa using OMA.cardEdgesOfDegreeTwo OMA.cycleFour OMA.cycleFourDegree
  · intro V _ G _ h
    have hv := OMA.fourVertices G h
    exact ⟨hv, by rwa [OMA.cardEdgesOfDegreeTwo G h.2.1]⟩
