import OMAStatements.S_mo_471617
import Mathlib

open OMA.S_mo_471617 in
theorem OMA.solution : type_of% @OMA.S_mo_471617.main := by
  intro U T
  obtain ⟨u⟩ := T.nonempty
  have atomElm : ∀ a, isAtom T.mem a → isElm T.mem a := by
    intro a h
    obtain ⟨y, hy⟩ := T.elements a
    obtain ⟨h1, h2⟩ := (h y).1 hy
    subst h2
    exact h1
  have hatom : ∀ a, isNode T.edge a → isElm T.mem a := by
    intro a ha
    obtain ⟨b, x, h | h⟩ := ha
    · exact atomElm a (T.simplicity x a b h).2.1
    · exact atomElm a (T.simplicity x b a h).2.2
  by_cases hn : ∃ a, isNode T.edge a
  · obtain ⟨a0, ha0⟩ := hn
    obtain ⟨G, hG⟩ := T.comprehension (fun y => isNode T.edge y) ⟨a0, hatom a0 ha0, ha0⟩
    have hgraph : isGraph T.mem T.edge G := by
      intro x a b hx he
      exact absurd ⟨a, b, he⟩ (T.dichotomy x ((hG x).1 hx).2)
    have scg : isSCG T.mem T.edge G := by
      refine ⟨⟨hgraph, ?_⟩, hgraph, ?_⟩
      · intro u v e1 e2 h1 h2 he1 he2
        have : isEdge T.edge e1 := by
          rcases he1 with h | h
          · exact ⟨u, v, h⟩
          · exact ⟨v, u, h⟩
        exact absurd this (T.dichotomy e1 ((hG e1).1 h1).2)
      · rintro ⟨X, Y, _, ⟨_, _, hnc⟩, hU⟩
        obtain ⟨p, hp⟩ := T.elements X
        obtain ⟨q, hq⟩ := T.elements Y
        have hpG := (hG p).1 ((hU p).2 (Or.inl hp))
        have hqG := (hG q).1 ((hU q).2 (Or.inr hq))
        obtain ⟨x, y, hx, _⟩ := T.edges_total p q hpG.2 hqG.2
        exact hnc ⟨x, p, q, hx, Or.inl ⟨hp, hq⟩⟩
    obtain ⟨a, ha, hna⟩ := T.nodes_exhaust G scg
    exact hna ((hG a).2 ⟨hatom a ha, ha⟩)
  · have hne : ∀ x a b, ¬ T.edge x a b := fun x a b h => hn ⟨a, b, x, Or.inl h⟩
    obtain ⟨y0, hy0⟩ := T.elements u
    have hel : isElm T.mem y0 := ⟨u, hy0⟩
    obtain ⟨G, hG⟩ := T.comprehension (fun y => y = y0) ⟨y0, hel, rfl⟩
    have hgraph : isGraph T.mem T.edge G := by
      intro x a b hx he
      exact (hne _ _ _ he).elim
    have scg : isSCG T.mem T.edge G := by
      refine ⟨⟨hgraph, ?_⟩, hgraph, ?_⟩
      · intro u v e1 e2 h1 h2 he1 he2
        have a1 := ((hG e1).1 h1).2
        have a2 := ((hG e2).1 h2).2
        exact a1.trans a2.symm
      · rintro ⟨X, Y, hXY, ⟨_, _, _⟩, hU⟩
        obtain ⟨p, hp⟩ := T.elements X
        obtain ⟨q, hq⟩ := T.elements Y
        have hp0 := ((hG p).1 ((hU p).2 (Or.inl hp))).2
        have hq0 := ((hG q).1 ((hU q).2 (Or.inr hq))).2
        subst hp0
        subst hq0
        apply hXY
        apply T.extensionality
        intro z
        constructor
        · intro hz
          have := ((hG z).1 ((hU z).2 (Or.inl hz))).2
          subst this
          exact hq
        · intro hz
          have := ((hG z).1 ((hU z).2 (Or.inr hz))).2
          subst this
          exact hp
    obtain ⟨a, ha, _⟩ := T.nodes_exhaust G scg
    exact hn ⟨a, ha⟩
