import OMAStatements.S_mo_469845
import Mathlib

namespace OMAH469845
open SimpleGraph

lemma adj_inl {V : Type} {n : ℕ} (G : SimpleGraph V) {x y : V ⊕ Fin n}
    (h : (G.map (Function.Embedding.inl)).Adj x y) : (∃ a, x = Sum.inl a) ∧ ∃ b, y = Sum.inl b := by
  rw [SimpleGraph.map_adj] at h
  obtain ⟨a, b, -, rfl, rfl⟩ := h
  exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

lemma supp_inl {V : Type} {n : ℕ} (G : SimpleGraph V) {u v : V ⊕ Fin n}
    (p : (G.map (Function.Embedding.inl)).Walk u v) (hp : p.length ≠ 0) :
    ∀ x ∈ p.support, ∃ a, x = Sum.inl a := by
  induction p with
  | nil => simp at hp
  | @cons u w v h q ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (adj_inl G h).1
    · cases q with
      | nil =>
        simp at hx
        subst hx
        exact (adj_inl G h).2
      | cons h' q' => exact ih (by simp) x hx

end OMAH469845

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  classical
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  let T := V × {l : List V // l.Nodup}
  refine ⟨Fintype.card T, G.map (Function.Embedding.inl : V ↪ V ⊕ Fin (Fintype.card T)), ⟨SimpleGraph.Embedding.map _ G⟩, ?_⟩
  let g : V ⊕ Fin (Fintype.card T) → V := Sum.elim id (fun _ => v0)
  have ginj : ∀ x y : V ⊕ Fin (Fintype.card T), (∃ a, x = Sum.inl a) → (∃ b, y = Sum.inl b) →
      g x = g y → x = y := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩ h
    simp [g] at h
    rw [h]
  have key : ∀ (x : OMA.S_mo_469845.RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin (Fintype.card T)))),
      ∀ y ∈ x.2.1.support, ∃ a, y = Sum.inl a := by
    rintro ⟨u, w, hw⟩
    exact OMAH469845.supp_inl G w (by
      intro h0; exact hw.not_nil (SimpleGraph.Walk.length_eq_zero_iff.mp h0))
  let F : OMA.S_mo_469845.RootedCycles (G.map (Function.Embedding.inl : V ↪ V ⊕ Fin (Fintype.card T))) → T := fun x =>
    (g x.1, ⟨x.2.1.support.tail.map g, by
      apply List.Nodup.map_on _ x.2.2.support_nodup
      intro a ha b hb hab
      exact ginj a b (key x a (List.mem_of_mem_tail ha)) (key x b (List.mem_of_mem_tail hb)) hab⟩)
  have Finj : Function.Injective F := by
    rintro ⟨u, w, hw⟩ ⟨u', w', hw'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    simp only [F] at h1 h2
    have hu : u = u' := ginj u u' (key ⟨u, w, hw⟩ u w.start_mem_support)
      (key ⟨u', w', hw'⟩ u' w'.start_mem_support) h1
    subst hu
    have ht : w.support.tail = w'.support.tail := by
      have hl : ∀ l : List (V ⊕ Fin (Fintype.card T)), (∀ y ∈ l, ∃ a, y = Sum.inl a) →
          (l.map g).map Sum.inl = l := by
        intro l hl
        rw [List.map_map]
        conv_rhs => rw [← List.map_id l]
        apply List.map_congr_left
        intro y hy
        obtain ⟨a, rfl⟩ := hl y hy
        rfl
      rw [← hl _ (fun y hy => key ⟨u, w, hw⟩ y (List.mem_of_mem_tail hy)),
        ← hl _ (fun y hy => key ⟨u, w', hw'⟩ y (List.mem_of_mem_tail hy)), h2]
    have : w = w' := SimpleGraph.Walk.ext_support (by
      rw [← List.cons_head_tail w.support_ne_nil, ← List.cons_head_tail w'.support_ne_nil, ht]
      simp [SimpleGraph.Walk.head_support])
    subst this
    rfl
  have := Nat.card_le_card_of_injective F Finj
  rw [Nat.card_eq_fintype_card (α := T)] at this
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega
