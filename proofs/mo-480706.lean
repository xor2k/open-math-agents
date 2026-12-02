import OMAStatements.S_mo_480706

open Finset OMA.S_mo_480706

namespace OMA.S_mo_480706

/-- A fixed-length continuation using distinct vertices from the available set. -/
private def PathTails {V : Type} (adj : V → V → Prop) (dest : V)
    (k : ℕ) (u : V) (S : Finset V) :=
  {l : List V // l.length = k ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ S) ∧
    (u :: l).IsChain adj ∧ l.getLastD u = dest}

private instance {V : Type} [Finite V] (adj : V → V → Prop) (dest : V)
    (k : ℕ) (u : V) (S : Finset V) : Finite (PathTails adj dest k u S) :=
  Finite.of_injective (β := List.Vector V k)
    (fun p => ⟨p.val, p.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun l : List.Vector V k => l.val) h))

private def pathTailsSucc {V : Type} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (dest : V) (k : ℕ) (u : V) (S : Finset V) :
    PathTails adj dest (k + 1) u S ≃
      Σ v : S.filter (adj u), PathTails adj dest k v (S.erase v) where
  toFun := by
    rintro ⟨l, h⟩
    cases l with
    | nil => have hlen := h.1; simp at hlen
    | cons v l =>
      have hnodup := List.nodup_cons.1 h.2.1
      have hmem := h.2.2.1
      have hchain := List.isChain_cons_cons.1 h.2.2.2.1
      refine ⟨⟨v, mem_filter.2 ⟨hmem v (by simp), hchain.1⟩⟩,
        ⟨l, Nat.succ.inj h.1, hnodup.2, ?_, hchain.2, List.getLastD_cons.symm.trans h.2.2.2.2⟩⟩
      intro w hw
      refine mem_erase.2 ⟨?_, hmem w (List.mem_cons_of_mem _ hw)⟩
      change w ≠ v
      exact fun heq => hnodup.1 (heq ▸ hw)
  invFun p := ⟨p.1 :: p.2.val, by
    obtain ⟨hlen, hnodup, hmem, hchain, hend⟩ := p.2.property
    obtain ⟨hv, huv⟩ := mem_filter.1 p.1.property
    refine ⟨congrArg Nat.succ hlen, .cons (fun h => (notMem_erase _ _) (hmem _ h)) hnodup,
      ?_, List.isChain_cons_cons.2 ⟨huv, hchain⟩, List.getLastD_cons.trans hend⟩
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hv
    · exact mem_of_mem_erase (hmem w hw)⟩
  left_inv := by
    rintro ⟨l, hlen, hrest⟩
    cases l with
    | nil => simp at hlen
    | cons v l => rfl
  right_inv := by
    rintro ⟨⟨v, hv⟩, l, hl⟩
    rfl

private theorem card_pathTails {V : Type} [Finite V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (dest : V) (k : ℕ) (u : V) (S : Finset V) :
    Nat.card (PathTails adj dest k u S) = continuations adj dest k u S := by
  induction k generalizing u S with
  | zero =>
    have empty (p : PathTails adj dest 0 u S) : p.val = [] :=
      List.length_eq_zero_iff.mp p.property.1
    rw [continuations]
    by_cases h : u = dest
    · rw [if_pos h]
      let p : PathTails adj dest 0 u S := ⟨[], by simp [h]⟩
      exact Nat.card_eq_one_iff_exists.mpr ⟨p, fun q => Subtype.ext (empty q)⟩
    · rw [if_neg h]
      rw [Nat.card_eq_zero]
      refine Or.inl ⟨fun p => h ?_⟩
      have hend := p.property.2.2.2.2
      simpa only [empty p, List.getLastD_nil] using hend
  | succ k ih =>
    rw [Nat.card_congr (pathTailsSucc adj dest k u S), Nat.card_sigma, continuations]
    simp_rw [ih]
    exact sum_coe_sort (S.filter (adj u)) (fun v => continuations adj dest k v (S.erase v))

private def cornerPathsEquiv (n : ℕ) :
    CornerPaths n ≃ PathTails latticeAdj (Fin.last n, Fin.last n)
      ((n + 1) ^ 2 - 1) (0, 0) (univ.erase (0, 0)) where
  toFun p := ⟨p.val, by
    obtain ⟨hlen, hnodup, hchain, hend⟩ := p.property
    rw [List.nodup_cons] at hnodup
    exact ⟨hlen, hnodup.2, fun v hv => mem_erase.2
      ⟨fun h => hnodup.1 (h ▸ hv), mem_univ v⟩, hchain, List.getLastD_cons ▸ hend⟩⟩
  invFun p := ⟨p.val, by
    obtain ⟨hlen, hnodup, hmem, hchain, hend⟩ := p.property
    exact ⟨hlen, .cons (fun h => (notMem_erase _ _) (hmem _ h)) hnodup,
      hchain, List.getLastD_cons.trans hend⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OMA.S_mo_480706

theorem OMA.solution : type_of% @OMA.S_mo_480706.main := by
  intro n _
  let _ : DecidableRel (@latticeAdj (n + 1)) := fun u v => inferInstanceAs (Decidable (_ = 1))
  rw [Nat.card_congr (cornerPathsEquiv n)]
  exact card_pathTails _ _ _ _ _
