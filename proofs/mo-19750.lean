import OMAStatements.S_mo_19750

open MeasureTheory OMA.S_mo_19750
open scoped ENNReal

-- adapted from `measurableSet_cylinder` in proofs/arxiv-2607.03584.lean
private theorem measurableSet_blockEvent {Ω S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S] {n : ℕ}
    (Y : ℕ → Ω → S) (hY : ∀ k, Measurable (Y k)) (s : ℕ) (v : Fin n → S) :
    MeasurableSet (blockEvent Y s v) := by
  simp only [blockEvent, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hY _) (measurableSet_singleton _)

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ _ _ _ μ _ Y π hY
  dsimp only
  have hBlock (s n : ℕ) (w : Fin n → T) :
      blockProb μ (fun k x => π (Y k x)) s w = liftedProb μ Y π s w := by
    let E (v : {v : Fin n → S // ∀ i, π (v i) = w i}) : Set Ω := blockEvent Y s v.val
    have hUnion : blockEvent (fun k x => π (Y k x)) s w = ⋃ v, E v := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · intro hx
        exact ⟨⟨fun i => Y (s + i.val) x, hx⟩, fun _ => rfl⟩
      · rintro ⟨v, hx⟩ i
        exact (congrArg π (hx i)).trans (v.property i)
    have hDisjoint : Pairwise (fun v v' => Disjoint (E v) (E v')) := by
      intro v v' hne
      apply Set.disjoint_left.mpr
      intro x hx hx'
      exact hne (Subtype.ext (funext fun i => (hx i).symm.trans (hx' i)))
    have hMeas v : MeasurableSet (E v) := measurableSet_blockEvent Y hY s v.val
    change μ (blockEvent (fun k x => π (Y k x)) s w) = ∑' v, μ (E v)
    rw [hUnion, measure_iUnion hDisjoint hMeas]
  refine ⟨hBlock, ?_⟩
  simp only [isMarkov, hBlock]
