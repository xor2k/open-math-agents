import OMAStatements.S_mo_200132

open OMA.S_mo_200132

theorem OMA.solution : type_of% @OMA.S_mo_200132.main := by
  classical
  intro S H instSF instHG instHF instAct instST instSD instHT instHD hreg π hπ φ heq hS0
  have nonemptyLimit : Nonempty (Sinf π) := by
    let s : ∀ r, S r := Nat.rec (Classical.choice hS0)
      (fun r x => Classical.choose (hπ r x))
    exact ⟨⟨s, fun r => Classical.choose_spec (hπ r (s r))⟩⟩
  have regularLimit :
      ∀ s t : Sinf π, ∃! h : Hinf φ, smulInf π φ heq h s = t := by
    intro s t
    let h : ∀ r, H r := fun r => Classical.choose (hreg r (s.1 r) (t.1 r))
    have hh (r : ℕ) : h r • s.1 r = t.1 r :=
      (Classical.choose_spec (hreg r (s.1 r) (t.1 r))).1
    have hu (r : ℕ) (g : H r) (hg : g • s.1 r = t.1 r) : g = h r :=
      (Classical.choose_spec (hreg r (s.1 r) (t.1 r))).2 g hg
    have compatible : ∀ r, φ r (h (r+1)) = h r := by
      intro r
      apply hu
      rw [← s.2 r, ← heq, hh, t.2 r]
    refine ⟨⟨h, compatible⟩, ?_, ?_⟩
    · exact Subtype.ext (funext hh)
    · intro g hg
      apply Subtype.ext
      funext r
      apply hu
      exact congrArg (fun z : Sinf π => z.1 r) hg
  have closedLimit : IsClosed {s : ∀ r, S r | ∀ r, π r (s (r+1)) = s r} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro r
    exact isClosed_eq ((continuous_of_discreteTopology (f := π r)).comp (continuous_apply (r+1)))
      (continuous_apply r)
  refine ⟨nonemptyLimit, regularLimit, isCompact_iff_compactSpace.mp closedLimit.isCompact,
    inferInstance, inferInstance, ?_⟩
  apply Continuous.subtype_mk
  apply continuous_pi
  intro r
  change Continuous (fun p : Hinf φ × Sinf π => p.1.1 r • p.2.1 r)
  exact (continuous_of_discreteTopology (f := fun q : H r × S r => q.1 • q.2)).comp
    ((((continuous_apply r).comp continuous_subtype_val).comp continuous_fst).prodMk
      (((continuous_apply r).comp continuous_subtype_val).comp continuous_snd))
