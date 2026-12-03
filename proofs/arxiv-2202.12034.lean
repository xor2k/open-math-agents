import OMAStatements.S_arxiv_2202_12034
open OMA.S_arxiv_2202_12034

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034.main := by
  intro n A _ x
  dsimp only
  constructor
  · rintro ⟨a, ha, b, hb, hab, h⟩
    refine ⟨{c ∈ LatticeHull A | ∀ d ∈ LatticeHull A, dotProduct c x ≤ dotProduct d x}, ?_, ?_, ?_⟩
    · unfold IsExposed
      intro _
      let l : Point n →ₗ[ℝ] ℝ :=
        { toFun := fun c => dotProduct c x
          map_add' := by
            intro u v
            simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := by
            intro r u
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum, mul_assoc] }
      refine ⟨-l.toContinuousLinearMap, ?_⟩
      ext c
      change (c ∈ LatticeHull A ∧ ∀ d ∈ LatticeHull A, dotProduct c x ≤ dotProduct d x) ↔
        (c ∈ LatticeHull A ∧ ∀ d ∈ LatticeHull A, -dotProduct d x ≤ -dotProduct c x)
      simp only [neg_le_neg_iff]
    · intro hs
      exact hab (hs ⟨ha, fun c hc => (h c hc).1⟩ ⟨hb, fun c hc => (h c hc).2⟩)
    · intro c hc d hd
      exact hc.2 d hd
  · rintro ⟨F, hF, hs, hx⟩
    unfold Set.Subsingleton at hs
    push Not at hs
    obtain ⟨a, ha, b, hb, hab⟩ := hs
    have hsub : F ⊆ LatticeHull A := by
      obtain ⟨l, hl⟩ := hF ⟨a, ha⟩
      rw [hl]
      exact fun _ hc => hc.1
    exact ⟨a, hsub ha, b, hsub hb, hab, fun c hc => ⟨hx a ha c hc, hx b hb c hc⟩⟩
