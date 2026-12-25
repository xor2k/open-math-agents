import OMAStatements.S_mo_271129
import Mathlib

open OMA.S_mo_271129

theorem OMA.solution : type_of% @OMA.S_mo_271129.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X _ x₀ γ
    induction γ using Quotient.inductionOn with | h p =>
    refine ⟨Path.Homotopic.Quotient.mk p.symm, ?_, ?_⟩
    · exact @Quotient.sound _ (Path.Homotopic.setoid x₀ x₀) _ _ (Path.Homotopic.trans_symm p)
    · exact @Quotient.sound _ (Path.Homotopic.setoid x₀ x₀) _ _ (Path.Homotopic.symm_trans p)
  · intro M _ _ _ X _ x₀ φ hbij h1 hmul a
    let qinv : Path.Homotopic.Quotient x₀ x₀ → Path.Homotopic.Quotient x₀ x₀ :=
      Quotient.lift (fun p => Path.Homotopic.Quotient.mk p.symm)
        (fun p q h => @Quotient.sound _ (Path.Homotopic.setoid x₀ x₀) _ _ (by
          rcases h with ⟨H⟩
          refine ⟨{
            toFun := fun ts => H (ts.1, unitInterval.symm ts.2)
            continuous_toFun := H.continuous.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
            map_zero_left := fun s => H.map_zero_left (unitInterval.symm s)
            map_one_left := fun s => H.map_one_left (unitInterval.symm s)
            prop' := fun t s hs => by
              cases hs with
              | inl h0 => subst h0; simpa using H.prop' t 1 (Or.inr rfl)
              | inr h1 => subst h1; simpa using H.prop' t 0 (Or.inl rfl) }⟩))
    rcases hbij.2 (qinv (φ a)) with ⟨b, hb⟩
    refine ⟨b, ?_, ?_⟩
    · apply hbij.1
      rw [hmul, hb, h1]
      generalize φ a = γ
      induction γ using Quotient.inductionOn with | h p =>
      exact @Quotient.sound _ (Path.Homotopic.setoid x₀ x₀) _ _ (Path.Homotopic.trans_symm p)
    · apply hbij.1
      rw [hmul, hb, h1]
      generalize φ a = γ
      induction γ using Quotient.inductionOn with | h p =>
      exact @Quotient.sound _ (Path.Homotopic.setoid x₀ x₀) _ _ (Path.Homotopic.symm_trans p)
  · rintro ⟨X, _, x₀, φ, hbij, h1, hmul⟩
    have hinv : ∃ b : Multiplicative ℕ, Multiplicative.ofAdd 1 * b = 1 := by
      have hsub : ∃ δ : Path.Homotopic.Quotient x₀ x₀,
          (φ (Multiplicative.ofAdd 1)).trans δ = Path.Homotopic.Quotient.refl x₀ := by
        generalize φ (Multiplicative.ofAdd 1) = γ
        induction γ using Quotient.inductionOn with | h p =>
        exact ⟨Path.Homotopic.Quotient.mk p.symm,
          @Quotient.sound _ (Path.Homotopic.setoid x₀ x₀) _ _ (Path.Homotopic.trans_symm p)⟩
      rcases hsub with ⟨δ, hδ⟩
      rcases hbij.2 δ with ⟨b, hb⟩
      refine ⟨b, hbij.1 ?_⟩
      rw [hmul, hb, h1, hδ]
    rcases hinv with ⟨b, hb⟩
    have hnat : 1 + Multiplicative.toAdd b = 0 := congrArg Multiplicative.toAdd hb
    omega
  · intro M H₁ H₂ he hinter
    let e := H₁.one
    have h1l : ∀ x, H₁.mul e x = x := H₁.one_mul
    have h1r : ∀ x, H₁.mul x e = x := H₁.mul_one
    have h2l : ∀ x, H₂.mul e x = x := fun x => by dsimp only [e]; rw [he]; exact H₂.one_mul x
    have h2r : ∀ x, H₂.mul x e = x := fun x => by dsimp only [e]; rw [he]; exact H₂.mul_one x
    have heq : ∀ a b : M, H₁.mul a b = H₂.mul a b := fun a b => by
      have := hinter a e e b
      rw [h2r a, h2l b, h1r a, h1l b] at this
      exact this
    have hcomm : ∀ a b : M, H₁.mul a b = H₁.mul b a := fun a b => by
      have := hinter e a b e
      rw [h2l a, h2r b, h1l b, h1r a] at this
      exact this.trans (heq b a).symm
    refine ⟨heq, hcomm, ?_⟩
    intro a b c
    have h3 := hinter a b e c
    rw [h2l c, h1r a, ← heq] at h3
    rw [← heq] at h3
    exact h3
  · intro M _ hgl
    refine ⟨{
      inv := fun x => Classical.choose (hgl x)
      inv_mul_cancel := fun x => (Classical.choose_spec (hgl x)).2 }⟩
