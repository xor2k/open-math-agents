import OMAStatements.S_mo_161665

/-!
Source: https://mathoverflow.net/questions/161665
Credit: @Kay0k1

Stabilizer-level mechanism behind the finite-cover criterion for global quotient stacks (a stack is a global quotient iff it carries a vector bundle with faithful stabilizer actions, and pushing such a bundle forward along a finite flat cover keeps faithfulness): if a subgroup H of G acts faithfully and additively on a nontrivial abelian group V, then G acts faithfully on the induced module of H-equivariant functions G to V by right translation. Group-level statement only; the normalization map is not flat and the stack question itself is not settled here.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161665.main := by
  intro G _ H V _ _ _ _ g hg
  classical
  have key : ∀ w : V, (if hx : g ∈ H then (⟨g, hx⟩ : H) • w else 0) = w := by
    intro w
    let f : G → V := fun x => if hx : x ∈ H then (⟨x, hx⟩ : H) • w else 0
    have hf : ∀ (h : H) (x : G), f ((h : G) * x) = h • f x := by
      intro h x
      by_cases hx : x ∈ H
      · have hhx : (h : G) * x ∈ H := H.mul_mem h.2 hx
        simp only [f, dif_pos hx, dif_pos hhx]
        rw [← mul_smul]
        rfl
      · have hhx : (h : G) * x ∉ H := fun hh => hx ((H.mul_mem_cancel_left h.2).mp hh)
        simp only [f, dif_neg hx, dif_neg hhx, smul_zero]
    have h1 := hg f hf 1
    rw [one_mul] at h1
    have h2 : f 1 = w := by
      simp only [f, dif_pos H.one_mem]
      exact one_smul H w
    rw [h2] at h1
    exact h1
  by_cases hgH : g ∈ H
  · have hall : ∀ w : V, (⟨g, hgH⟩ : H) • w = w := by
      intro w
      have := key w
      rwa [dif_pos hgH] at this
    have h1 : (⟨g, hgH⟩ : H) = 1 :=
      FaithfulSMul.eq_of_smul_eq_smul (α := V) (fun w => by rw [hall w, one_smul])
    exact congrArg Subtype.val h1
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have := key v
    rw [dif_neg hgH] at this
    exact absurd this.symm hv
