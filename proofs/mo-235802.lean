import OMAStatements.S_mo_235802

open OMA.S_mo_235802

theorem OMA.solution : type_of% @OMA.S_mo_235802.main := by
  have back : ∀ (g : ℂ → ℂ) (η : ℂ), (∀ z, g (z + η) = g z) → ∀ z, g (z - η) = g z := by
    intro g η h z
    have := h (z - η)
    rw [sub_add_cancel] at this
    exact this.symm
  have comm : ∀ (η η' : ℂ) (r s r' s' f : ℂ → ℂ),
      (∀ z, r (z + η') = r z) → (∀ z, s (z + η') = s z) →
      (∀ z, r' (z + η) = r' z) → (∀ z, s' (z + η) = s' z) →
      twoTerm η r s (twoTerm η' r' s' f) = twoTerm η' r' s' (twoTerm η r s f) := by
    intro η η' r s r' s' f hr hs hr' hs'
    funext z
    simp only [twoTerm]
    rw [hr z, hs z, hr' z, hs' z, back r η' hr z, back s η' hs z, back r' η hr' z,
      back s' η hs' z]
    rw [show z + η' + η = z + η + η' by ring, show z + η' - η = z - η + η' by ring,
      show z - η' + η = z + η - η' by ring, show z - η' - η = z - η - η' by ring]
    ring
  refine ⟨?_, ?_⟩
  · intro α β a b c d hα hbal z
    constructor
    · have e : ∀ x : ℂ, (z + α + x) / α = (z + x) / α + 1 := by
        intro x
        rw [← div_self hα]
        ring
      simp only [ellRatio]
      rw [e a, e b, e c, e d, jacobiTheta₂_add_left, jacobiTheta₂_add_left,
        jacobiTheta₂_add_left, jacobiTheta₂_add_left]
    · have e : ∀ x : ℂ, (z + β + x) / α = (z + x) / α + β / α := by
        intro x
        ring
      simp only [ellRatio]
      rw [e a, e b, e c, e d, jacobiTheta₂_add_left', jacobiTheta₂_add_left',
        jacobiTheta₂_add_left', jacobiTheta₂_add_left']
      have hw : (z + a) / α + (z + b) / α = (z + c) / α + (z + d) / α := by
        have h2 : (z + a) + (z + b) = (z + c) + (z + d) := by linear_combination hbal
        rw [← add_div, ← add_div, h2]
      have hm : Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + a) / α))) *
            Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + b) / α))) =
          Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + c) / α))) *
            Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + d) / α))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        linear_combination (-↑Real.pi * Complex.I * 2) * hw
      have hne : Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + c) / α))) *
          Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + d) / α))) ≠ 0 :=
        mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      revert hm hne
      generalize Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + a) / α))) = ea
      generalize Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + b) / α))) = eb
      generalize Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + c) / α))) = ec
      generalize Complex.exp (-↑Real.pi * Complex.I * (β / α + 2 * ((z + d) / α))) = ed
      intro hm hne
      rw [mul_mul_mul_comm ea _ eb _, mul_mul_mul_comm ec _ ed _, hm, mul_div_mul_left _ _ hne]
  · intro ω₁ ω₂ ω₃ r₁ s₁ r₂ s₂ r₃ s₃ h₁ h₁' h₂ h₂' h₃ h₃' f
    refine ⟨?_, ?_, ?_⟩
    · exact comm ω₁ ω₂ r₁ s₁ r₂ s₂ f (fun z => (h₁ z).1) (fun z => (h₁' z).1)
        (fun z => (h₂ z).1) (fun z => (h₂' z).1)
    · exact comm ω₁ ω₃ r₁ s₁ r₃ s₃ f (fun z => (h₁ z).2) (fun z => (h₁' z).2)
        (fun z => (h₃ z).1) (fun z => (h₃' z).1)
    · exact comm ω₂ ω₃ r₂ s₂ r₃ s₃ f (fun z => (h₂ z).2) (fun z => (h₂' z).2)
        (fun z => (h₃ z).2) (fun z => (h₃' z).2)
