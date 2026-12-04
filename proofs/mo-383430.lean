import OMAStatements.S_mo_383430

open OMA.S_mo_383430

theorem OMA.solution : type_of% @OMA.S_mo_383430.main := by
  intro L T _ _ _ _ A hf
  have hc (u : L) : u ∈ compactStab A ↔ A.D u = 0 := by
    rfl
  have hh (p : L × L) : p ∈ holomorphicStab A ↔ A.D p.1 + A.J (A.D p.2) = 0 := by
    simp [holomorphicStab]
  have hJ (p : L × L) (h : A.D p.1 + A.J (A.D p.2) = 0) :
      A.J (A.D p.1) = A.D p.2 := by
    have h' := congrArg (fun a : T => A.J a) h
    change A.J (A.D p.1 + A.J (A.D p.2)) = A.J 0 at h'
    rw [map_add, A.complex, map_zero] at h'
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h')
  constructor
  · intro p
    simp only [hc, hh]
    constructor
    · rintro ⟨h₁, h₂⟩
      simp [h₁, h₂]
    · rintro ⟨h₁, h₂⟩
      change A.D p.1 + A.J (A.D (-p.2)) = 0 at h₂
      simp only [map_neg] at h₂
      have hd : (2 : ℝ) • A.D p.1 = 0 := by
        rw [two_smul]
        calc
          _ = (A.D p.1 + A.J (A.D p.2)) +
              (A.D p.1 + -A.J (A.D p.2)) := by abel
          _ = 0 := by rw [h₁, h₂, add_zero]
      have hu : A.D p.1 = 0 := (smul_eq_zero.mp hd).resolve_left (by norm_num)
      exact ⟨hu, by simpa [hu] using (hJ p h₁).symm⟩
  · intro b₀ b₁ hpos hdef hStokes
    have had (u : L) : A.D ⁅A.f, u⁆ = A.act A.f (A.D u) := by
      rw [A.leibniz, hf, map_zero, sub_zero]
    have henergy (p : L × L) (hp : A.D p.1 + A.J (A.D p.2) = 0) :
        b₀ p.1 (-⁅A.f, p.2⁆) + b₀ p.2 ⁅A.f, p.1⁆ =
          b₁ (A.D p.1) (A.D p.1) + b₁ (A.D p.2) (A.D p.2) := by
      have hv : A.J (A.D p.2) = -A.D p.1 := by
        calc
          _ = (A.D p.1 + A.J (A.D p.2)) - A.D p.1 := by abel
          _ = _ := by rw [hp, zero_sub]
      have h₁ : b₀ p.1 (-⁅A.f, p.2⁆) = b₁ (A.D p.1) (A.D p.1) := by
        have h := hStokes p.1 (A.D p.2)
        rw [hv, map_neg, A.curvature] at h
        rw [map_neg, ← h, neg_neg]
      have h₂ : b₀ p.2 ⁅A.f, p.1⁆ = b₁ (A.D p.2) (A.D p.2) := by
        have h := hStokes p.2 (A.D p.1)
        rw [hJ p hp, A.curvature] at h
        exact h.symm
      rw [h₁, h₂]
    constructor
    · intro p
      simp only [hc, hh]
      constructor
      · rintro ⟨hu, hv⟩
        refine ⟨by simp [hu, hv], ?_, ?_⟩
        · rw [← A.curvature, hu, map_zero]
        · rw [← A.curvature, hv, map_zero]
      · rintro ⟨hp, hu, hv⟩
        have he := henergy p hp
        rw [hu, hv, neg_zero, (b₀ p.1).map_zero, (b₀ p.2).map_zero, add_zero] at he
        have hz : b₁ (A.D p.1) (A.D p.1) = 0 := by
          linarith [hpos (A.D p.1), hpos (A.D p.2)]
        have hDu := hdef _ hz
        exact ⟨hDu, by simpa [hDu] using (hJ p hp).symm⟩
    · intro p hp
      have hp' := (hh p).mp hp
      refine ⟨(hh _).mpr ?_, henergy p hp'⟩
      change A.D (-⁅A.f, p.2⁆) + A.J (A.D ⁅A.f, p.1⁆) = 0
      rw [map_neg, had, had, ← A.equivariant, hJ p hp', neg_add_cancel]
