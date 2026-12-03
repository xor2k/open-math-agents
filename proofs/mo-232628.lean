import OMAStatements.S_mo_232628

open OMA.S_mo_232628

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X instX f h hb s t θ hθ hθ₁
  change (1 - θ) * dual f h s + θ * dual f h t ≤
    sInf (Set.range (fun x : X => f x + ((1 - θ) * s + θ * t) * h x))
  refine le_csInf ?_ ?_
  · obtain ⟨x⟩ := instX
    exact ⟨f x + ((1 - θ) * s + θ * t) * h x, ⟨x, rfl⟩⟩
  · intro y hy
    change ∃ x : X, f x + ((1 - θ) * s + θ * t) * h x = y at hy
    obtain ⟨x, rfl⟩ := hy
    have hdual (u : ℝ) : dual f h u ≤ f x + u * h x := by
      unfold dual
      apply csInf_le (hb u)
      exact ⟨x, rfl⟩
    calc
      (1 - θ) * dual f h s + θ * dual f h t
          ≤ (1 - θ) * (f x + s * h x) + θ * (f x + t * h x) :=
            add_le_add (mul_le_mul_of_nonneg_left (hdual s) (sub_nonneg.mpr hθ₁))
              (mul_le_mul_of_nonneg_left (hdual t) hθ)
      _ = f x + ((1 - θ) * s + θ * t) * h x := by ring
