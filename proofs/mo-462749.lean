import OMAStatements.S_mo_462749

theorem OMA.solution : type_of% @OMA.S_mo_462749.main := by
  intro X _ A hA f hf
  obtain ⟨p, hp⟩ := hA
  let a₀ : A := ⟨p, hp⟩
  have : Nonempty A := ⟨a₀⟩
  let F (x : X) : ℝ := ⨅ a : A, dist x (a : X) - (-f a)
  have hdata (a b : A) : f a ≤ dist (a : X) (b : X) - (-f b) := by
    have h := (le_abs_self (f a - f b)).trans (hf a b)
    rw [Subtype.dist_eq] at h
    linarith
  have hbounded (x : X) : BddBelow (Set.range fun a : A => dist x (a : X) - (-f a)) := by
    refine ⟨f a₀ - dist (a₀ : X) x, ?_⟩
    rintro _ ⟨a, rfl⟩
    change f a₀ - dist (a₀ : X) x ≤ dist x (a : X) - (-f a)
    linarith [hdata a₀ a, dist_triangle (a₀ : X) x (a : X)]
  have hupper (x : X) (a : A) : F x ≤ dist x (a : X) - (-f a) :=
    ciInf_le (hbounded x) a
  refine ⟨F, fun _ => rfl, ?_, ?_, ?_⟩
  · intro a
    apply le_antisymm
    · simpa only [dist_self, zero_sub, neg_neg] using hupper (a : X) a
    · exact le_ciInf (hdata a)
  · have hstep (x y : X) : F x - F y ≤ dist x y := by
      have hlower : F x - dist x y ≤ F y := by
        apply le_ciInf
        intro a
        linarith [hupper x a, dist_triangle x y (a : X)]
      linarith
    intro x y
    have hreverse := hstep y x
    rw [dist_comm y x] at hreverse
    exact abs_le.mpr ⟨by linarith, hstep x y⟩
  · intro G hG hGlip x
    apply le_ciInf
    intro a
    have h := (le_abs_self (G x - G (a : X))).trans (hGlip x (a : X))
    rw [hG a] at h
    linarith
