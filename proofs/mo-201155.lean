import OMAStatements.S_mo_201155

open OMA.S_mo_201155

theorem OMA.solution : type_of% @OMA.S_mo_201155.main := by
  have cont : Continuous (fun q : (ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) => levi q.1 q.2) := by
    unfold levi
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have neg : ∀ (F : ℂ × ℂ → (Fin 2 → Fin 2 → ℂ) → ℝ),
      Continuous (fun q : (ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) => F q.1 q.2) →
      ∀ g H, F g H < 0 → ∃ δ > 0, ∀ g' H', dist g' g < δ → dist H' H < δ → F g' H' < 0 := by
    intro F hF g H h
    have hU : IsOpen {q : (ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) | F q.1 q.2 < 0} :=
      isOpen_lt hF continuous_const
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU (g, H) h
    refine ⟨δ, hδ, fun g' H' h1 h2 => ?_⟩
    have : (g', H') ∈ Metric.ball (g, H) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt h1 h2
    exact hsub this
  have pos : ∀ (F : ℂ × ℂ → (Fin 2 → Fin 2 → ℂ) → ℝ),
      Continuous (fun q : (ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) => F q.1 q.2) →
      ∀ (K : Type) [TopologicalSpace K] [CompactSpace K]
      (g : K → ℂ × ℂ) (H : K → Fin 2 → Fin 2 → ℂ), Continuous g → Continuous H →
      (∀ x, 0 < F (g x) (H x)) →
      ∃ δ > 0, ∀ (g' : K → ℂ × ℂ) (H' : K → Fin 2 → Fin 2 → ℂ),
        (∀ x, dist (g' x) (g x) < δ) → (∀ x, dist (H' x) (H x) < δ) →
        ∀ x, 0 < F (g' x) (H' x) := by
    intro F hF K _ _ g H hg hH hpos
    have hU : IsOpen {q : (ℂ × ℂ) × (Fin 2 → Fin 2 → ℂ) | 0 < F q.1 q.2} :=
      isOpen_lt continuous_const hF
    have hK : IsCompact (Set.range fun x => (g x, H x)) := isCompact_range (hg.prodMk hH)
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU
      (by rintro _ ⟨x, rfl⟩; exact hpos x)
    refine ⟨δ, hδ, fun g' H' h1 h2 x => ?_⟩
    have : (g' x, H' x) ∈ Metric.thickening δ (Set.range fun x => (g x, H x)) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨_, ⟨x, rfl⟩, ?_⟩
      rw [Prod.dist_eq]
      exact max_lt (h1 x) (h2 x)
    exact hsub this
  refine ⟨?_, ?_, ?_⟩
  · exact pos levi cont
  · intro g H h
    have key := neg levi cont g H h
    exact key
  · intro z w h
    rw [Complex.normSq_apply, Complex.normSq_apply] at h
    constructor
    · simp [levi, Fin.sum_univ_two]
      linear_combination h
    · simp [levi, Fin.sum_univ_two]
      linear_combination -h
