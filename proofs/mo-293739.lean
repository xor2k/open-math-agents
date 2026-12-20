import OMAStatements.S_mo_293739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293739.main := by
  intro Λ Y D _ _ _ _ _ _ hΛ f hopen hsurj
  have hO := hopen hsurj
  have cov : IsCoveringMap (QuotientAddGroup.mk (s := Λ)) :=
    (Λ.isAddQuotientCoveringMap_of_comm hΛ).isCoveringMap
  obtain ⟨⟨x0, d0⟩⟩ : Nonempty ((ℂ ⧸ Λ) × D) := inferInstance
  obtain ⟨y0, -⟩ := hsurj (x0, d0)
  let h : C(Y, ℂ ⧸ Λ) := ⟨Prod.fst ∘ f, continuous_fst.comp f.continuous⟩
  obtain ⟨z0, hz0⟩ := QuotientAddGroup.mk_surjective (h y0)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := cov.existsUnique_continuousMap_lifts h y0 z0 hz0
  have hcont : Continuous (fun y => (g y).re) := Complex.continuous_re.comp g.continuous
  obtain ⟨y, -, hy⟩ := (isCompact_univ (X := Y)).exists_isMaxOn ⟨y0, trivial⟩ hcont.continuousOn
  obtain ⟨e, he, hep⟩ := cov.isLocalHomeomorph (g y)
  let U := g ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage g.continuous
  have hV : IsOpen ((QuotientAddGroup.mk (s := Λ)) '' (g '' U)) := by
    rw [Set.image_image]
    have : (fun u => ((g u : ℂ) : ℂ ⧸ Λ)) = Prod.fst ∘ f := by
      funext u; exact congr_fun hg u
    rw [this]; exact hO U hU
  have hgU : g '' U = e.source ∩ e ⁻¹' ((QuotientAddGroup.mk (s := Λ)) '' (g '' U)) := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨hu, ⟨g u, ⟨u, hu, rfl⟩, by rw [hep]⟩⟩
    · rintro ⟨hz, w, ⟨u, hu, rfl⟩, hw⟩
      refine ⟨u, hu, ?_⟩
      apply e.injOn hu hz
      rw [hep] at hw; exact hw
  have hopenU : IsOpen (g '' U) := by
    rw [hgU]; exact e.isOpen_inter_preimage hV
  have hmem : g y ∈ g '' U := ⟨y, he, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopenU (g y) hmem
  have : g y + (ε / 2 : ℝ) ∈ g '' U := hball (by
    rw [Metric.mem_ball, dist_eq_norm]; simp [abs_of_pos hε]; linarith)
  obtain ⟨u, -, hu⟩ := this
  have := hy (Set.mem_univ u)
  simp only [Set.mem_setOf_eq, hu, Complex.add_re, Complex.ofReal_re] at this
  linarith
