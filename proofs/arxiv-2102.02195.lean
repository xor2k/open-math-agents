import OMAStatements.S_arxiv_2102_02195

open Set Function
open scoped Manifold ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_02195.main := by
  intro E M _ _ _ _ _ _ g hg hd m _
  let R : Set M := {x | IsLocalDiffeomorphAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω g x}
  have hR : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨φ, hx, hφ⟩
    exact Filter.mem_of_superset (φ.open_source.mem_nhds hx) fun y hy ↦ ⟨φ, hy, hφ⟩
  have hpreimage (V : Set M) (hV : Dense V) : Dense (R ∩ g ⁻¹' V) := by
    apply dense_iff_inter_open.mpr
    intro W hW hWne
    obtain ⟨x, ⟨φ, hx, hφ⟩, hxW⟩ := hd.exists_mem_open hW hWne
    have hopen : IsOpen (φ '' (W ∩ φ.source)) :=
      φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hW.inter φ.open_source) inter_subset_right
    have hne : (φ '' (W ∩ φ.source)).Nonempty := ⟨φ x, x, ⟨hxW, hx⟩, rfl⟩
    obtain ⟨_, hy, z, hz, rfl⟩ := hV.exists_mem_open hopen hne
    refine ⟨z, hz.1, ⟨φ, hz.2, hφ⟩, ?_⟩
    show g z ∈ V
    rwa [hφ hz.2]
  have hiter (n : ℕ) : ∃ V : Set M, IsOpen V ∧ Dense V ∧
      ∀ x ∈ V, IsLocalDiffeomorphAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω (g^[n]) x := by
    induction n with
    | zero =>
      exact ⟨univ, isOpen_univ, dense_univ, fun x _ ↦
        (Diffeomorph.refl (𝓘(ℂ, E)) M ω).isLocalDiffeomorph x⟩
    | succ n ih =>
      obtain ⟨V, hVo, hVd, hV⟩ := ih
      refine ⟨R ∩ g ⁻¹' V, hR.inter (hVo.preimage hg.continuous), hpreimage V hVd, ?_⟩
      intro x hx
      have hxg : IsLocalDiffeomorphAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω g x := hx.1
      rw [iterate_succ]
      exact hxg.comp (K := 𝓘(ℂ, E)) (P := M) (hV (g x) hx.2)
  obtain ⟨V, hVo, hVd, hV⟩ := hiter m
  exact ⟨V, hVo, hVd, fun x hx ↦ ((hV x hx).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
