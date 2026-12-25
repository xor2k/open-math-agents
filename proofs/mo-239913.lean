import OMAStatements.S_mo_239913
import Mathlib

open OMA.S_mo_239913

theorem OMA.solution : type_of% @OMA.S_mo_239913.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ _ _ _ _ _
    have hcont : Continuous (actionMap G H) :=
      continuous_smul.prodMk continuous_snd
    have hclosed : IsClosedMap (actionMap G H) := by
      intro C hC
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨y, x⟩ hnot
      have hsub : ∀ g : G, ∃ (U : Set G) (V W : Set H),
          IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ g ∈ U ∧ x ∈ V ∧ y ∈ W ∧
          Disjoint (C ∩ (U ×ˢ V)) { p : G × H | p.1 • p.2 ∈ W } := by
        intro g
        by_cases hmem : (g, x) ∈ C
        · have hne : g • x ≠ y := fun heq => hnot ⟨(g, x), hmem, Prod.ext heq rfl⟩
          obtain ⟨W1, W2, hW1, hW2, hgx, hy, hdisj⟩ := t2_separation hne
          have hsmul_pre : (fun p : G × H => p.1 • p.2) ⁻¹' W1 ∈ nhds (g, x) :=
            (hW1.preimage continuous_smul).mem_nhds hgx
          rw [nhds_prod_eq, Filter.mem_prod_iff] at hsmul_pre
          obtain ⟨U0, hU0, V0, hV0, hUV⟩ := hsmul_pre
          obtain ⟨U, hUsub, hUo, hgU⟩ := mem_nhds_iff.mp hU0
          obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hV0
          refine ⟨U, V, W2, hUo, hVo, hW2, hgU, hxV, hy, ?_⟩
          rw [Set.disjoint_iff]
          rintro p ⟨⟨_, hpU, hpV⟩, hpW⟩
          have hpW1 : p.1 • p.2 ∈ W1 := hUV ⟨hUsub hpU, hVsub hpV⟩
          exact Set.disjoint_left.mp hdisj hpW1 hpW
        · have hCc : Cᶜ ∈ nhds (g, x) := hC.isOpen_compl.mem_nhds hmem
          rw [nhds_prod_eq, Filter.mem_prod_iff] at hCc
          obtain ⟨U0, hU0, V0, hV0, hUV⟩ := hCc
          obtain ⟨U, hUsub, hUo, hgU⟩ := mem_nhds_iff.mp hU0
          obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hV0
          refine ⟨U, V, Set.univ, hUo, hVo, isOpen_univ, hgU, hxV, trivial, ?_⟩
          rw [Set.disjoint_iff]
          rintro p ⟨⟨hpC, hpU, hpV⟩, _⟩
          exact hUV ⟨hUsub hpU, hVsub hpV⟩ hpC
      choose U V W hUo hVo hWo hgU hxV hyW hdisj using hsub
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun g _ =>
        Set.mem_iUnion.mpr ⟨g, hgU g⟩
      let V' : Set H := ⋂ g ∈ s, V g
      let W' : Set H := ⋂ g ∈ s, W g
      have hV'o : IsOpen V' := isOpen_biInter_finset fun g _ => hVo g
      have hW'o : IsOpen W' := isOpen_biInter_finset fun g _ => hWo g
      have hxV' : x ∈ V' := Set.mem_iInter₂.mpr fun g _ => hxV g
      have hyW' : y ∈ W' := Set.mem_iInter₂.mpr fun g _ => hyW g
      have hprod_nhds : W' ×ˢ V' ∈ nhds (y, x) := (hW'o.prod hV'o).mem_nhds ⟨hyW', hxV'⟩
      refine Filter.mem_of_superset hprod_nhds ?_
      rintro ⟨y', x'⟩ ⟨hy', hx'⟩ ⟨⟨g', x''⟩, hgC, heq⟩
      have hx_eq : x'' = x' := congrArg Prod.snd heq
      have hy_eq : g' • x'' = y' := congrArg Prod.fst heq
      rw [hx_eq] at hgC hy_eq
      have hgcov : g' ∈ ⋃ g ∈ s, U g := hs (Set.mem_univ g')
      obtain ⟨g, hgs, hgUg⟩ := Set.mem_iUnion₂.mp hgcov
      have hpV : x' ∈ V g := Set.mem_iInter₂.mp hx' g hgs
      have hpW : g' • x' ∈ W g := by
        rw [hy_eq]
        exact Set.mem_iInter₂.mp hy' g hgs
      exact Set.disjoint_left.mp (hdisj g) ⟨hgC, hgUg, hpV⟩ hpW
    have hfib : ∀ q : H × H, IsCompact (actionMap G H ⁻¹' {q}) := by
      intro q
      have hcl : IsClosed (actionMap G H ⁻¹' {q}) := isClosed_singleton.preimage hcont
      have hsub_eq : actionMap G H ⁻¹' {q} ⊆ Set.univ ×ˢ {q.2} := by
        intro p hp
        exact ⟨trivial, congrArg Prod.snd hp⟩
      exact (isCompact_univ.prod isCompact_singleton).of_isClosed_subset hcl hsub_eq
    have hstab : ∀ x : H, IsCompact (MulAction.stabilizer G x : Set G) := by
      intro x
      have hcl : IsClosed (MulAction.stabilizer G x : Set G) := by
        change IsClosed { g : G | g • x = x }
        exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
      exact hcl.isCompact
    exact ⟨hcont, hclosed, hfib, hstab⟩
  · intro G H _ _ _ ⟨x⟩ hnc
    refine ⟨x, fun hcomp => hnc ?_⟩
    refine ⟨?_⟩
    have himg : Prod.fst '' ((fun p : G × H => (p.2, p.2)) ⁻¹' {(x, x)}) = (Set.univ : Set G) := by
      ext g
      simp
    rw [← himg]
    exact hcomp.image continuous_fst
  · constructor
    · intro x hx u hu
      apply Units.ext
      have h1 : (u : ℝ) * x = 1 * x := by simpa using hu
      exact mul_right_cancel₀ hx h1
    · intro hclosed
      let C : Set (ℝˣ × ℝ) := { p | (p.1 : ℝ) * p.2 = 1 }
      have hC : IsClosed C :=
        isClosed_eq ((Units.continuous_val.comp continuous_fst).mul continuous_snd) continuous_const
      have himg : IsClosed ((fun p : ℝˣ × ℝ => ((p.1 : ℝ) * p.2, p.2)) '' C) := hclosed C hC
      have hnot : ((1 : ℝ), (0 : ℝ)) ∉ (fun p : ℝˣ × ℝ => ((p.1 : ℝ) * p.2, p.2)) '' C := by
        rintro ⟨⟨u, x⟩, _, heq⟩
        have hx0 : x = 0 := congrArg Prod.snd heq
        have h10 : (u : ℝ) * x = 1 := congrArg Prod.fst heq
        rw [hx0, mul_zero] at h10
        norm_num at h10
      have hopen : IsOpen (((fun p : ℝˣ × ℝ => ((p.1 : ℝ) * p.2, p.2)) '' C)ᶜ) := himg.isOpen_compl
      have hnhds := hopen.mem_nhds hnot
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨U, hU, V, hV, hUV⟩ := hnhds
      have h1U : (1 : ℝ) ∈ U := mem_of_mem_nhds hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
      have hxV : ε / 2 ∈ V := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith)
      have hxne : ε / 2 ≠ 0 := by linarith
      let u : ℝˣ := Units.mk0 (ε / 2)⁻¹ (inv_ne_zero hxne)
      have hmem : (u, ε / 2) ∈ C := by
        change (ε / 2)⁻¹ * (ε / 2) = 1
        exact inv_mul_cancel₀ hxne
      have him : ((1 : ℝ), ε / 2) ∈ (fun p : ℝˣ × ℝ => ((p.1 : ℝ) * p.2, p.2)) '' C :=
        ⟨(u, ε / 2), hmem, Prod.ext (inv_mul_cancel₀ hxne) rfl⟩
      exact hUV ⟨h1U, hxV⟩ him
