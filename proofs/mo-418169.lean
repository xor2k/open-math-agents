import OMAStatements.S_mo_418169

open OMA.S_mo_418169

theorem OMA.solution : type_of% @OMA.S_mo_418169.main := by
  refine ⟨?_, ?_⟩
  · intro G X _ _ _ _ _ _ _ _
    have hs : IsLocalHomeomorph (fun a : G × X => a.2) := by
      refine IsLocalHomeomorph.mk _ (fun a => ?_)
      have hopen : IsOpen (({a.1} : Set G) ×ˢ (Set.univ : Set X)) :=
        (isOpen_discrete _).prod isOpen_univ
      refine ⟨{ toFun := fun b => b.2, invFun := fun x => (a.1, x),
                source := ({a.1} : Set G) ×ˢ Set.univ, target := Set.univ,
                map_source' := fun _ _ => trivial,
                map_target' := fun x _ => ⟨rfl, trivial⟩,
                left_inv' := ?_, right_inv' := fun _ _ => rfl,
                open_source := hopen, open_target := isOpen_univ,
                continuousOn_toFun := continuous_snd.continuousOn,
                continuousOn_invFun := (continuous_const.prodMk continuous_id).continuousOn },
              ⟨rfl, trivial⟩, fun _ _ => rfl⟩
      rintro ⟨g, x⟩ ⟨hg, -⟩
      have : g = a.1 := hg
      subst this; rfl
    have hshear : Continuous (fun a : G × X => (a.1, a.1 • a.2)) := by
      have : Continuous (fun a : G × X => a.1 • a.2) :=
        continuous_prod_of_discrete_left.2 (fun g => continuous_const_smul g)
      exact continuous_fst.prodMk this
    have hshear' : Continuous (fun a : G × X => (a.1, a.1⁻¹ • a.2)) := by
      have : Continuous (fun a : G × X => a.1⁻¹ • a.2) :=
        continuous_prod_of_discrete_left.2 (fun g => continuous_const_smul g⁻¹)
      exact continuous_fst.prodMk this
    let e : G × X ≃ₜ G × X :=
      { toFun := fun a => (a.1, a.1 • a.2)
        invFun := fun a => (a.1, a.1⁻¹ • a.2)
        left_inv := fun a => by simp
        right_inv := fun a => by simp
        continuous_toFun := hshear
        continuous_invFun := hshear' }
    have ht : IsLocalHomeomorph (fun a : G × X => a.1 • a.2) := by
      have := hs.comp e.isLocalHomeomorph
      exact this
    have hfin : ∀ z : X × X, {a : G × X | (a.2, a.1 • a.2) = z}.Finite := by
      intro z
      refine (Set.finite_range (fun g : G => (g, z.1))).subset ?_
      rintro ⟨g, x⟩ h
      exact ⟨g, by rw [← h]⟩
    refine ⟨hs, ht, ?_, hfin, fun x => inferInstance⟩
    have hc : Continuous (fun a : G × X => (a.2, a.1 • a.2)) :=
      continuous_snd.prodMk (continuous_snd.comp hshear)
    rw [isProperMap_iff_isClosedMap_and_compact_fibers]
    refine ⟨hc, ?_, fun z => (hfin z).isCompact⟩
    intro C hC
    have : (fun a : G × X => (a.2, a.1 • a.2)) '' C =
        ⋃ g : G, {z : X × X | z.2 = g • z.1 ∧ (g, z.1) ∈ C} := by
      ext z
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨g, x⟩, h, rfl⟩
        exact ⟨g, rfl, h⟩
      · rintro ⟨g, h1, h2⟩
        exact ⟨(g, z.1), h2, Prod.ext rfl h1.symm⟩
    rw [this]
    refine isClosed_iUnion_of_finite (fun g => ?_)
    exact (isClosed_eq continuous_snd (continuous_fst.const_smul g)).inter
      (hC.preimage (continuous_const.prodMk continuous_fst))
  · intro R X _ _ s t hs hp x y
    have hK : IsCompact {r : R | s r = x ∧ t r = y} := by
      have := hp.isCompact_preimage (isCompact_singleton (x := (x, y)))
      have h2 : (fun r => (s r, t r)) ⁻¹' {(x, y)} = {r : R | s r = x ∧ t r = y} := by
        ext r; simp [Prod.ext_iff]
      rwa [h2] at this
    refine hK.finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff']
    rintro r ⟨hr, hr'⟩
    obtain ⟨e, hre, he⟩ := hs r
    refine ⟨e.source, e.open_source, ?_⟩
    ext q
    constructor
    · rintro ⟨hq, hq1, -⟩
      have : e q = e r := by rw [← he]; rw [hq1, hr]
      exact e.injOn hq hre this
    · rintro rfl
      exact ⟨hre, hr, hr'⟩
