import OMAStatements.S_mo_261908

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped Topology

namespace OMA.Mo261908

private abbrev diagram : WidePushoutShape ℕ ⥤ SSet.{0} :=
  WidePushoutShape.wideSpan Δ[0] (fun _ => Δ[1]) (fun _ => SSet.stdSimplex.δ 1)

private lemma endpoint :
    SSet.toTop.{0}.map (SSet.stdSimplex.δ (n := 0) 1) ≫
      SSet.stdSimplex.toTopObjIsoI.hom = TopCat.const 0 := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, ← SSet.stdSimplex.toSSetObjI,
    SSet.stdSimplex.δ_one_toSSetObjI, sSetTopAdj_homEquiv_stdSimplex_zero]
  rfl

private lemma not_weaklyLocallyCompact :
    ¬ WeaklyLocallyCompactSpace (SSet.toTop.obj (colimit diagram)) := by
  classical
  let c := SSet.toTop.mapCocone (colimit.cocone diagram)
  let hc : IsColimit c := isColimitOfPreserves SSet.toTop (colimit.isColimit diagram)
  let e := SSet.stdSimplex.toTopObjIsoI.{0}
  let base : SSet.toTop.obj (Δ[0] : SSet.{0}) ⟶ c.pt := c.ι.app none
  let leg (n : ℕ) : SSet.toTop.obj (Δ[1] : SSet.{0}) ⟶ c.pt := c.ι.app (some n)
  let v : c.pt := base default
  let edge (n : ℕ) : TopCat.I ⟶ c.pt := e.inv ≫ leg n
  have hleg (n : ℕ) : e.hom ≫ edge n = leg n := by
    simp [edge]
  have hedge (n : ℕ) : edge n 0 = v := by
    have h := c.w (WidePushoutShape.Hom.init n)
    change SSet.toTop.map (SSet.stdSimplex.δ 1) ≫ leg n = base at h
    rw [← hleg, ← Category.assoc, endpoint] at h
    simpa [v] using ConcreteCategory.congr_hom h default
  intro h
  obtain ⟨U, hUcompact, hU⟩ := h.exists_compact_mem_nhds v
  have : Filter.NeBot (𝓝[≠] (0 : TopCat.I.{0})) := by
    change Filter.NeBot (𝓝[≠] (TopCat.I.homeomorph.symm (0 : unitInterval)))
    rw [← Homeomorph.map_punctured_nhds_eq]
    infer_instance
  have near (n : ℕ) : ∃ t : TopCat.I, t ≠ 0 ∧ edge n t ∈ U := by
    have hn : edge n ⁻¹' U ∈ 𝓝 (0 : TopCat.I) :=
      (edge n).hom.continuous.continuousAt.preimage_mem_nhds (by simpa only [hedge] using hU)
    have hpunctured : edge n ⁻¹' U ∩ ({0} : Set TopCat.I)ᶜ ∈ 𝓝[≠] (0 : TopCat.I) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin
    obtain ⟨t, ht, hne⟩ := Filter.nonempty_of_mem hpunctured
    exact ⟨t, hne, ht⟩
  choose t ht hmem using near
  -- The retraction onto one interval collapses all the other intervals to zero.
  have retract (k : ℕ) :
      ∃ p : c.pt ⟶ TopCat.I, ∀ n x, p (edge n x) = if n = k then x else 0 := by
    let g (n : ℕ) : TopCat.I ⟶ TopCat.I :=
      if n = k then 𝟙 _ else TopCat.const 0
    let s : Cocone (diagram ⋙ SSet.toTop) :=
      WidePushoutShape.mkCocone (TopCat.const 0) (fun n => e.hom ≫ g n) (by
        intro n
        change SSet.toTop.map (SSet.stdSimplex.δ 1) ≫ (e.hom ≫ g n) = TopCat.const 0
        rw [← Category.assoc, endpoint]
        ext z
        by_cases hn : n = k <;> simp [g, hn])
    refine ⟨hc.desc s, ?_⟩
    intro n x
    have he := ConcreteCategory.congr_hom (hc.fac s (some n)) (e.inv x)
    change (hc.desc s) (edge n x) = g n (e.hom (e.inv x)) at he
    have hinv : e.hom (e.inv x) = x := ConcreteCategory.congr_hom e.inv_hom_id x
    calc
      _ = g n (e.hom (e.inv x)) := he
      _ = _ := by
        rw [hinv]
        by_cases hn : n = k <;> simp [g, hn]
  choose p hp using retract
  let point (n : ℕ) : c.pt := edge n (t n)
  have on_edge {n m : ℕ} {x : TopCat.I} (heq : edge n x = point m) :
      n = m ∧ x = t m := by
    have he := congrArg (fun y => p m y) heq
    change p m (edge n x) = p m (edge m (t m)) at he
    rw [hp, hp, if_pos rfl] at he
    split_ifs at he with hnm
    · exact ⟨hnm, he⟩
    · exact (ht m he.symm).elim
  -- Every subset of the chosen points pulls back to at most one point of each interval.
  have closed_subsets (A : Set c.pt) (hA : A ⊆ Set.range point) : IsClosed A := by
    apply (TopCat.isClosed_iff_of_isColimit c hc A).mpr
    rintro (_ | n)
    · change IsClosed (base ⁻¹' A)
      exact Set.Subsingleton.isClosed (fun _ _ _ _ => Subsingleton.elim _ _)
    · change IsClosed (leg n ⁻¹' A)
      have : T1Space (SSet.toTop.obj (Δ[1] : SSet.{0})) :=
        ((TopCat.homeoOfIso e).trans TopCat.I.homeomorph).isEmbedding.t1Space
      apply Set.Subsingleton.isClosed
      rw [← hleg]
      intro x hx y hy
      obtain ⟨a, ha⟩ := hA hx
      obtain ⟨b, hb⟩ := hA hy
      obtain ⟨rfl, hxa⟩ := on_edge ha.symm
      obtain ⟨rfl, hyb⟩ := on_edge hb.symm
      exact (TopCat.homeoOfIso e).injective (hxa.trans hyb.symm)
  have hdiscrete : IsDiscrete (Set.range point) :=
    isDiscrete_iff_forall_mem_exists_isClosed.mpr fun A hA =>
      ⟨A, closed_subsets A hA, Set.inter_eq_left.mpr hA⟩
  have hcompact : IsCompact (Set.range point) :=
    hUcompact.of_isClosed_subset (closed_subsets _ (Set.Subset.refl _))
      (Set.range_subset_iff.mpr hmem)
  have hinj : Function.Injective point := fun _ _ he => (on_edge he).1
  exact (Set.infinite_range_of_injective hinj) (hcompact.finite hdiscrete)

end OMA.Mo261908

theorem OMA.solution : type_of% @OMA.S_mo_261908.main := by
  refine ⟨colimit OMA.Mo261908.diagram, ?_, OMA.Mo261908.not_weaklyLocallyCompact⟩
  intro h
  exact OMA.Mo261908.not_weaklyLocallyCompact inferInstance
