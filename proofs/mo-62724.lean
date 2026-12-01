import OMAStatements.S_mo_62724

open Polynomial
open scoped Topology

namespace OMA.S_mo_62724

variable {L : Type*} [Field L] (H : Subgroup (L ≃+* L))

private abbrev K := FixedPoints.subfield H L

-- adapted from `not_lc` in mo-333947.lean
private theorem finite_orbit (hH : PointwiseCompact L H) (x : L) :
    (MulAction.orbit H x).Finite := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  change IsCompact (Set.range fun g : H => (g.val : L → L)) at hH
  change (Set.range fun g : H => g.val x).Finite
  rw [Set.range_comp' (fun f : L → L => f x) (fun g : H => (g.val : L → L))]
  exact (hH.image (continuous_apply x)).finite_of_discrete

/-- The product over a finite orbit descends to the fixed field. -/
private theorem exists_orbit_polynomial (x : L) (hx : (MulAction.orbit H x).Finite) :
    ∃ p : (K H)[X], p.Monic ∧
      (p.map (algebraMap (K H) L)).Separable ∧
      (p.map (algebraMap (K H) L)).Splits ∧
      ∀ y : L, (p.map (algebraMap (K H) L)).eval y = 0 ↔ y ∈ MulAction.orbit H x := by
  classical
  let O := MulAction.orbit H x
  let : Fintype O := hx.fintype
  let q : L[X] := ∏ z : O, (X - C (z : L))
  have hq (g : H) : g • q = q := by
    dsimp only [q]
    rw [Finset.smul_prod']
    exact Fintype.prod_bijective (g • ·) (MulAction.bijective g) _ _ fun z => by
      rw [smul_sub, Polynomial.smul_X, Polynomial.smul_C, MulAction.orbit.coe_smul]
  have hcoeff : (↑q.coeffs : Set L) ⊆ ((K H).toSubring : Set L) := by
    intro a ha g
    obtain ⟨n, _, hn⟩ := Polynomial.mem_coeffs_iff.mp ha
    rw [hn, ← Polynomial.coeff_smul, hq]
  have hmap : (q.toSubring (K H).toSubring hcoeff).map (algebraMap (K H) L) = q :=
    Polynomial.map_toSubring _ _ _
  refine ⟨q.toSubring (K H).toSubring hcoeff, ?_, ?_⟩
  · exact (Polynomial.monic_toSubring _ _ _).2 (monic_prod_X_sub_C _ _)
  rw [hmap]
  refine ⟨separable_prod_X_sub_C_iff.2 Subtype.val_injective,
    Splits.prod fun _ _ => Splits.X_sub_C _, ?_⟩
  intro y
  change (∏ z : O, (X - C (z : L))).eval y = 0 ↔ y ∈ O
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private theorem galois_of_finite_orbits (hfinite : ∀ x : L, (MulAction.orbit H x).Finite) :
    IsGalois (K H) L := by
  have properties (x : L) : IsIntegral (K H) x ∧ IsSeparable (K H) x ∧
      ((minpoly (K H) x).map (algebraMap (K H) L)).Splits := by
    obtain ⟨p, hmonic, hsep, hsplits, hroots⟩ := exists_orbit_polynomial H x (hfinite x)
    have hroot : aeval x p = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (hroots x).2 (MulAction.mem_orbit_self x)
    have hdvd := minpoly.dvd (K H) x hroot
    exact ⟨⟨p, hmonic, hroot⟩,
      (separable_map (algebraMap (K H) L)).1 (hsep.of_dvd (Polynomial.map_dvd _ hdvd)),
      hsplits.of_dvd (hmonic.map _).ne_zero (Polynomial.map_dvd _ hdvd)⟩
  exact isGalois_iff.mpr
    ⟨⟨fun x => (properties x).2.1⟩, normal_iff.mpr fun x =>
      ⟨(properties x).1, (properties x).2.2⟩⟩

/-- A primitive element allows one group element to realize the entire finite restriction. -/
private theorem exists_agree_on_finset [IsGalois (K H) L]
    (hfinite : ∀ x : L, (MulAction.orbit H x).Finite) (g : L ≃ₐ[(K H)] L) (s : Finset L) :
    ∃ h : H, ∀ x ∈ s, h.val x = g x := by
  let E := IntermediateField.adjoin (K H) (s : Set L)
  let : FiniteDimensional (K H) E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => IsGalois.integral (K H) x)
  obtain ⟨a, ha⟩ := Field.exists_primitive_element (K H) E
  have hgen : E = IntermediateField.adjoin (K H) ({(a : L)} : Set L) := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      (congrArg (IntermediateField.lift (F := E)) ha).symm
  obtain ⟨p, _, _, _, hroots⟩ := exists_orbit_polynomial H (a : L) (hfinite a)
  have haeval : aeval (a : L) p = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (hroots a).2 (MulAction.mem_orbit_self (a : L))
  have hgaeval : aeval (g (a : L)) p = 0 := by
    rw [aeval_algHom_apply, haeval, map_zero]
  rw [aeval_def, eval₂_eq_eval_map] at hgaeval
  obtain ⟨h, hh⟩ := (hroots (g a)).1 hgaeval
  let hAlg : L →ₐ[(K H)] L :=
    { h.val.toRingHom with
      commutes' := fun x => x.property h }
  have heq : hAlg.comp E.val = g.toAlgHom.comp E.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin (K H) hgen
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact hh
  refine ⟨h, fun x hx => ?_⟩
  exact DFunLike.congr_fun heq ⟨x, IntermediateField.subset_adjoin (K H) _ hx⟩

private theorem mem_of_pointwiseCompact [IsGalois (K H) L] (hH : PointwiseCompact L H)
    (hfinite : ∀ x : L, (MulAction.orbit H x).Finite) (g : L ≃ₐ[(K H)] L) :
    g.toRingEquiv ∈ H := by
  classical
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  let S := Set.range fun h : H => (h.val : L → L)
  have hclosed : IsClosed S := (show IsCompact S from hH).isClosed
  have hg : (g : L → L) ∈ closure S := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨s, V, hV, hsV⟩ := hU
    obtain ⟨h, hh⟩ := exists_agree_on_finset H hfinite g s
    refine ⟨(h.val : L → L), hsV ?_, ⟨h, rfl⟩⟩
    intro x hx
    change h.val x ∈ V x
    rw [hh x hx]
    exact mem_of_mem_nhds (hV x)
  rw [hclosed.closure_eq] at hg
  obtain ⟨h, hh⟩ := hg
  have heq : h.val = g.toRingEquiv := RingEquiv.ext fun x => congrFun hh x
  exact heq ▸ h.property

end OMA.S_mo_62724

theorem OMA.solution : type_of% @OMA.S_mo_62724.main := by
  intro L _ H hH
  dsimp only
  have hfinite := OMA.S_mo_62724.finite_orbit H hH
  have := OMA.S_mo_62724.galois_of_finite_orbits H hfinite
  refine ⟨inferInstance, ?_, ⟨InfiniteGalois.IntermediateFieldEquivClosedSubgroup⟩⟩
  exact OMA.S_mo_62724.mem_of_pointwiseCompact H hH hfinite
