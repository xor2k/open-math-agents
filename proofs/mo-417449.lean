import OMAStatements.S_mo_417449
import Mathlib.Order.CompactlyGenerated.Basic

/-- An ideal with separated quotient contains the contraction of its extension. -/
private theorem completion_comap_map_le {A : Type*} [CommRing A] (I J : Ideal A)
    (hJ : IsHausdorff I (A ⧸ J)) :
    (J.map (algebraMap A (AdicCompletion I A))).comap
      (algebraMap A (AdicCompletion I A)) ≤ J := by
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := (IsHausdorff.map_algebraMap_iff (S := A ⧸ J) (M := A ⧸ J)).mpr hJ
  apply h.haus (Ideal.Quotient.mk J x)
  intro n
  let e := (AdicCompletion.evalₐ I n).toRingHom
  have he : e.comp (algebraMap A (AdicCompletion I A)) = Ideal.Quotient.mk (I ^ n) := by
    ext a
    exact AdicCompletion.evalₐ_of I n a
  change algebraMap A (AdicCompletion I A) x ∈ J.map (algebraMap A (AdicCompletion I A)) at hx
  have hx' := Ideal.mem_map_of_mem e hx
  rw [Ideal.map_map, ← RingHom.comp_apply, he, Ideal.mem_quotient_iff_mem_sup] at hx'
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow, Ideal.Quotient.algebraMap_eq,
    Ideal.mem_quotient_iff_mem_sup]
  rwa [sup_comm]

theorem OMA.solution : type_of% @OMA.S_mo_417449.main := by
  intro A _ _ hCompletion
  constructor
  · intro hA J _
    infer_instance
  · intro hClosed
    refine (isNoetherianRing_iff_ideal_fg A).mpr fun K => ?_
    let f := algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)
    let P : K → Ideal A := fun x => Ideal.span {(x : A)}
    have hP (x : K) : P x ≤ K :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr x.property)
    have hKP : K ≤ ⨆ x, P x := fun x hx =>
      (le_iSup P ⟨x, hx⟩) (Ideal.subset_span (Set.mem_singleton x))
    have hMap : K.map f ≤ ⨆ x, (P x).map f := by
      rw [← Ideal.map_iSup]
      exact Ideal.map_mono hKP
    have hCompact : IsCompactElement (K.map f) :=
      (Submodule.fg_iff_compact _).mp (K.map f).fg_of_isNoetherianRing
    obtain ⟨s, hs⟩ :=
      CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
        hCompact (fun x => (P x).map f) hMap
    let J := ⨆ x ∈ s, P x
    have hJ : J.FG := Submodule.fg_biSup s P fun x _ => Submodule.fg_span_singleton (x : A)
    have hJK : J ≤ K := iSup_le fun x => iSup_le fun _ => hP x
    have hKJ : K.map f ≤ J.map f := by
      simpa only [J, Ideal.map_iSup] using hs
    have : K ≤ J := (Ideal.map_le_iff_le_comap.mp hKJ).trans
      (completion_comap_map_le _ _ (hClosed J hJ))
    rwa [le_antisymm this hJK]
