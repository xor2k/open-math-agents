import OMAStatements.S_mse_2994725

namespace OMA.S_mse_2994725.Helper

open CategoryTheory CategoryTheory.Limits OMA.S_mse_2994725

private lemma kernelInclusion_range {K X Q : GrpCat.{u}} {i : K ⟶ X} {q : X ⟶ Q}
    (h : IsKernelInclusion i q) : i.hom.range = q.hom.ker := by
  rcases h with ⟨w, ⟨hc⟩⟩
  apply le_antisymm
  · rintro _ ⟨k, rfl⟩
    exact congrArg (fun f : K ⟶ Q => f.hom k) w
  · let f : GrpCat.of q.hom.ker ⟶ X := GrpCat.ofHom q.hom.ker.subtype
    have hfq : f ≫ q = 0 := GrpCat.ext fun x => x.property
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hc f hfq
    intro x hx
    refine ⟨l.hom ⟨x, hx⟩, ?_⟩
    exact congrArg (fun m : GrpCat.of q.hom.ker ⟶ X => m.hom ⟨x, hx⟩) hl

private lemma kernelInclusion_of_normal {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    IsKernelInclusion (GrpCat.ofHom N.subtype : GrpCat.of N ⟶ GrpCat.of G)
      (GrpCat.ofHom (QuotientGroup.mk' N) : GrpCat.of G ⟶ GrpCat.of (G ⧸ N)) := by
  have w : (GrpCat.ofHom N.subtype : GrpCat.of N ⟶ GrpCat.of G) ≫
      (GrpCat.ofHom (QuotientGroup.mk' N) : GrpCat.of G ⟶ GrpCat.of (G ⧸ N)) = 0 := by
    apply GrpCat.ext
    intro x
    exact (QuotientGroup.eq_one_iff _).mpr x.2
  refine ⟨w, ⟨KernelFork.IsLimit.ofι _ _ (fun {Z} k hk => ?_) (fun {Z} k hk => ?_) ?_⟩⟩
  · refine GrpCat.ofHom (k.hom.codRestrict N fun z => ?_)
    have h0 : (k ≫ GrpCat.ofHom (QuotientGroup.mk' N)).hom z =
        (0 : Z ⟶ GrpCat.of (G ⧸ N)).hom z :=
      congrArg (fun m => m.hom z) hk
    change QuotientGroup.mk' N (k.hom z) = 1 at h0
    exact (QuotientGroup.eq_one_iff _).mp h0
  · apply GrpCat.ext
    intro z
    rfl
  · intro Z k hk m hm
    apply GrpCat.ext
    intro z
    apply Subtype.ext
    have hmz := congrArg (fun f : Z ⟶ GrpCat.of G => f.hom z) hm
    simpa using hmz

private lemma group_isSolvable_of_abelianQuotient {Q : GrpCat.{u}} (hQ : AbelianQuotient Q) :
    Group.IsSolvable Q := by
  rcases hQ with ⟨A, ⟨e⟩⟩
  apply Group.isSolvable_of_comm
  intro a b
  have hinj : Function.Injective e.inv.hom :=
    (e.symm.groupIsoToMulEquiv).injective
  apply hinj
  rw [map_mul, map_mul]
  exact @mul_comm A _ (e.inv.hom a) (e.inv.hom b)

private lemma group_isSolvable_of_categorical {X : GrpCat.{u}}
    (hX : CategoricalSolvable AbelianQuotient X) : Group.IsSolvable X := by
  induction hX with
  | zero h0 =>
    have : Subsingleton _ := (GrpCat.isZero_iff_subsingleton).mp h0
    exact Group.isSolvable_of_top_eq_bot _ (Subsingleton.elim _ _)
  | extension i q hker _ hAb _ ihK =>
    have hker' := kernelInclusion_range hker
    have : Group.IsSolvable _ := ihK
    have : Group.IsSolvable _ := group_isSolvable_of_abelianQuotient hAb
    exact Group.isSolvable_of_ker_le_range i.hom q.hom hker'.symm.le

private lemma derivedSeries_commutator_map {G : Type u} [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype = derivedSeries G (n + 1) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, Nat.zero_add, derivedSeries_one]
    refine le_antisymm (Subgroup.map_subtype_le _) ?_
    intro x hx
    exact ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
  | succ n ih =>
    rw [derivedSeries_succ (G := commutator G) n, Subgroup.map_commutator, ih,
      derivedSeries_succ (G := G) (n + 1)]

private lemma categoricalSolvable_of_derivedSeries_eq_bot (n : ℕ) :
    ∀ (G : Type u) [Group G], derivedSeries G n = ⊥ →
      CategoricalSolvable AbelianQuotient (GrpCat.of G) := by
  induction n with
  | zero =>
    intro G _ hG
    rw [derivedSeries_zero] at hG
    have hsub : Subsingleton G := by
      rw [subsingleton_iff]
      intro a b
      have ha : a ∈ (⊥ : Subgroup G) := hG ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := hG ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      exact ha.trans hb.symm
    have : Subsingleton (GrpCat.of G) := hsub
    exact CategoricalSolvable.zero (GrpCat.isZero_of_subsingleton (GrpCat.of G))
  | succ n ih =>
    intro G _ hG
    let N : Subgroup G := commutator G
    have hN : derivedSeries N n = ⊥ := by
      have hmap : (derivedSeries N n).map N.subtype = ⊥ :=
        (derivedSeries_commutator_map n).trans hG
      exact (Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp hmap
    let i : GrpCat.of N ⟶ GrpCat.of G := GrpCat.ofHom N.subtype
    let q : GrpCat.of G ⟶ GrpCat.of (G ⧸ N) := GrpCat.ofHom (QuotientGroup.mk' N)
    have hepi : Epi q := (GrpCat.epi_iff_surjective q).mpr (QuotientGroup.mk'_surjective N)
    have hAb : AbelianQuotient (GrpCat.of (G ⧸ N)) :=
      ⟨CommGrpCat.of (Abelianization G), ⟨Iso.refl _⟩⟩
    exact CategoricalSolvable.extension i q (kernelInclusion_of_normal N) hepi hAb (ih N hN)

private lemma categoricalSolvable_of_group_isSolvable {X : GrpCat.{u}}
    (hX : Group.IsSolvable X) : CategoricalSolvable AbelianQuotient X := by
  rcases hX with ⟨n, hn⟩
  exact categoricalSolvable_of_derivedSeries_eq_bot n X hn

private def probeHomEquiv (Q : GrpCat.{u}) : (GroupProbe.{u} ⟶ Q) ≃ Q where
  toFun f := f.hom (FreeGroup.of PUnit.unit)
  invFun x := GrpCat.ofHom (FreeGroup.lift fun _ => x)
  left_inv f := by
    apply GrpCat.hom_ext
    apply FreeGroup.ext_hom
    intro x
    cases x
    simp
  right_inv x := by simp

private lemma finite_probeHom_iff (Q : GrpCat.{u}) :
    Finite (GroupProbe.{u} ⟶ Q) ↔ Finite Q :=
  Equiv.finite_iff (probeHomEquiv Q)

private lemma virtuallySolvable_iff (X : GrpCat.{u}) :
    CategoricalVirtuallySolvable AbelianQuotient GroupProbe.{u} X ↔
      ∃ H : Subgroup X, H.FiniteIndex ∧ Group.IsSolvable H := by
  constructor
  · rintro ⟨K, Q, i, q, hker, _, hfin, hK⟩
    let H : Subgroup X := q.hom.ker
    have hH_fin : H.FiniteIndex := by
      have : Finite Q := (finite_probeHom_iff Q).mp hfin
      have : Finite q.hom.range := Subtype.finite
      have : Finite (X ⧸ H) :=
        Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange q.hom).toEquiv.symm
      exact Subgroup.finiteIndex_of_finite_quotient
    have hH_solv : Group.IsSolvable H := by
      change Group.IsSolvable q.hom.ker
      rw [← kernelInclusion_range hker]
      have : Group.IsSolvable K := group_isSolvable_of_categorical hK
      exact Group.isSolvable_of_surjective (f := i.hom.rangeRestrict)
        i.hom.rangeRestrict_surjective
    exact ⟨H, hH_fin, hH_solv⟩
  · rintro ⟨H, hH_fin, hH_solv⟩
    let N : Subgroup X := H.normalCore
    have : N.Normal := H.normalCore_normal
    have : H.FiniteIndex := hH_fin
    have : N.FiniteIndex := H.finiteIndex_normalCore
    have hN_solv : Group.IsSolvable N := by
      have : Group.IsSolvable H := hH_solv
      exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective H.normalCore_le)
    let K : GrpCat.{u} := GrpCat.of N
    let Q : GrpCat.{u} := GrpCat.of (X ⧸ N)
    let i : K ⟶ X := GrpCat.ofHom N.subtype
    let q : X ⟶ Q := GrpCat.ofHom (QuotientGroup.mk' N)
    have hepi : Epi q := (GrpCat.epi_iff_surjective q).mpr (QuotientGroup.mk'_surjective N)
    have hfin : Finite (GroupProbe.{u} ⟶ Q) :=
      (finite_probeHom_iff Q).mpr N.finite_quotient_of_finiteIndex
    exact ⟨K, Q, i, q, kernelInclusion_of_normal N, hepi, hfin,
      categoricalSolvable_of_group_isSolvable hN_solv⟩

end OMA.S_mse_2994725.Helper

theorem OMA.solution : type_of% @OMA.S_mse_2994725.main := by
  intro X
  exact ⟨⟨OMA.S_mse_2994725.Helper.group_isSolvable_of_categorical,
      OMA.S_mse_2994725.Helper.categoricalSolvable_of_group_isSolvable⟩,
    OMA.S_mse_2994725.Helper.virtuallySolvable_iff X⟩
