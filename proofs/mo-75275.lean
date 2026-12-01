import OMAStatements.S_mo_75275

open Set

universe u v w

namespace OMA.Mo75275

/-- A well-ordered filtration with free successive quotients splits into a direct sum. -/
private theorem free_of_filtration {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {M : Type v} [AddCommGroup M] (F : I → Submodule ℤ M)
    (htop : ⨆ i, F i = ⊤)
    {N : I → Type w} [∀ i, AddCommGroup (N i)] (f : ∀ i, F i →ₗ[ℤ] N i)
    (hker : ∀ i (a : F i), f i a = 0 ↔ (a : M) ∈ ⨆ j : Iio i, F j)
    (hfree : ∀ i, Module.Free ℤ (LinearMap.range (f i))) : Module.Free ℤ M := by
  classical
  have hs (i : I) : ∃ s : LinearMap.range (f i) →ₗ[ℤ] F i,
      (f i).rangeRestrict.comp s = LinearMap.id := by
    let := hfree i
    exact (f i).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (f i).surjective_rangeRestrict)
  choose s hs using hs
  have hright (i : I) (y : LinearMap.range (f i)) : (f i).rangeRestrict (s i y) = y :=
    DFunLike.congr_fun (hs i) y
  let C (i : I) := LinearMap.range ((F i).subtype.comp (s i))
  have hC (i : I) : C i ≤ F i := by
    rintro a ⟨y, rfl⟩
    exact (s i y).property
  have hdis (i : I) : Disjoint (C i) (⨆ j : Iio i, F j) := by
    refine Submodule.disjoint_def.mpr ?_
    rintro a ⟨y, rfl⟩ ha
    have hy : (y : N i) = 0 := by
      rw [← hright i y]
      exact (hker i (s i y)).mpr ha
    have : y = 0 := Subtype.ext hy
    simp [this]
  have hspan (i : I) : F i ≤ ⨆ j, C j := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro a ha
      let x : F i := ⟨a, ha⟩
      let y := (f i).rangeRestrict x
      have hy : ((s i y : F i) : M) ∈ ⨆ j, C j :=
        Submodule.mem_iSup_of_mem i ⟨y, rfl⟩
      have hz : ((x - s i y : F i) : M) ∈ ⨆ j : Iio i, F j := by
        apply (hker i _).mp
        have h := congrArg Subtype.val (hright i y)
        change f i (s i y) = f i x at h
        rw [map_sub, h, sub_self]
      have hle : (⨆ j : Iio i, F j) ≤ ⨆ j, C j := iSup_le fun j => ih j j.property
      simpa [x] using (⨆ j, C j).add_mem (hle hz) hy
  have hind : iSupIndep C := by
    rw [iSupIndep_iff_supIndep]
    intro t
    induction t using Finset.induction_on_max with
    | empty => simp
    | @insert i t hi ih =>
      apply ih.insert
      apply (hdis i).mono_right
      exact Finset.sup_le fun j hj => (hC j).trans (le_iSup (fun k : Iio i => F k) ⟨j, hi j hj⟩)
  have heq : ⨆ i, C i = ⊤ := top_unique (htop ▸ iSup_le hspan)
  let (i : I) : Module.Free ℤ (C i) := by
    let := hfree i
    apply Module.Free.of_equiv (LinearEquiv.ofInjective ((F i).subtype.comp (s i)) ?_)
    apply Subtype.val_injective.comp
    exact Function.LeftInverse.injective (hright i)
  exact Module.Free.of_basis
    ((DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind heq).collectedBasis
      (fun i => Module.Free.chooseBasis ℤ (C i)))

private theorem free_of_finite_embedding {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] [Module.IsTorsionFree ℤ N] (f : M →ₗ[ℤ] N)
    (hf : Function.Injective f) : Module.Free ℤ M := by
  let : Module.Finite ℤ M := Module.Finite.of_injective f hf
  let : Module.IsTorsionFree ℤ M := ⟨fun r hr a b hab => hf (by
    exact Module.IsTorsionFree.isSMulRegular hr (by simpa only [map_smul] using congrArg f hab))⟩
  infer_instance

private def depends {I : Type u} {X : Type v} [TopologicalSpace X]
    {M : Type w} [AddCommGroup M] (e : M →ₗ[ℤ] LocallyConstant X ℚ)
    (c : I → LocallyConstant X Bool) (J : Set I) : Submodule ℤ M where
  carrier := {a | ∀ x y, (∀ j ∈ J, c j x = c j y) → e a x = e a y}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x y h
    change ∀ x y, (∀ j ∈ J, c j x = c j y) → e a x = e a y at ha
    change ∀ x y, (∀ j ∈ J, c j x = c j y) → e b x = e b y at hb
    simp [ha x y h, hb x y h]
  smul_mem' := by
    intro n a ha x y h
    change ∀ x y, (∀ j ∈ J, c j x = c j y) → e a x = e a y at ha
    rw [map_smul]
    change n • e a x = n • e a y
    rw [ha x y h]

private theorem depends_mono {I : Type u} {X : Type v} [TopologicalSpace X]
    {M : Type w} [AddCommGroup M] (e : M →ₗ[ℤ] LocallyConstant X ℚ)
    (c : I → LocallyConstant X Bool) {J K : Set I} (h : J ⊆ K) :
    depends e c J ≤ depends e c K :=
  fun _ ha x y heq => ha x y fun j hj => heq j (h hj)

private theorem depends_finite {I : Type u} {X : Type v} [TopologicalSpace X] [CompactSpace X]
    {M : Type w} [AddCommGroup M] {e : M →ₗ[ℤ] LocallyConstant X ℚ}
    {c : I → LocallyConstant X Bool} {J : Set I} {a : M} (ha : a ∈ depends e c J) :
    ∃ t : Finset J, ∀ x y, (∀ j ∈ t, c j x = c j y) → e a x = e a y := by
  classical
  let D : Set (X × X) := {p | e a p.1 ≠ e a p.2}
  let U (j : J) : Set (X × X) := {p | c j p.1 ≠ c j p.2}
  let diff : LocallyConstant (X × X) ℚ :=
    (e a).comap ⟨Prod.fst, continuous_fst⟩ - (e a).comap ⟨Prod.snd, continuous_snd⟩
  have hD : IsCompact D := by
    have hc := (diff.isLocallyConstant.isClopen_fiber 0).2.isClosed_compl
    have he : D = {p | diff p = 0}ᶜ := by
      ext p
      change (e a p.1 ≠ e a p.2) ↔ ¬ (e a p.1 - e a p.2 = 0)
      rw [sub_eq_zero]
    exact he ▸ hc.isCompact
  have hU (j : J) : IsOpen (U j) :=
    (isClosed_eq ((c j).continuous.comp continuous_fst)
      ((c j).continuous.comp continuous_snd)).isOpen_compl
  have hcover : D ⊆ ⋃ j, U j := by
    intro p hp
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    exact hp (ha p.1 p.2 fun j hj => not_not.mp (hn ⟨j, hj⟩))
  obtain ⟨t, ht⟩ := hD.elim_finite_subcover U hU hcover
  refine ⟨t, fun x y heq => by_contra fun hne => ?_⟩
  obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (ht (show (x,y) ∈ D from hne))
  exact hj' (heq j hj)

private def pairSet {I : Type u} [LT I] {X : Type v} [TopologicalSpace X]
    (c : I → LocallyConstant X Bool) (i : I) : Set (X × X) :=
  {p | (∀ j < i, c j p.1 = c j p.2) ∧ c i p.1 = false ∧ c i p.2 = true}

private theorem pairSet_closed {I : Type u} [Preorder I] {X : Type v} [TopologicalSpace X]
    (c : I → LocallyConstant X Bool) (i : I) : IsClosed (pairSet c i) := by
  let D (j : Iio i) : Set (X × X) := {p | c j p.1 = c j p.2}
  have h : pairSet c i = (⋂ j, D j) ∩
      ((fun p : X × X => c i p.1) ⁻¹' {false} ∩ (fun p : X × X => c i p.2) ⁻¹' {true}) := by
    ext p
    simp [pairSet, D]
  rw [h]
  exact (isClosed_iInter fun j : Iio i => isClosed_eq ((c j).continuous.comp continuous_fst)
    ((c j).continuous.comp continuous_snd)).inter
    ((isClosed_singleton.preimage ((c i).continuous.comp continuous_fst)).inter
      (isClosed_singleton.preimage ((c i).continuous.comp continuous_snd)))

private noncomputable def pairDiff {I : Type u} [Preorder I] {X : Type v} [TopologicalSpace X]
    {M : Type w} [AddCommGroup M] (e : M →ₗ[ℤ] LocallyConstant X ℚ)
    (c : I → LocallyConstant X Bool) (i : I) :
    depends e c (Iic i) →ₗ[ℤ] LocallyConstant (pairSet c i) ℚ :=
  (LocallyConstant.comapₗ ℤ ⟨_, continuous_fst.comp continuous_subtype_val⟩ -
    LocallyConstant.comapₗ ℤ ⟨_, continuous_snd.comp continuous_subtype_val⟩ :
      LocallyConstant X ℚ →ₗ[ℤ] LocallyConstant (pairSet c i) ℚ).comp
    (e.comp (depends e c (Iic i)).subtype)

private theorem pairDiff_zero {I : Type u} [LinearOrder I] {X : Type v} [TopologicalSpace X]
    {M : Type w} [AddCommGroup M] (e : M →ₗ[ℤ] LocallyConstant X ℚ)
    (c : I → LocallyConstant X Bool) (i : I) (a : depends e c (Iic i)) :
    pairDiff e c i a = 0 ↔ (a : M) ∈ depends e c (Iio i) := by
  constructor
  · intro h x y he
    have hc (p : pairSet c i) : e a p.1.1 = e a p.1.2 := by
      have hh := DFunLike.congr_fun h p
      change e a p.1.1 - e a p.1.2 = 0 at hh
      exact sub_eq_zero.mp hh
    by_cases hxy : c i x = c i y
    · exact a.property x y fun j hj =>
        (lt_or_eq_of_le hj).elim (he j) (fun h => h ▸ hxy)
    · cases hx : c i x <;> cases hy : c i y
      · exact (hxy (hx.trans hy.symm)).elim
      · exact hc ⟨(x, y), he, hx, hy⟩
      · exact (hc ⟨(y, x), fun j hj => (he j hj).symm, hy, hx⟩).symm
      · exact (hxy (hx.trans hy.symm)).elim
  · intro h
    ext p
    change e a p.1.1 - e a p.1.2 = 0
    exact sub_eq_zero.mpr (h _ _ p.property.1)

private theorem free_of_integral_scaling {M : Type*} [AddCommGroup M]
    (g : M →ₗ[ℤ] ℚ) (hg : Function.Injective g)
    (d : ℤ) (hd : d ≠ 0) (hint : ∀ a, ∃ z : ℤ, (d : ℚ) * g a = z) :
    Module.Free ℤ M := by
  let cast : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap
  let scaled := (DistribSMul.toLinearMap ℤ ℚ (d : ℚ)).comp g
  let f := scaled.codRestrict cast.range fun a => by
    obtain ⟨z, hz⟩ := hint a
    exact ⟨z, hz.symm⟩
  let eqv := LinearEquiv.ofInjective cast (Int.cast_injective (α := ℚ))
  apply free_of_finite_embedding (eqv.symm.toLinearMap.comp f)
  apply eqv.symm.injective.comp
  intro a b hab
  apply hg
  exact mul_left_cancel₀ (by exact_mod_cast hd) (congrArg Subtype.val hab)

private theorem free_of_constants {I X M : Type u} [TopologicalSpace X] [AddCommGroup M]
    {e : M →ₗ[ℤ] LocallyConstant X ℚ} (he : Function.Injective e)
    (c : I → LocallyConstant X Bool)
    (hden : ∀ x, ∃ d : ℤ, d ≠ 0 ∧ ∀ a, ∃ z : ℤ, (d : ℚ) * e a x = z) :
    Module.Free ℤ (depends e c ∅) := by
  classical
  by_cases hx : Nonempty X
  · obtain ⟨x⟩ := hx
    obtain ⟨d, hd, hz⟩ := hden x
    apply free_of_integral_scaling ((LocallyConstant.evalₗ ℤ x).comp
      (e.comp (depends e c ∅).subtype)) _ d hd (fun a => hz a)
    intro a b hab
    apply Subtype.ext
    apply he
    ext y
    have hconst (g : depends e c ∅) : e g y = e g x := g.property y x (by simp)
    exact (hconst a).trans (hab.trans (hconst b).symm)
  · let : Subsingleton (depends e c ∅) := ⟨fun a b => Subtype.ext
      (he (LocallyConstant.ext fun x => (hx ⟨x⟩).elim))⟩
    infer_instance

/-- A subgroup of locally constant rational functions with a common denominator at each
point is free. Adding a Boolean coordinate measures differences on pairs of points that
were indistinguishable by the earlier coordinates. -/
private theorem free_of_coordinates (o : Ordinal.{u}) :
    ∀ {I : Type u} [LinearOrder I] [WellFoundedLT I],
    Ordinal.type (· < · : I → I → Prop) = o →
    ∀ {X M : Type u} [TopologicalSpace X] [CompactSpace X] [AddCommGroup M]
      (e : M →ₗ[ℤ] LocallyConstant X ℚ), Function.Injective e →
      (∀ x, ∃ d : ℤ, d ≠ 0 ∧ ∀ a, ∃ z : ℤ, (d : ℚ) * e a x = z) →
      ∀ c : I → LocallyConstant X Bool, depends e c univ = ⊤ → Module.Free ℤ M := by
  classical
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro I _ _ ho X M _ _ _ e he hden c htop
    let F : WithBot I → Submodule ℤ M :=
      WithBot.recBotCoe (depends e c ∅) (fun i => depends e c (Iic i))
    have hfinite (J : Set I) (a : M) (ha : a ∈ depends e c J) :=
      depends_finite ha
    have hlt (i : I) : (⨆ j : Iio (i : WithBot I), F j) = depends e c (Iio i) := by
      apply le_antisymm
      · apply iSup_le
        rintro ⟨j, hj⟩
        cases j using WithBot.recBotCoe with
        | bot => exact depends_mono e c (empty_subset _)
        | coe j => exact depends_mono e c (fun k hk =>
            lt_of_le_of_lt hk (WithBot.coe_lt_coe.mp hj))
      · intro a ha
        obtain ⟨t, ht⟩ := hfinite _ _ ha
        by_cases htne : t.Nonempty
        · obtain ⟨j, _, hj⟩ := t.exists_max_image (fun k : Iio i => (k : I)) htne
          apply Submodule.mem_iSup_of_mem ⟨(j.1 : WithBot I), WithBot.coe_lt_coe.mpr j.2⟩
          exact fun x y h => ht x y fun k hk => h k (hj k hk)
        · apply Submodule.mem_iSup_of_mem ⟨⊥, WithBot.bot_lt_coe i⟩
          exact fun x y _ => ht x y (by simp [Finset.not_nonempty_iff_eq_empty.mp htne])
    have htotal : ⨆ j, F j = ⊤ := by
      apply top_unique
      intro a _
      obtain ⟨t, ht⟩ := hfinite univ a (by simp [htop])
      by_cases htne : t.Nonempty
      · obtain ⟨j, _, hj⟩ := t.exists_max_image (fun k : (univ : Set I) => k.1) htne
        apply Submodule.mem_iSup_of_mem (j.1 : WithBot I)
        exact fun x y h => ht x y fun k hk => h k (hj k hk)
      · apply Submodule.mem_iSup_of_mem (⊥ : WithBot I)
        exact fun x y _ => ht x y (by simp [Finset.not_nonempty_iff_eq_empty.mp htne])
    let Y : WithBot I → Type u := WithBot.recBotCoe X (fun i => pairSet c i)
    let T (i : WithBot I) : TopologicalSpace (Y i) :=
      WithBot.recBotCoe (C := fun j => TopologicalSpace (Y j))
        (by change TopologicalSpace X; infer_instance)
        (fun j => by change TopologicalSpace (pairSet c j); infer_instance) i
    let f : ∀ i : WithBot I, F i →ₗ[ℤ] @LocallyConstant (Y i) ℚ (T i) :=
      WithBot.recBotCoe (C := fun i => F i →ₗ[ℤ] @LocallyConstant (Y i) ℚ (T i))
        (e.comp (depends e c ∅).subtype) (pairDiff e c)
    have hker (i : WithBot I) (a : F i) :
        f i a = 0 ↔ (a : M) ∈ ⨆ j : Iio i, F j := by
      cases i using WithBot.recBotCoe with
      | bot =>
        have hb : (⨆ j : Iio (⊥ : WithBot I), F j) = ⊥ := by simp
        rw [hb]
        change e a = 0 ↔ (a : M) ∈ (⊥ : Submodule ℤ M)
        simp only [Submodule.mem_bot]
        exact ⟨fun h => he (h.trans e.map_zero.symm), fun h => h ▸ e.map_zero⟩
      | coe i =>
        change pairDiff e c i a = 0 ↔ (a : M) ∈ ⨆ j : Iio (i : WithBot I), F j
        rw [hlt]
        exact pairDiff_zero e c i a
    refine free_of_filtration F htotal f hker ?_
    intro i
    cases i using WithBot.recBotCoe with
    | bot =>
      let := free_of_constants he c hden
      exact Module.Free.of_equiv
        (LinearEquiv.ofInjective (e.comp (depends e c ∅).subtype)
          (he.comp Subtype.val_injective))
    | coe i =>
      change Module.Free ℤ (LinearMap.range (pairDiff e c i))
      let : CompactSpace (pairSet c i) := isCompact_iff_compactSpace.mp
        (pairSet_closed c i).isCompact
      have holt : Ordinal.type (· < · : Iio i → Iio i → Prop) < o := by
        rw [← ho]
        exact Ordinal.type_lt_iff.mpr ⟨Set.principalSegIio i⟩
      let g := (pairDiff e c i).range.subtype
      let coords (j : Iio i) : LocallyConstant (pairSet c i) Bool :=
        (c j).comap ⟨_, continuous_fst.comp continuous_subtype_val⟩
      refine ih _ holt rfl g Subtype.val_injective ?_ coords ?_
      · intro p
        obtain ⟨d₁, hd₁, hz₁⟩ := hden p.1.1
        obtain ⟨d₂, hd₂, hz₂⟩ := hden p.1.2
        refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
        rintro ⟨_, a, rfl⟩
        obtain ⟨z₁, h₁⟩ := hz₁ a
        obtain ⟨z₂, h₂⟩ := hz₂ a
        refine ⟨d₂ * z₁ - d₁ * z₂, ?_⟩
        change ((d₁ * d₂ : ℤ) : ℚ) * (e a p.1.1 - e a p.1.2) = _
        push_cast
        rw [← h₁, ← h₂]
        ring
      · apply top_unique
        rintro ⟨_, a, rfl⟩ -
        intro p q hpq
        have hleft : e a p.1.1 = e a q.1.1 := a.property _ _ (by
          intro j hj
          rcases lt_or_eq_of_le hj with hj | rfl
          · exact hpq ⟨j, hj⟩ (mem_univ _)
          · exact p.2.2.1.trans q.2.2.1.symm)
        have hright : e a p.1.2 = e a q.1.2 := a.property _ _ (by
          intro j hj
          rcases lt_or_eq_of_le hj with hj | rfl
          · exact (p.2.1 j hj).symm.trans ((hpq ⟨j, hj⟩ (mem_univ _)).trans (q.2.1 j hj))
          · exact p.2.2.2.trans q.2.2.2.symm)
        change e a p.1.1 - e a p.1.2 = e a q.1.1 - e a q.1.2
        rw [hleft, hright]

private noncomputable def wellEnumeration (A : Type u) :
    (Ordinal.type (@WellOrderingRel A)).ToType ≃ A :=
  Ordinal.ToType.mk.symm.toEquiv.trans (Ordinal.enum (@WellOrderingRel A)).toEquiv

private theorem free_of_locallyConstant {X M : Type u} [TopologicalSpace X]
    [CompactSpace X] [AddCommGroup M]
    (e : M →ₗ[ℤ] LocallyConstant X ℚ) (he : Function.Injective e)
    (hden : ∀ x, ∃ d : ℤ, d ≠ 0 ∧ ∀ a, ∃ z : ℤ, (d : ℚ) * e a x = z) :
    Module.Free ℤ M := by
  classical
  let A := {s : Set X // IsClopen s}
  let idx := wellEnumeration A
  let c (i : (Ordinal.type (@WellOrderingRel A)).ToType) : LocallyConstant X Bool :=
    ⟨fun x => decide (x ∈ (idx i).1), (IsLocallyConstant.iff_exists_open _).2 (by
      intro x
      by_cases hx : x ∈ (idx i).1
      · exact ⟨_, (idx i).2.2, hx, fun y hy => by simp [hx, hy]⟩
      · exact ⟨_, (idx i).2.1.isOpen_compl, hx, fun y hy => by
          have hy' : y ∉ (idx i).1 := hy
          simp [hx, hy']⟩)⟩
  apply free_of_coordinates _ (Ordinal.type_toType _) e he hden c
  apply top_unique
  intro a _ x y hxy
  let U : A := ⟨{z | e a z = e a x}, (e a).isLocallyConstant.isClopen_fiber _⟩
  let i := idx.symm U
  have hi : idx i = U := idx.apply_symm_apply _
  have hh := hxy i (mem_univ i)
  change decide (x ∈ (idx i).1) = decide (y ∈ (idx i).1) at hh
  rw [hi] at hh
  simpa [U, eq_comm] using hh

private abbrev reducedQuotient {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M →ₗ[ℤ] N) (P : Submodule ℤ M) :=
  (N ⧸ P.map e) ⧸ Submodule.torsion ℤ (N ⧸ P.map e)

private def reducedEval {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M →ₗ[ℤ] N) (P : Submodule ℤ M) : M →ₗ[ℤ] reducedQuotient e P :=
  (Submodule.torsion ℤ (N ⧸ P.map e)).mkQ.comp ((P.map e).mkQ.comp e)

private theorem reducedEval_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M →ₗ[ℤ] N) (P : Submodule ℤ M) (a : M) :
    reducedEval e P a = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ ∃ b ∈ P, e (n • a) = e b := by
  change Submodule.Quotient.mk ((P.map e).mkQ (e a)) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨n, hn⟩
    change (n : ℤ) • (P.map e).mkQ (e a) = 0 at hn
    rw [← map_smul, ← map_smul] at hn
    obtain ⟨b, hb, hba⟩ := (Submodule.Quotient.mk_eq_zero (P.map e)).mp hn
    exact ⟨n, mem_nonZeroDivisors_iff_ne_zero.mp n.property, b, hb, hba.symm⟩
  · rintro ⟨n, hn, b, hb, he⟩
    refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
    change n • (P.map e).mkQ (e a) = 0
    rw [← map_smul, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero (P.map e)).mpr ⟨b, hb, he.symm⟩

private def germSpan {X M : Type*} {N : X → Type*}
    [AddCommGroup M] [∀ x, AddCommGroup (N x)]
    (e : ∀ x, M →ₗ[ℤ] N x) (P : Submodule ℤ M) : Submodule ℤ M :=
  ⨅ x, (reducedEval (e x) P).ker

private theorem mem_germSpan {X M : Type*} {N : X → Type*}
    [AddCommGroup M] [∀ x, AddCommGroup (N x)]
    {e : ∀ x, M →ₗ[ℤ] N x} {P : Submodule ℤ M} {a : M} :
    a ∈ germSpan e P ↔ ∀ x, reducedEval (e x) P a = 0 :=
  Submodule.mem_iInf _

private theorem reducedEval_zero_mono {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {e : M →ₗ[ℤ] N} {P Q : Submodule ℤ M} (hPQ : P ≤ Q) {a : M}
    (h : reducedEval e P a = 0) : reducedEval e Q a = 0 := by
  obtain ⟨n, hn, b, hb, he⟩ := (reducedEval_zero e P a).1 h
  exact (reducedEval_zero e Q a).2 ⟨n, hn, b, hPQ hb, he⟩

private theorem reducedEval_zero_open {X M : Type*} {N : X → Type*} [TopologicalSpace X]
    [AddCommGroup M] [∀ x, AddCommGroup (N x)]
    {e : ∀ x, M →ₗ[ℤ] N x} (he : ∀ a b, IsOpen {x | e x a = e x b})
    (P : Submodule ℤ M) (a : M) : IsOpen {x | reducedEval (e x) P a = 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n, hn, b, hb, h⟩ := (reducedEval_zero (e x) P a).1 hx
  apply Filter.mem_of_superset ((he (n • a) b).mem_nhds h)
  intro y hy
  exact (reducedEval_zero (e y) P a).2 ⟨n, hn, b, hb, hy⟩

private theorem germSpan_iSup {X M I : Type*} {N : X → Type*} [TopologicalSpace X]
    [CompactSpace X] [AddCommGroup M] [∀ x, AddCommGroup (N x)]
    {e : ∀ x, M →ₗ[ℤ] N x} [∀ x, Module.IsTorsionFree ℤ (N x)]
    (he : ∀ a b, IsOpen {x | e x a = e x b})
    (hzero : ∀ a, (∀ x, e x a = 0) → a = 0)
    (P : I → Submodule ℤ M) (hP : Directed (· ≤ ·) P) :
    germSpan e (⨆ i, P i) = ⨆ i, germSpan e (P i) := by
  classical
  apply le_antisymm
  · intro a ha
    by_cases hI : Nonempty I
    · let U (i : I) := {x | reducedEval (e x) (P i) a = 0}
      have hc : univ ⊆ ⋃ i, U i := by
        intro x _
        obtain ⟨n, hn, b, hb, hab⟩ :=
          (reducedEval_zero (e x) _ a).1 (mem_germSpan.1 ha x)
        obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed P hP).1 hb
        exact mem_iUnion.2 ⟨i, (reducedEval_zero (e x) _ a).2 ⟨n, hn, b, hi, hab⟩⟩
      have hd : Directed (· ⊆ ·) U := by
        intro i j
        obtain ⟨k, hi, hj⟩ := hP i j
        exact ⟨k, fun _ hx => reducedEval_zero_mono hi hx,
          fun _ hx => reducedEval_zero_mono hj hx⟩
      obtain ⟨i, hi⟩ := isCompact_univ.elim_directed_cover U
        (fun i => reducedEval_zero_open he (P i) a) hc hd
      exact Submodule.mem_iSup_of_mem i (mem_germSpan.2 fun x => hi (mem_univ x))
    · have hEmpty : IsEmpty I := not_nonempty_iff.mp hI
      have ha0 : a = 0 := hzero _ fun x => by
        obtain ⟨n, hn, b, hb, hab⟩ := (reducedEval_zero (e x) _ a).1 (mem_germSpan.1 ha x)
        rw [iSup_of_empty] at hb
        have hb0 : b = 0 := hb
        rw [hb0, map_smul, map_zero] at hab
        exact (smul_eq_zero.mp hab).resolve_left hn
      simp [ha0]
  · apply iSup_le
    intro i a ha
    exact mem_germSpan.2 fun x => reducedEval_zero_mono (le_iSup P i) (mem_germSpan.1 ha x)

private theorem exists_coordinate {N : Type*} [AddCommGroup N] [Module.Free ℤ N]
    (a : N) (ha : a ≠ 0) : ∃ f : N →ₗ[ℤ] ℤ, f a ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis ℤ N
  by_contra! h
  apply ha
  apply b.ext_elem_iff.mpr
  intro i
  simpa [Module.Basis.coord] using h (b.coord i)

private theorem free_of_germ_step {X M : Type u} {N : X → Type u}
    [TopologicalSpace X] [CompactSpace X] [AddCommGroup M]
    [∀ x, AddCommGroup (N x)] [∀ x, Module.Finite ℤ (N x)]
    {e : ∀ x, M →ₗ[ℤ] N x} (he : ∀ a b, IsOpen {x | e x a = e x b})
    (P Q : Submodule ℤ M) (s : M) (hQ : Q ≤ P ⊔ ℤ ∙ s) :
    ∃ f : germSpan e Q →ₗ[ℤ] LocallyConstant {x | reducedEval (e x) P s ≠ 0} ℚ,
      (∀ a, f a = 0 ↔ (a : M) ∈ germSpan e P) ∧ Module.Free ℤ f.range := by
  classical
  let Y : Set X := {x | reducedEval (e x) P s ≠ 0}
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (reducedEval_zero_open he P s).isClosed_compl.isCompact
  let r (x : X) := reducedEval (e x) P
  have hreln (a : germSpan e Q) (x : X) :
      ∃ (n m : ℤ), n ≠ 0 ∧ ∃ b ∈ P, e x (n • (a : M)) = e x (b + m • s) := by
    obtain ⟨n, hn, v, hv, hav⟩ := (reducedEval_zero (e x) Q a).1 (mem_germSpan.1 a.2 x)
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.mp (hQ hv)
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨n, m, hn, b, hb, hav⟩
  have hrel (a : germSpan e Q) (x : X) (n m : ℤ) (b : M) (hb : b ∈ P)
      (h : e x (n • (a : M)) = e x (b + m • s)) : n • r x a = m • r x s := by
    have hrb : r x b = 0 := (reducedEval_zero (e x) P b).2 ⟨1, one_ne_zero, b, hb, by simp⟩
    have hr : r x (n • (a : M)) = r x (b + m • s) := by
      unfold r reducedEval
      simp only [LinearMap.comp_apply, h]
    simpa [hrb] using hr
  have hcoord (x : Y) : ∃ f : reducedQuotient (e x) P →ₗ[ℤ] ℤ, f (r x s) ≠ 0 := by
    have : Module.Finite ℤ (reducedQuotient (e x) P) := by
      unfold reducedQuotient
      infer_instance
    exact exists_coordinate _ x.2
  choose L hL using hcoord
  let coeff (x : Y) : germSpan e Q →ₗ[ℤ] ℚ :=
    ((DistribSMul.toLinearMap ℤ ℚ ((L x (r x s) : ℚ)⁻¹)).comp
      ((Int.castAddHom ℚ).toIntLinearMap.comp ((L x).comp (r x)))).comp
      (germSpan e Q).subtype
  have hval (x : Y) (a : germSpan e Q) :
      coeff x a = (L x (r x a) : ℚ) / (L x (r x s) : ℚ) := by
    change (L x (r x s) : ℚ)⁻¹ * (L x (r x a) : ℚ) = _
    rw [div_eq_mul_inv, mul_comm]
  have hratio (a : germSpan e Q) (x : Y) (n m : ℤ) (hn : n ≠ 0)
      (h : n • r x a = m • r x s) : coeff x a = (m : ℚ) / (n : ℚ) := by
    have hh := congrArg (L x) h
    simp only [map_smul, zsmul_eq_mul] at hh
    rw [hval, div_eq_div_iff (by exact_mod_cast hL x) (by exact_mod_cast hn)]
    have hhq : (n : ℚ) * (L x (r x a) : ℚ) = (m : ℚ) * (L x (r x s) : ℚ) := by
      exact_mod_cast hh
    rwa [mul_comm _ (n : ℚ)]
  have hconst (a : germSpan e Q) : IsLocallyConstant (fun x : Y => coeff x a) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    obtain ⟨n, m, hn, b, hb, hab⟩ := hreln a x
    refine ⟨Subtype.val ⁻¹' {y | e y (n • (a : M)) = e y (b + m • s)},
      (he _ _).preimage continuous_subtype_val, hab, ?_⟩
    intro y hy
    exact (hratio a y n m hn (hrel a y n m b hb hy)).trans
      (hratio a x n m hn (hrel a x n m b hb hab)).symm
  let f : germSpan e Q →ₗ[ℤ] LocallyConstant Y ℚ :=
    { toFun := fun a => ⟨_, hconst a⟩
      map_add' := fun a b => LocallyConstant.ext fun x => (coeff x).map_add a b
      map_smul' := fun n a => LocallyConstant.ext fun x => (coeff x).map_smul n a }
  refine ⟨f, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      apply mem_germSpan.2
      intro x
      obtain ⟨n, m, hn, b, hb, hab⟩ := hreln a x
      have hr := hrel a x n m b hb hab
      by_cases hx : r x s = 0
      · rw [hx, smul_zero] at hr
        exact (smul_eq_zero.mp hr).resolve_left hn
      · have hz := DFunLike.congr_fun ha (⟨x, hx⟩ : Y)
        change coeff ⟨x, hx⟩ a = 0 at hz
        rw [hratio a ⟨x, hx⟩ n m hn hr, div_eq_zero_iff] at hz
        have hm : m = 0 := by exact_mod_cast hz.resolve_right (by exact_mod_cast hn)
        rw [hm, zero_smul] at hr
        exact (smul_eq_zero.mp hr).resolve_left hn
    · intro ha
      ext x
      change coeff x a = 0
      rw [hval, mem_germSpan.1 ha x, map_zero, Int.cast_zero, zero_div]
  · apply free_of_locallyConstant f.range.subtype Subtype.val_injective
    intro x
    refine ⟨L x (r x s), hL x, ?_⟩
    rintro ⟨_, a, rfl⟩
    refine ⟨L x (r x a), ?_⟩
    change (L x (r x s) : ℚ) * coeff x a = _
    rw [hval, mul_div_cancel₀ _ (by exact_mod_cast hL x)]

/-- Saturating the spans of earlier germs gives successive quotients with one rational
coefficient on the support of the new generator. -/
private theorem free_of_germs {X M : Type u} {N : X → Type u}
    [TopologicalSpace X] [CompactSpace X] [AddCommGroup M] [∀ x, AddCommGroup (N x)]
    [∀ x, Module.Finite ℤ (N x)] [∀ x, Module.Free ℤ (N x)]
    (e : ∀ x, M →ₗ[ℤ] N x) (he : ∀ a b, IsOpen {x | e x a = e x b})
    (hzero : ∀ a, (∀ x, e x a = 0) → a = 0) :
    Module.Free ℤ M := by
  let I := (Ordinal.type (@WellOrderingRel M)).ToType
  let g : I ≃ M := wellEnumeration M
  let P (i : I) := Submodule.span ℤ (g '' Iic i)
  let Q (i : I) := Submodule.span ℤ (g '' Iio i)
  have hmono : Monotone P := fun i j hij => by
    exact Submodule.span_mono (image_mono (Iic_subset_Iic.mpr hij))
  have hsplit (i : I) : P i ≤ Q i ⊔ ℤ ∙ g i := by
    refine Submodule.span_le.mpr ?_
    rintro a ⟨j, hj, rfl⟩
    change j ≤ i at hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, hj, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
  have hQ (i : I) : Q i = ⨆ j : Iio i, P j := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro a ⟨j, hj, rfl⟩
      apply Submodule.mem_iSup_of_mem ⟨j, hj⟩
      exact Submodule.subset_span ⟨j, mem_Iic.mpr (le_refl j), rfl⟩
    · refine iSup_le fun j => ?_
      exact Submodule.span_mono (image_mono (fun k hk =>
        mem_Iio.mpr (lt_of_le_of_lt (mem_Iic.mp hk) j.2)))
  have hg (i : I) : g i ∈ P i := by
    exact Submodule.subset_span ⟨i, mem_Iic.mpr (le_refl i), rfl⟩
  have htotal : ⨆ i, germSpan e (P i) = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨i, rfl⟩ := g.surjective a
    apply Submodule.mem_iSup_of_mem i
    exact mem_germSpan.2 fun x =>
      (reducedEval_zero (e x) (P i) (g i)).2 ⟨1, one_ne_zero, g i, hg i, by simp⟩
  have hprev (i : I) : germSpan e (Q i) = ⨆ j : Iio i, germSpan e (P j) := by
    rw [hQ]
    exact germSpan_iSup he hzero _ (hmono.comp (Subtype.mono_coe _)).directed_le
  choose f hker hfree using fun i => free_of_germ_step he (Q i) (P i) (g i) (hsplit i)
  exact free_of_filtration (fun i => germSpan e (P i)) htotal f
    (fun i a => (hker i a).trans (by rw [hprev])) hfree

open CategoryTheory Opposite TopologicalSpace

private theorem sheaf_global_free (X : TopCat.{u}) [CompactSpace X]
    (S : X.Sheaf AddCommGrpCat.{u})
    (h : ∀ x : X, Module.Free ℤ (S.presheaf.stalk x) ∧ Module.Finite ℤ (S.presheaf.stalk x)) :
    Module.Free ℤ (S.presheaf.obj (op ⊤)) := by
  let (x : X) : Module.Free ℤ (S.presheaf.stalk x) := (h x).1
  let (x : X) : Module.Finite ℤ (S.presheaf.stalk x) := (h x).2
  let germ (x : X) : S.presheaf.obj (op ⊤) →ₗ[ℤ] S.presheaf.stalk x :=
    (S.presheaf.Γgerm x).hom.toIntLinearMap
  apply free_of_germs germ
  · intro a b
    rw [isOpen_iff_mem_nhds]
    intro x hx
    change S.presheaf.Γgerm x a = S.presheaf.Γgerm x b at hx
    obtain ⟨W, hxW, i, j, hW⟩ := S.presheaf.germ_eq x
      (Opens.mem_top x) (Opens.mem_top x) a b hx
    apply Filter.mem_of_superset (W.isOpen.mem_nhds hxW)
    intro y hy
    change S.presheaf.Γgerm y a = S.presheaf.Γgerm y b
    rw [← S.presheaf.Γgerm_res_apply (i := i) y hy a,
      ← S.presheaf.Γgerm_res_apply (i := j) y hy b, hW]
  · intro a ha
    refine TopCat.Presheaf.section_ext S ⊤ a 0 ?_
    intro x _
    change germ x a = germ x 0
    rw [ha x, map_zero]

end OMA.Mo75275

theorem OMA.solution : type_of% @OMA.S_mo_75275.main := by
  intro X _ S h
  exact OMA.Mo75275.sheaf_global_free X S h
