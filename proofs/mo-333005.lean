import OMAStatements.S_mo_333005
open OMA.S_mo_333005
open NumberField
open scoped IsMulCommutative
universe u

private lemma transfer_one_of_powers {G A : Type*} [Group G] [Finite G] [CommGroup A]
    {H : Subgroup G} (f : H →* A) (g : G)
    (h : ∀ (x : G) (n : ℕ) (hn : x⁻¹ * g ^ n * x ∈ H), f ⟨_, hn⟩ = 1) :
    f.transfer g = 1 := by
  classical
  let : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) :=
    Fintype.ofFinite _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  exact Finset.prod_eq_one fun q _ => h _ _ _

private lemma card_inertia_nf {k L : Type*} [Field k] [Field L] [NumberField k]
    [NumberField L] [Algebra k L] [IsGalois k L] (P : Ideal (𝓞 L)) [P.IsMaximal] :
    Nat.card (P.inertia Gal(L/k)) = P.ramificationIdx (𝓞 k) := by
  let p := P.under (𝓞 k)
  have : P.LiesOver p := ⟨rfl⟩
  have : p.IsMaximal := Ideal.IsMaximal.under (𝓞 k) P
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/k)) p P,
    Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/k)]

private lemma ring_smul_coe {k L : Type*} [Field k] [Field L] [NumberField L]
    [Algebra k L] (g : Gal(L/k)) (x : 𝓞 L) :
    ((g • x : 𝓞 L) : L) = g (x : L) := by
  rfl

private lemma restrict_inertia_nf {k E L : Type*} [Field k] [Field E] [Field L]
    [NumberField E] [NumberField L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Normal k E] (P : Ideal (𝓞 L)) (g : Gal(L/k))
    (hg : g ∈ P.inertia Gal(L/k)) :
    AlgEquiv.restrictNormalHom E g ∈ (P.under (𝓞 E)).inertia Gal(E/k) := by
  intro x
  change algebraMap (𝓞 E) (𝓞 L) (_ • x - x) ∈ P
  rw [map_sub]
  have h : algebraMap (𝓞 E) (𝓞 L) (AlgEquiv.restrictNormalHom E g • x) =
      g • algebraMap (𝓞 E) (𝓞 L) x := by
    apply Subtype.ext
    change algebraMap E L (↑(AlgEquiv.restrictNormalHom E g • x) : E) =
      ((g • algebraMap (𝓞 E) (𝓞 L) x : 𝓞 L) : L)
    rw [ring_smul_coe, ring_smul_coe]
    exact AlgEquiv.restrictNormal_commutes g E x
  rw [h]
  exact hg _

private lemma conjugate_inertia_nf {k L : Type*} [Field k] [Field L] [NumberField L]
    [Algebra k L] (P : Ideal (𝓞 L)) [P.IsMaximal] (g x : Gal(L/k))
    (hg : g ∈ P.inertia Gal(L/k)) (n : ℕ) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ x⁻¹ * g ^ n * x ∈ Q.inertia Gal(L/k) := by
  let f := MulSemiringAction.toRingHom (Gal(L/k)) (𝓞 L) x
  have hf : Function.Surjective f := fun y => ⟨x⁻¹ • y, by change x • (x⁻¹ • y) = y; simp⟩
  refine ⟨P.comap f, Ideal.comap_isMaximal_of_surjective f hf, ?_⟩
  intro y
  change f (_ • y - y) ∈ P
  rw [map_sub]
  change x • ((x⁻¹ * g ^ n * x) • y) - x • y ∈ P
  rw [← mul_smul]
  simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_smul]
  exact ((P.inertia Gal(L/k)).pow_mem hg n) (x • y)

private lemma transfer_finite {k L : Type u} [Field k] [Field L] [NumberField k]
    [NumberField L] [Algebra k L] [IsGalois k L] (K : IntermediateField k L)
    (HK : IntermediateField K L) [IsHilbertClassField K HK]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (g : Gal(L/k)) (hg : g ∈ P.inertia Gal(L/k)) :
    ambientTransfer K HK g = 1 := by
  apply transfer_one_of_powers
  intro x n hn
  obtain ⟨Q, hQ, hq⟩ := conjugate_inertia_nf P g x hg n
  let t := K.fixingSubgroupEquiv ⟨x⁻¹ * g ^ n * x, hn⟩
  have ht : t ∈ Q.inertia Gal(L/K) := by
    intro y
    exact hq y
  let q := Q.under (𝓞 HK)
  have : q.IsMaximal := Ideal.IsMaximal.under (𝓞 HK) Q
  have he : q.ramificationIdx (𝓞 K) = 1 := IsHilbertClassField.unramifiedFinite q
  have hc : Nat.card (q.inertia Gal(HK/K)) = 1 := (card_inertia_nf q).trans he
  have hs : Subsingleton (q.inertia Gal(HK/K)) := (Nat.card_eq_one_iff_unique.mp hc).1
  have hm := restrict_inertia_nf (E := HK) Q t ht
  have hh : (⟨AlgEquiv.restrictNormalHom HK t, hm⟩ : q.inertia Gal(HK/K)) = 1 :=
    Subsingleton.elim _ _
  exact congrArg Subtype.val hh

private lemma finite_of_inertia_le {k L : Type*} [Field k] [Field L] [NumberField k]
    [NumberField L] [Algebra k L] [IsGalois k L] (T : IntermediateField k L)
    (h : ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal], Q.inertia Gal(L/k) ≤ T.fixingSubgroup)
    (P : Ideal (𝓞 T)) [P.IsMaximal] : P.ramificationIdx (𝓞 k) = 1 := by
  obtain ⟨⟨Q, hQ, hQP⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
  have : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ
    (Ideal.ne_bot_of_liesOver_of_ne_bot (NeZero.ne P) Q)
  let f : Q.inertia Gal(L/k) ↪ Q.inertia Gal(L/T) :=
    ⟨fun g => ⟨T.fixingSubgroupEquiv ⟨g, h Q g.property⟩, fun y => g.property y⟩,
      fun a b hab => Subtype.ext (congrArg (fun z : Q.inertia Gal(L/T) =>
        ((T.fixingSubgroupEquiv.symm z.val : T.fixingSubgroup) : Gal(L/k))) hab)⟩
  have hi := Nat.card_le_card_of_injective f f.injective
  rw [card_inertia_nf Q, card_inertia_nf Q] at hi
  have hm : Q.ramificationIdx (𝓞 k) = P.ramificationIdx (𝓞 k) * Q.ramificationIdx (𝓞 T) :=
    Ideal.ramificationIdx_tower P Q
  rw [hm] at hi
  have hp := P.ramificationIdx_pos (𝓞 k)
  have hq := Q.ramificationIdx_pos (𝓞 T)
  exact le_antisymm (Nat.le_of_mul_le_mul_right (by simpa only [one_mul] using hi) hq) hp

private lemma real_of_unramified_embedding {k E : Type*} [Field k] [Field E]
    [Algebra k E] (h : IsUnramifiedAtInfinitePlaces k E) (φ : E →+* ℂ)
    (hφ : ComplexEmbedding.IsReal (φ.comp (algebraMap k E))) :
    ComplexEmbedding.IsReal φ := by
  by_contra hn
  have hc : ¬ InfinitePlace.IsUnramified k (InfinitePlace.mk φ) :=
    InfinitePlace.not_isUnramified_iff.mpr
      ⟨InfinitePlace.isComplex_mk_iff.mpr hn, by
        simpa only [InfinitePlace.comap_mk] using InfinitePlace.isReal_mk_iff.mpr hφ⟩
  exact hc (h.isUnramified _)

private lemma transfer_conjugation {k L : Type u} [Field k] [Field L] [NumberField k]
    [NumberField L] [Algebra k L] [IsGalois k L] (K : IntermediateField k L)
    (HK : IntermediateField K L) [IsHilbertClassField K HK]
    (φ : L →+* ℂ) (g : Gal(L/k)) (hg : ∀ y, φ (g y) = star (φ y)) :
    ambientTransfer K HK g = 1 := by
  have hg2 : g * g = 1 := by
    ext y
    apply φ.injective
    change φ (g (g y)) = φ y
    rw [hg, hg, star_star]
  have hp : ∀ n : ℕ, g ^ n = 1 ∨ g ^ n = g := by
    intro n
    induction n with
    | zero => exact Or.inl (pow_zero _)
    | succ n ih =>
      rcases ih with h | h
      · exact Or.inr (by rw [pow_succ, h, one_mul])
      · exact Or.inl (by rw [pow_succ, h, hg2])
  apply transfer_one_of_powers
  intro x n hn
  rcases hp n with he | ho
  · have hs : (⟨x⁻¹ * g ^ n * x, hn⟩ : K.fixingSubgroup) = 1 :=
      Subtype.ext (by simp [he])
    rw [hs, map_one]
  let t := K.fixingSubgroupEquiv ⟨x⁻¹ * g ^ n * x, hn⟩
  let ψ := φ.comp x.toRingEquiv.toRingHom
  have hψ : ∀ y, ψ (t y) = star (ψ y) := by
    intro y
    change φ (x ((x⁻¹ * g ^ n * x) y)) = star (φ (x y))
    rw [ho]
    change φ (x (x.symm (g (x y)))) = star (φ (x y))
    rw [x.apply_symm_apply, hg]
  have hreal : ComplexEmbedding.IsReal (ψ.comp (algebraMap K L)) := by
    apply ComplexEmbedding.isReal_iff.mpr
    ext y
    change star (ψ (algebraMap K L y)) = ψ (algebraMap K L y)
    rw [← hψ, t.commutes]
  have hr : ComplexEmbedding.IsReal (ψ.comp (algebraMap HK L)) := by
    apply real_of_unramified_embedding (k := K) IsHilbertClassField.unramifiedInfinite
    rwa [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  change AlgEquiv.restrictNormalHom HK t = 1
  ext y
  apply ψ.injective
  change ψ (algebraMap HK L ((t.restrictNormal HK) y)) =
    ψ (algebraMap HK L y)
  rw [AlgEquiv.restrictNormal_commutes, hψ]
  exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hr) y

private lemma infinite_of_conjugations {k L : Type*} [Field k] [Field L]
    [Algebra k L] [IsGalois k L] (T : IntermediateField k L)
    (h : ∀ (φ : L →+* ℂ) (g : Gal(L/k)), (∀ y, φ (g y) = star (φ y)) →
      g ∈ T.fixingSubgroup) : IsUnramifiedAtInfinitePlaces k T := by
  constructor
  intro w
  by_contra hw
  obtain ⟨hc, hr⟩ := InfinitePlace.not_isUnramified_iff.mp hw
  let φ := ComplexEmbedding.lift L w.embedding
  let : Algebra L ℂ := φ.toAlgebra
  let : Algebra k ℂ := (φ.comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L ℂ := IsScalarTower.of_algebraMap_eq' rfl
  have hre : ComplexEmbedding.IsReal (φ.comp (algebraMap k L)) := by
    have hcomp : φ.comp (algebraMap k L) = w.embedding.comp (algebraMap k T) := by
      apply RingHom.ext
      intro y
      change φ (algebraMap k L y) = w.embedding (algebraMap k T y)
      rw [IsScalarTower.algebraMap_apply k T L]
      exact ComplexEmbedding.lift_algebraMap_apply L _ _
    rw [hcomp]
    apply InfinitePlace.isReal_mk_iff.mp
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    exact hr
  let ψ : L →ₐ[k] ℂ :=
    { toRingHom := ComplexEmbedding.conjugate φ
      commutes' := fun x => RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hre) x }
  let g := ψ.restrictNormal' L
  have hg : ∀ y, φ (g y) = star (φ y) := by
    intro y
    exact ψ.restrictNormal_commutes L y
  have hgT := h φ g hg
  have he : ComplexEmbedding.IsReal w.embedding := by
    apply ComplexEmbedding.isReal_iff.mpr
    ext y
    have hy : g (algebraMap T L y) = algebraMap T L y := hgT y
    have hz := hg (algebraMap T L y)
    rw [hy] at hz
    rw [show φ (algebraMap T L y) = w.embedding y from ComplexEmbedding.lift_algebraMap_apply L _ _] at hz
    exact hz.symm
  exact (InfinitePlace.not_isReal_iff_isComplex.mpr hc) (InfinitePlace.isReal_iff.mpr he)

theorem OMA.solution : type_of% @OMA.S_mo_333005.main := by
  intro k L _ _ _ _ _ _ K Hk HK _ _
  classical
  let f := ambientTransfer K HK
  let T := IntermediateField.fixedField f.ker
  have hT : T.fixingSubgroup = f.ker := IntermediateField.fixingSubgroup_fixedField _
  let r : Gal(L/k) →* Gal(T/k) := AlgEquiv.restrictNormalHom T
  have hr : r.ker = f.ker := T.restrictNormalHom_ker.trans hT
  have hrs : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective L
  have hc : IsMulCommutative Gal(T/k) := by
    constructor
    constructor
    intro a b
    obtain ⟨x, rfl⟩ := hrs a
    obtain ⟨y, rfl⟩ := hrs b
    have h : (x * y) * (y * x)⁻¹ ∈ f.ker := by
      change f _ = 1
      simp [mul_comm (f x) (f y)]
    rw [← hr] at h
    change r _ = 1 at h
    simpa only [map_mul, map_inv, mul_inv_eq_one] using h
  have ha : IsAbelianGalois k T := IsAbelianGalois.mk
  have hf : ∀ (P : Ideal (𝓞 T)) [P.IsMaximal], P.ramificationIdx (𝓞 k) = 1 := by
    apply finite_of_inertia_le T
    rw [hT]
    intro Q hQ g hg
    exact transfer_finite K HK Q g hg
  have hi : IsUnramifiedAtInfinitePlaces k T := by
    apply infinite_of_conjugations T
    rw [hT]
    intro φ g hg
    exact transfer_conjugation K HK φ g hg
  obtain ⟨e⟩ := IsHilbertClassField.maximal (F := k) (E := Hk) T ha hf hi
  have hle : T ≤ Hk := by
    rw [← AlgHom.fieldRange_of_normal (Hk.val.comp e)]
    rintro x ⟨y, rfl⟩
    exact (e y).property
  have hk : (AlgEquiv.restrictNormalHom Hk : Gal(L/k) →* Gal(Hk/k)).ker ≤ f.ker := by
    rw [Hk.restrictNormalHom_ker, ← hT]
    exact IntermediateField.fixingSubgroup_antitone hle
  let s : Gal(L/k) →* Gal(Hk/k) := AlgEquiv.restrictNormalHom Hk
  refine ⟨MonoidHom.liftOfSurjective s (AlgEquiv.restrictNormalHom_surjective L) ⟨f, hk⟩, ?_⟩
  ext x
  simp [s, f]
