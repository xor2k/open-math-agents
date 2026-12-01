import OMAStatements.S_mo_418594
import Mathlib

open scoped BigOperators DirectSum
open MvPolynomial

namespace OMA.Mo418594

noncomputable section

variable {K : Type} [Field K] {n : ℕ}

private abbrev Poly (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

private abbrev Hom (K : Type) [Field K] (n : ℕ) := homogeneousSubmodule (Fin n) K

local instance : GradedAlgebra (Hom K n) := MvPolynomial.gradedAlgebra

private abbrev q (I : Ideal (Poly K n)) := Ideal.Quotient.mkₐ K I

private def piece (I : Ideal (Poly K n)) (k : ℕ) : Submodule K ((Poly K n) ⧸ I) :=
  ((Hom K n) k).map (q I).toLinearMap

private theorem mem_piece {I : Ideal (Poly K n)} {k : ℕ} {a : (Poly K n) ⧸ I} :
    a ∈ piece I k ↔ ∃ p : (Poly K n), p.IsHomogeneous k ∧ q I p = a := Iff.rfl

private instance (I : Ideal (Poly K n)) (k : ℕ) : Module.Finite K (piece I k) := by
  apply Module.Finite.of_fg
  exact (homogeneousSubmodule_fg (Fin n) K k).map (q I).toLinearMap

private theorem component_mul {a : (Poly K n)} {d : ℕ} (ha : a.IsHomogeneous d)
    (k : ℕ) (p : (Poly K n)) :
    homogeneousComponent k (a * p) =
      if d ≤ k then a * homogeneousComponent (k - d) p else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : (monomial m c : (Poly K n)).IsHomogeneous m.degree := isHomogeneous_monomial _ rfl
    rw [homogeneousComponent_of_mem (ha.mul hm), homogeneousComponent_of_mem hm]
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  | add p r hp hr =>
    rw [mul_add, map_add, hp, hr, map_add, mul_add]
    split_ifs <;> simp

private theorem component_span (I : Ideal (Poly K n)) (hI : I.IsHomogeneous (Hom K n))
    {a : (Poly K n)} {d k : ℕ} (ha : a.IsHomogeneous d) {p : (Poly K n)}
    (hp : p.IsHomogeneous k) (hm : p ∈ I ⊔ Ideal.span {a}) :
    ∃ r : (Poly K n), r.IsHomogeneous (k - d) ∧
      (d ≤ k → q I p = q I (a * r)) ∧ (k < d → q I p = 0) := by
  obtain ⟨i, hi, z, hz, rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have he := homogeneousComponent_eq_self hp
  rw [map_add, component_mul ha] at he
  have hi' : q I (homogeneousComponent k i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hI hi k)
  refine ⟨homogeneousComponent (k - d) r, homogeneousComponent_isHomogeneous _ _, ?_, ?_⟩
  · intro h
    rw [if_pos h] at he
    rw [← he, map_add, hi', zero_add]
  · intro h
    rw [if_neg (by omega), add_zero] at he
    rw [← he, hi']

-- Multiplication by a regular homogeneous element identifies the kernel of the next
-- quotient map with the degree-shifted piece.
private theorem piece_step (I : Ideal (Poly K n)) (hI : I.IsHomogeneous (Hom K n))
    {a : (Poly K n)} {d : ℕ} (ha : a.IsHomogeneous d)
    (hr : ∀ p : (Poly K n), a * p ∈ I → p ∈ I) (k : ℕ) :
    Module.finrank K (piece (I ⊔ Ideal.span {a}) k) +
      (if d ≤ k then Module.finrank K (piece I (k - d)) else 0) =
      Module.finrank K (piece I k) := by
  classical
  let J := I ⊔ Ideal.span {a}
  let l : (Poly K n) ⧸ I →ₐ[K] (Poly K n) ⧸ J := Ideal.Quotient.factorₐ K le_sup_left
  let π : piece I k →ₗ[K] piece J k :=
    (l.toLinearMap.domRestrict (piece I k)).codRestrict (piece J k) (by
      rintro ⟨x, hx⟩
      obtain ⟨p, hp, rfl⟩ := mem_piece.mp hx
      exact mem_piece.mpr ⟨p, hp, rfl⟩)
  have hπ : Function.Surjective π := by
    rintro ⟨x, hx⟩
    obtain ⟨p, hp, rfl⟩ := mem_piece.mp hx
    exact ⟨⟨q I p, mem_piece.mpr ⟨p, hp, rfl⟩⟩, rfl⟩
  have hh := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top] at hh
  change Module.finrank K (piece J k) + _ = _
  rw [← hh]
  congr 1
  by_cases h : d ≤ k
  · rw [if_pos h]
    let m : ((Poly K n) ⧸ I) →ₗ[K] (Poly K n) ⧸ I := Algebra.lmul K ((Poly K n) ⧸ I) (q I a)
    let μ : piece I (k - d) →ₗ[K] piece I k :=
      (m.domRestrict _).codRestrict _ (by
        rintro ⟨x, hx⟩
        obtain ⟨p, hp, rfl⟩ := mem_piece.mp hx
        refine mem_piece.mpr ⟨a * p, ?_, map_mul (q I) a p⟩
        have he : d + (k - d) = k := by omega
        exact he ▸ ha.mul hp)
    have hμ : Function.Injective μ := by
      apply (injective_iff_map_eq_zero μ).mpr
      rintro ⟨x, hx⟩ hx0
      obtain ⟨p, hp, rfl⟩ := mem_piece.mp hx
      apply Subtype.ext
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply hr
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul]
      exact congrArg Subtype.val hx0
    have hex : LinearMap.range μ = LinearMap.ker π := by
      ext x
      obtain ⟨p, hp, hpx⟩ := mem_piece.mp x.property
      change (∃ y, μ y = x) ↔ π x = 0
      have hmk : (π x).val = q J p := by
        change l x.val = _
        rw [← hpx]
        rfl
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩
        obtain ⟨r, hr', rfl⟩ := mem_piece.mp hy
        apply Subtype.ext
        change l (q I a * q I r) = 0
        rw [map_mul]
        have hz : l (q I a) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            ((le_sup_right : Ideal.span {a} ≤ J) (Ideal.subset_span (Set.mem_singleton a)))
        rw [hz, zero_mul]
      · intro hx
        have hmem : p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
          (hmk.symm.trans (congrArg Subtype.val hx))
        obtain ⟨r, hr', he, -⟩ := component_span I hI ha hp hmem
        refine ⟨⟨q I r, mem_piece.mpr ⟨r, hr', rfl⟩⟩, Subtype.ext ?_⟩
        change q I a * q I r = x.val
        rw [← map_mul, ← he h, hpx]
    rw [← hex]
    exact (LinearEquiv.ofInjective μ hμ).finrank_eq
  · rw [if_neg h]
    have hker : LinearMap.ker π = ⊥ := by
      apply bot_unique
      intro x hx
      obtain ⟨p, hp, hpx⟩ := mem_piece.mp x.property
      have hmk : (π x).val = q J p := by
        change l x.val = _
        rw [← hpx]
        rfl
      have hmem : p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
        (hmk.symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp hx)))
      obtain ⟨-, -, -, he⟩ := component_span I hI ha hp hmem
      exact (Submodule.mem_bot K).mpr (Subtype.ext (hpx.symm.trans (he (by omega))))
    rw [hker, finrank_bot]

private abbrev initialIdeal (f : Fin n → (Poly K n)) (t : ℕ) : Ideal (Poly K n) :=
  Ideal.ofList ((List.ofFn f).take t)

private theorem prefix_homogeneous {f : Fin n → (Poly K n)} {d : Fin n → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (t : ℕ) :
    (initialIdeal f t).IsHomogeneous (Hom K n) := by
  apply Ideal.homogeneous_span
  intro p hp
  obtain ⟨j, hj, hjp⟩ := List.mem_take_iff_getElem.mp hp
  have hj' : j < n := by simpa using (lt_of_lt_of_le hj (min_le_right _ _))
  rw [List.getElem_ofFn] at hjp
  exact ⟨d ⟨j, hj'⟩, hjp ▸ hf ⟨j, hj'⟩⟩

private theorem prefix_succ (f : Fin n → (Poly K n)) (i : Fin n) :
    initialIdeal f (i.val + 1) = initialIdeal f i.val ⊔ Ideal.span {f i} := by
  have hi : i.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [initialIdeal, List.take_succ_eq_append_getElem hi,
    Ideal.ofList_append, Ideal.ofList_singleton, List.getElem_ofFn, Fin.eta]

private theorem prefix_full (f : Fin n → (Poly K n)) :
    initialIdeal f n = Ideal.span (Set.range f) := by
  rw [initialIdeal, List.take_of_length_le (by simp)]
  exact congrArg Ideal.span (Set.ext (List.mem_ofFn' f))

private theorem prefix_regular (f : Fin n → (Poly K n))
    (hf : RingTheory.Sequence.IsWeaklyRegular (Poly K n) (List.ofFn f)) (i : Fin n) :
    ∀ p : (Poly K n), f i * p ∈ initialIdeal f i.val → p ∈ initialIdeal f i.val := by
  have h := hf.regular_mod_prev i.val (by simp)
  simp only [List.getElem_ofFn, Fin.eta] at h
  have he : (initialIdeal f i.val • ⊤ : Submodule (Poly K n) (Poly K n)) = initialIdeal f i.val := by
    rw [Ideal.smul_top_eq_map]
    simp
  rw [he] at h
  intro p hp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := initialIdeal f i.val)).mp
  apply h
  change f i • q (initialIdeal f i.val) p = f i • (0 : (Poly K n) ⧸ initialIdeal f i.val)
  rw [smul_zero]
  change q (initialIdeal f i.val) (f i) * q (initialIdeal f i.val) p = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

private abbrev powers (d : Fin n → ℕ) (i : Fin n) : (Poly K n) := X i ^ d i

private theorem mem_prefix_powers (d : Fin n → ℕ) (t : ℕ) (p : (Poly K n)) :
    p ∈ initialIdeal (powers d) t ↔
      ∀ m ∈ p.support, ∃ i : Fin n, i.val < t ∧ d i ≤ m i := by
  classical
  let s : Set (Fin n →₀ ℕ) := (fun i : Fin n => Finsupp.single i (d i)) '' {i | i.val < t}
  have he : {r : (Poly K n) | r ∈ (List.ofFn (powers d : Fin n → (Poly K n))).take t} =
      (fun m => monomial m (1 : K)) '' s := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, h⟩ := List.mem_take_iff_getElem.mp hx
      have hj' : j < n := by simpa using (lt_of_lt_of_le hj (min_le_right _ _))
      rw [List.getElem_ofFn, powers, X_pow_eq_monomial] at h
      exact ⟨Finsupp.single ⟨j, hj'⟩ (d ⟨j, hj'⟩),
        ⟨⟨j, hj'⟩, lt_of_lt_of_le hj (min_le_left _ _), rfl⟩, h⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      apply List.mem_take_iff_getElem.mpr
      refine ⟨i.val, lt_min hi (by simp), ?_⟩
      simp [powers, X_pow_eq_monomial]
  change p ∈ Ideal.span _ ↔ _
  rw [he, mem_ideal_span_monomial_image]
  simp [s, Finsupp.single_le_iff]

private theorem prefix_powers_regular (d : Fin n → ℕ) (i : Fin n) (p : (Poly K n))
    (hp : powers d i * p ∈ initialIdeal (powers d) i.val) :
    p ∈ initialIdeal (powers d) i.val := by
  classical
  rw [mem_prefix_powers] at hp ⊢
  intro m hm
  have hs : Finsupp.single i (d i) + m ∈ (powers d i * p : (Poly K n)).support := by
    simpa [mem_support_iff, powers, X_pow_eq_monomial] using (mem_support_iff.mp hm)
  obtain ⟨j, hj, hd⟩ := hp _ hs
  have hne : i ≠ j := by
    intro he
    subst j
    exact (Nat.lt_irrefl _) hj
  exact ⟨j, hj, by simpa [Finsupp.single_eq_of_ne (Ne.symm hne)] using hd⟩

-- The graded dimensions after each step depend only on the degrees of the sequence.
private theorem piece_compare {f : Fin n → (Poly K n)} {d : Fin n → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hr : RingTheory.Sequence.IsWeaklyRegular (Poly K n) (List.ofFn f)) :
    ∀ t ≤ n, ∀ k, Module.finrank K (piece (initialIdeal f t) k) =
      Module.finrank K (piece (initialIdeal (powers (K := K) d) t) k) := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro ht k
    let i : Fin n := ⟨t, by omega⟩
    have hs := piece_step (initialIdeal f t) (prefix_homogeneous hf t) (hf i)
      (prefix_regular f hr i) k
    have hp : ∀ j : Fin n, (powers d j : (Poly K n)).IsHomogeneous (d j) :=
      fun j => isHomogeneous_X_pow j (d j)
    have hs' := piece_step (initialIdeal (powers (K := K) d) t) (prefix_homogeneous hp t) (hp i)
      (prefix_powers_regular d i) k
    rw [← prefix_succ f i] at hs
    rw [← prefix_succ (powers (K := K) d) i] at hs'
    have h₁ := ih (by omega) k
    have h₂ := ih (by omega) (k - d i)
    simp only [i] at hs hs' h₂
    split_ifs at hs hs' <;> omega

private def quotientLift {M : Type} [AddCommGroup M] [Module K M] (I : Ideal (Poly K n))
    (f : (Poly K n) →ₗ[K] M) (hf : ∀ p ∈ I, f p = 0) : ((Poly K n) ⧸ I) →ₗ[K] M :=
  ((I.restrictScalars K).liftQ f (fun p hp => LinearMap.mem_ker.mpr (hf p hp))).comp
    (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap

private theorem quotientLift_mk {M : Type} [AddCommGroup M] [Module K M] (I : Ideal (Poly K n))
    (f : (Poly K n) →ₗ[K] M) (hf : ∀ p ∈ I, f p = 0) (p : (Poly K n)) :
    quotientLift I f hf (q I p) = f p := rfl

private def pieceMk (I : Ideal (Poly K n)) (k : ℕ) : (Hom K n) k →ₗ[K] piece I k :=
  ((q I).toLinearMap.domRestrict ((Hom K n) k)).codRestrict (piece I k)
    (fun p => mem_piece.mpr ⟨p, p.property, rfl⟩)

private def decomposeQ (I : Ideal (Poly K n)) (hI : I.IsHomogeneous (Hom K n)) :
    ((Poly K n) ⧸ I) →ₗ[K] ⨁ k : ℕ, ↥(piece I k) :=
  quotientLift (M := ⨁ k : ℕ, ↥(piece I k)) I
    ((DirectSum.lmap (pieceMk I)).comp (DirectSum.decomposeLinearEquiv (Hom K n)).toLinearMap)
    (by
      intro p hp
      apply DirectSum.ext_component K
      intro k
      apply Subtype.ext
      change q I ((DirectSum.decompose (Hom K n) p k).val) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hI.mem_iff.mp hp) k))

private theorem decomposeQ_mk (I : Ideal (Poly K n)) (hI : I.IsHomogeneous (Hom K n)) {k : ℕ}
    (p : (Hom K n) k) :
    decomposeQ I hI (q I p) =
      DirectSum.lof K ℕ (fun k => ↥(piece I k)) k (pieceMk I k p) := by
  rw [decomposeQ, quotientLift_mk]
  change DirectSum.lmap (pieceMk I) (DirectSum.decomposeLinearEquiv (Hom K n) (p : (Poly K n))) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lmap_lof]

private def assembleQ (I : Ideal (Poly K n)) :
    (⨁ k : ℕ, ↥(piece I k)) →ₗ[K] (Poly K n) ⧸ I :=
  DirectSum.toModule K ℕ _ fun k => (piece I k).subtype

private theorem assembleQ_bijective (I : Ideal (Poly K n)) (hI : I.IsHomogeneous (Hom K n)) :
    Function.Bijective (assembleQ I) := by
  have he : (decomposeQ I hI).comp (assembleQ I) = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro k
    apply LinearMap.ext
    intro x
    obtain ⟨p, hp, hpx⟩ := mem_piece.mp x.property
    have hx : x = pieceMk I k ⟨p, hp⟩ := Subtype.ext hpx.symm
    rw [hx]
    change decomposeQ I hI (assembleQ I (DirectSum.lof K ℕ _ k _)) = _
    rw [assembleQ, DirectSum.toModule_lof]
    exact decomposeQ_mk I hI (⟨p, hp⟩ : (Hom K n) k)
  refine ⟨?_, ?_⟩
  · have hl : Function.LeftInverse (decomposeQ I hI) (assembleQ I) :=
      fun x => DFunLike.congr_fun he x
    exact hl.injective
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
    refine ⟨∑ k ∈ Finset.range (p.totalDegree + 1),
      DirectSum.lof K ℕ (fun k => ↥(piece I k)) k
        (pieceMk I k ⟨homogeneousComponent k p, homogeneousComponent_mem k p⟩), ?_⟩
    rw [map_sum]
    simp only [assembleQ, DirectSum.toModule_lof, Submodule.subtype_apply]
    change (∑ k ∈ Finset.range (p.totalDegree + 1), q I (homogeneousComponent k p)) = q I p
    rw [← map_sum, sum_homogeneousComponent]

private def assembleEquiv (I : Ideal (Poly K n)) (hI : I.IsHomogeneous (Hom K n)) :
    (⨁ k : ℕ, ↥(piece I k)) ≃ₗ[K] (Poly K n) ⧸ I :=
  LinearEquiv.ofBijective (assembleQ I) (assembleQ_bijective I hI)

private theorem assembleEquiv_lof (I : Ideal (Poly K n)) (hI : I.IsHomogeneous (Hom K n)) (k : ℕ)
    (p : piece I k) :
    assembleEquiv I hI (DirectSum.lof K ℕ (fun k => ↥(piece I k)) k p) = p.val :=
  DirectSum.toModule_lof _ _ _

private def quotientEquiv {I J : Ideal (Poly K n)} (hI : I.IsHomogeneous (Hom K n)) (hJ : J.IsHomogeneous (Hom K n))
    (h : ∀ k, Module.finrank K (piece I k) = Module.finrank K (piece J k)) :
    ((Poly K n) ⧸ I) ≃ₗ[K] (Poly K n) ⧸ J :=
  ((assembleEquiv I hI).symm.trans
    (DirectSum.congrLinearEquiv fun k => LinearEquiv.ofFinrankEq _ _ (h k))).trans
      (assembleEquiv J hJ)

private theorem quotientEquiv_mem_piece {I J : Ideal (Poly K n)}
    (hI : I.IsHomogeneous (Hom K n)) (hJ : J.IsHomogeneous (Hom K n))
    (h : ∀ k, Module.finrank K (piece I k) = Module.finrank K (piece J k))
    {k : ℕ} {a : (Poly K n) ⧸ I} (ha : a ∈ piece I k) :
    quotientEquiv hI hJ h a ∈ piece J k := by
  let x : piece I k := ⟨a, ha⟩
  have he := assembleEquiv_lof I hI k x
  change _ = a at he
  rw [← he]
  change assembleEquiv J hJ ((DirectSum.congrLinearEquiv _)
    ((assembleEquiv I hI).symm (assembleEquiv I hI _))) ∈ _
  rw [LinearEquiv.symm_apply_apply, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof,
    assembleEquiv_lof]
  exact Subtype.property _

private abbrev Box (d : Fin n → ℕ) := {m : Fin n →₀ ℕ // ∀ i, m i < d i}

private def boxEquiv (d : Fin n → ℕ) : Box d ≃ (∀ i, Fin (d i)) where
  toFun m i := ⟨m.val i, m.property i⟩
  invFun v := ⟨Finsupp.equivFunOnFinite.symm (fun i => (v i).val), fun i => (v i).isLt⟩
  left_inv _ := Subtype.ext (Finsupp.ext (fun _ => rfl))
  right_inv _ := funext (fun _ => Fin.ext rfl)

private theorem mem_full_powers (d : Fin n → ℕ) (p : (Poly K n)) :
    p ∈ initialIdeal (powers d) n ↔ ∀ m : Box d, coeff m.val p = 0 := by
  classical
  rw [mem_prefix_powers]
  constructor
  · intro hp m
    by_contra hm
    obtain ⟨i, -, hi⟩ := hp _ (mem_support_iff.mpr hm)
    exact (not_le_of_gt (m.property i)) hi
  · intro hp m hm
    by_contra h
    push Not at h
    exact (mem_support_iff.mp hm) (hp ⟨m, fun i => h i i.isLt⟩)

private def powerCoeffs (d : Fin n → ℕ) : (Poly K n) →ₗ[K] Box d →₀ K :=
  (Finsupp.lcomapDomain Subtype.val Subtype.val_injective).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

private theorem powerCoeffs_apply (d : Fin n → ℕ) (p : (Poly K n)) (m : Box d) :
    powerCoeffs d p m = coeff m.val p := rfl

private def powersQuotientEquiv (d : Fin n → ℕ) :
    ((Poly K n) ⧸ initialIdeal (powers d) n) ≃ₗ[K] Box d →₀ K := by
  let I : Ideal (Poly K n) := initialIdeal (powers d) n
  let L : ((Poly K n) ⧸ I) →ₗ[K] Box d →₀ K := quotientLift I (powerCoeffs d) (by
    intro p hp
    ext m
    exact (mem_full_powers d p).mp hp m)
  have he (m : Box d) : L (q I (monomial m.val 1)) = Finsupp.single m 1 := by
    rw [quotientLift_mk]
    ext v
    rw [powerCoeffs_apply, coeff_monomial, Finsupp.single_apply]
    simp [Subtype.ext_iff]
  apply LinearEquiv.ofBijective L
  constructor
  · apply (injective_iff_map_eq_zero L).mpr
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
    intro hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (mem_full_powers d p).mpr
    intro m
    exact DFunLike.congr_fun (by simpa only [quotientLift_mk] using hx) m
  · intro c
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero L⟩
    | add f g hf hg =>
      obtain ⟨p, rfl⟩ := hf
      obtain ⟨r, rfl⟩ := hg
      exact ⟨p + r, map_add L p r⟩
    | single m c =>
      refine ⟨c • q I (monomial m.val 1), ?_⟩
      rw [map_smul, he, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem powersQuotientEquiv_symm_single (d : Fin n → ℕ) (m : Box d) :
    (powersQuotientEquiv (K := K) d).symm (Finsupp.single m 1) =
      q (initialIdeal (powers d) n) (monomial m.val 1) := by
  apply (powersQuotientEquiv d).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = powerCoeffs d (monomial m.val 1)
  ext v
  rw [powerCoeffs_apply, coeff_monomial, Finsupp.single_apply]
  simp [Subtype.ext_iff]

-- The quotient by the pure powers has one basis vector for each bounded exponent.
-- Transport these vectors degree by degree to obtain homogeneous lifts.
private theorem homogeneous_lifts {f : Fin n → (Poly K n)} {d : Fin n → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hr : RingTheory.Sequence.IsWeaklyRegular (Poly K n) (List.ofFn f)) :
    ∃ b : Box d → (Poly K n), (∀ j, (b j).IsHomogeneous j.val.degree) ∧
      ∃ B : Module.Basis (Box d) K ((Poly K n) ⧸ initialIdeal f n),
        ∀ j, B j = q (initialIdeal f n) (b j) := by
  let I := initialIdeal (powers (K := K) d) n
  let J := initialIdeal f n
  have hI : I.IsHomogeneous (Hom K n) := prefix_homogeneous (fun i => isHomogeneous_X_pow i (d i)) n
  have hJ : J.IsHomogeneous (Hom K n) := prefix_homogeneous hf n
  have h (k : ℕ) : Module.finrank K (piece I k) = Module.finrank K (piece J k) :=
    (piece_compare hf hr n le_rfl k).symm
  let E := quotientEquiv hI hJ h
  let B : Module.Basis (Box d) K ((Poly K n) ⧸ J) :=
    Finsupp.basisSingleOne.map ((powersQuotientEquiv d).symm.trans E)
  have hB (j : Box d) : B j ∈ piece J j.val.degree := by
    change E ((powersQuotientEquiv d).symm (Finsupp.single j 1)) ∈ _
    rw [powersQuotientEquiv_symm_single]
    exact quotientEquiv_mem_piece hI hJ h
      (mem_piece.mpr ⟨monomial j.val 1, isHomogeneous_monomial _ rfl, rfl⟩)
  choose b hb hq using fun j => mem_piece.mp (hB j)
  exact ⟨b, hb, B, fun j => (hq j).symm⟩

-- Reduction modulo the first element detects the constant coefficient. Regularity
-- then allows cancellation of that element from the remaining relation.
private theorem independent_powers {A Q ι : Type} [CommRing A] [CommRing Q]
    [Algebra K A] [Algebra K Q] (π : A →ₐ[K] Q) (a : A)
    (ha : π a = 0) (hreg : Function.Injective fun x : A => a * x)
    (v : ι → A) (hv : LinearIndependent K (fun j => π (v j))) :
    LinearIndependent K (fun p : ℕ × ι => a ^ p.1 * v p.2) := by
  classical
  let L : (ι →₀ K) →ₗ[K] A := Finsupp.linearCombination K v
  have hL (c : ι →₀ K) :
      π (L c) = Finsupp.linearCombination K (fun j => π (v j)) c := by
    exact Finsupp.apply_linearCombination K π.toLinearMap v c
  have aux (N : ℕ) (u : ℕ → ι →₀ K)
      (hu : ∑ k ∈ Finset.range N, a ^ k * L (u k) = 0) :
      ∀ k < N, u k = 0 := by
    induction N generalizing u with
    | zero => omega
    | succ N ih =>
      rw [Finset.sum_range_succ'] at hu
      have hzero : u 0 = 0 := by
        apply linearIndependent_iff.mp hv
        rw [← hL]
        have hπ := congrArg π hu
        simpa [map_add, map_sum, map_mul, ha] using hπ
      simp only [hzero, pow_zero, map_zero, mul_zero, add_zero] at hu
      have hs : ∑ k ∈ Finset.range N, a ^ k * L (u (k + 1)) = 0 := by
        apply hreg
        change a * (∑ k ∈ Finset.range N, a ^ k * L (u (k + 1))) = a * 0
        rw [mul_zero, Finset.mul_sum]
        simpa only [pow_succ', mul_assoc] using hu
      intro k hk
      cases k with
      | zero => exact hzero
      | succ k => exact ih (fun i => u (i + 1)) hs k (by omega)
  rw [linearIndependent_iff]
  intro c hc
  let U := c.curry
  let N := U.support.sup id + 1
  have hN : U.support ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hs : ∑ k ∈ Finset.range N, a ^ k * L (U k) = 0 := by
    rw [← Finsupp.sum_of_support_subset U hN (fun k l => a ^ k * L l) (by simp)]
    have he (k : ℕ) (l : ι →₀ K) :
        a ^ k * L l = l.sum (fun j r => r • (a ^ k * v j)) := by
      simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    simp_rw [he]
    rw [Finsupp.sum_curry_index]
    exact hc
  ext ⟨k, j⟩
  have hz : U k = 0 := by
    by_cases hk : k < N
    · exact aux N U hs k hk
    · exact Finsupp.notMem_support_iff.mp (fun hm => hk (Finset.mem_range.mp (hN hm)))
  change U k j = 0
  rw [hz, Finsupp.zero_apply]

private theorem independent_sequence {ι : Type} (b : ι → (Poly K n)) (m : ℕ)
    (f : Fin m → (Poly K n)) (I : Ideal (Poly K n))
    (hr : ∀ (i : Fin m) (p : (Poly K n)),
      f i * p ∈ I ⊔ Ideal.ofList ((List.ofFn f).take i.val) →
        p ∈ I ⊔ Ideal.ofList ((List.ofFn f).take i.val))
    (hb : LinearIndependent K (fun j => q (I ⊔ Ideal.ofList (List.ofFn f)) (b j))) :
    LinearIndependent K
      (fun p : (Fin m → ℕ) × ι => q I ((∏ i, f i ^ p.1 i) * b p.2)) := by
  classical
  induction m generalizing I with
  | zero =>
    let e : ((Fin 0 → ℕ) × ι) ≃ ι :=
      ⟨Prod.snd, fun j => (Fin.elim0, j),
        fun p => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
    have hi : I ⊔ Ideal.ofList (List.ofFn f) = I := by simp
    rw [hi] at hb
    refine (linearIndependent_equiv' e ?_).mpr hb
    funext p
    simp [e]
  | succ m ih =>
    let g : Fin m → (Poly K n) := fun i => f i.succ
    let J := I ⊔ Ideal.span {f 0}
    have htake (i : Fin m) :
        J ⊔ Ideal.ofList ((List.ofFn g).take i.val) =
          I ⊔ Ideal.ofList ((List.ofFn f).take i.succ.val) := by
      change J ⊔ Ideal.ofList ((List.ofFn g).take i.val) =
        I ⊔ Ideal.ofList ((List.ofFn f).take (i.val + 1))
      rw [List.ofFn_succ, List.take_succ_cons, Ideal.ofList_cons, ← sup_assoc]
    have htail (i : Fin m) (p : (Poly K n))
        (hp : g i * p ∈ J ⊔ Ideal.ofList ((List.ofFn g).take i.val)) :
        p ∈ J ⊔ Ideal.ofList ((List.ofFn g).take i.val) := by
      rw [htake] at hp ⊢
      exact hr i.succ p hp
    have hb' : LinearIndependent K (fun j => q (J ⊔ Ideal.ofList (List.ofFn g)) (b j)) := by
      have he : J ⊔ Ideal.ofList (List.ofFn g) = I ⊔ Ideal.ofList (List.ofFn f) := by
        rw [List.ofFn_succ, Ideal.ofList_cons, ← sup_assoc]
      rw [he]
      exact hb
    let π : (Poly K n) ⧸ I →ₐ[K] (Poly K n) ⧸ J := Ideal.Quotient.factorₐ K le_sup_left
    have hπ : π (q I (f 0)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : Ideal.span {f 0} ≤ J) (Ideal.subset_span (Set.mem_singleton _)))
    have hreg : Function.Injective fun x : (Poly K n) ⧸ I => q I (f 0) * x := by
      apply (injective_iff_map_eq_zero (Algebra.lmul K ((Poly K n) ⧸ I) (q I (f 0)))).mpr
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
      change q I (f 0) * q I p = 0 → q I p = 0
      rw [← map_mul]
      simp only [q, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      simpa using hr 0 p
    have ht := ih g J htail hb'
    have hpow := independent_powers π (q I (f 0)) hπ hreg
      (fun p : (Fin m → ℕ) × ι => q I ((∏ i, g i ^ p.1 i) * b p.2)) (by exact ht)
    let e : (ℕ × ((Fin m → ℕ) × ι)) ≃ ((Fin (m + 1) → ℕ) × ι) :=
      { toFun := fun p => (Fin.cons p.1 p.2.1, p.2.2)
        invFun := fun p => (p.1 0, (fun i => p.1 i.succ), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => Prod.ext (Fin.cons_self_tail p.1) rfl }
    refine (linearIndependent_equiv' e ?_).mp hpow
    funext ⟨k, v, j⟩
    simp [e, g, Fin.prod_univ_succ, mul_assoc]

private theorem independent_products {ι : Type} (b : ι → (Poly K n)) {f : Fin n → (Poly K n)}
    (hr : RingTheory.Sequence.IsWeaklyRegular (Poly K n) (List.ofFn f))
    (hb : LinearIndependent K (fun j => q (initialIdeal f n) (b j))) :
    LinearIndependent K (fun p : (Fin n → ℕ) × ι => (∏ i, f i ^ p.1 i) * b p.2) := by
  apply LinearIndependent.of_comp (q (⊥ : Ideal (Poly K n))).toLinearMap
  apply independent_sequence b n f ⊥
  · intro i p hp
    simpa only [bot_sup_eq] using prefix_regular f hr i p (by simpa only [bot_sup_eq] using hp)
  · rw [bot_sup_eq]
    have he : initialIdeal f n = Ideal.ofList (List.ofFn f) := by
      rw [initialIdeal, List.take_of_length_le (by simp)]
    rw [← he]
    exact hb

-- After taking the component of a homogeneous relation, every multiplier has
-- smaller degree because each generator has positive degree.
private theorem span_lifts {ι : Type} [Fintype ι] {f : Fin n → (Poly K n)} {d : Fin n → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i)
    (b : ι → (Poly K n)) (w : ι → ℕ) (hb : ∀ j, (b j).IsHomogeneous (w j))
    (B : Module.Basis ι K ((Poly K n) ⧸ initialIdeal f n))
    (hB : ∀ j, B j = q (initialIdeal f n) (b j)) :
    Submodule.span (Algebra.adjoin K (Set.range f)) (Set.range b) = ⊤ := by
  classical
  let S := Algebra.adjoin K (Set.range f)
  let W := Submodule.span S (Set.range b)
  let I := initialIdeal f n
  have hI : I.IsHomogeneous (Hom K n) := prefix_homogeneous hf n
  have hgen (j : ι) : b j ∈ W := Submodule.subset_span (Set.mem_range_self j)
  have hl (k : ℕ) : ∀ p : (Poly K n), p.IsHomogeneous k → p ∈ W := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hp
      let t := ∑ j, B.repr (q I p) j • b j
      let r := homogeneousComponent k t
      have htq : q I t = q I p := by
        simp only [t, map_sum, map_smul]
        simpa only [hB] using B.sum_repr (q I p)
      have hr : r ∈ W := by
        change homogeneousComponent k (∑ j, B.repr (q I p) j • b j) ∈ W
        rw [map_sum]
        apply Submodule.sum_mem
        intro j hj
        rw [map_smul, homogeneousComponent_of_mem (hb j)]
        apply (W.restrictScalars K).smul_mem
        split_ifs
        · exact hgen j
        · exact W.zero_mem
      have ht : p - t ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
        change q I (p - t) = 0
        rw [map_sub, htq, sub_self])
      have hpr : p - r ∈ I := by
        have h := homogeneousComponent_mem_of_mem hI ht k
        rw [map_sub, homogeneousComponent_eq_self hp] at h
        exact h
      rw [show I = Ideal.span (Set.range f) from prefix_full f] at hpr
      obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hpr
      have he := congrArg (homogeneousComponent k) hu
      rw [map_sum, homogeneousComponent_eq_self
        (hp.sub (homogeneousComponent_isHomogeneous k t))] at he
      have hpr' : p - r ∈ W := by
        rw [← he]
        apply Submodule.sum_mem
        intro i hi
        rw [mul_comm (u i), component_mul (hf i)]
        split_ifs with h
        · have hs : homogeneousComponent (k - d i) (u i) ∈ W :=
            ih _ (by have := hd i; omega) _ (homogeneousComponent_isHomogeneous _ _)
          let z : S := ⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
          exact W.smul_mem z hs
        · exact W.zero_mem
      simpa only [sub_add_cancel] using W.add_mem hpr' hr
  apply top_unique
  intro p _
  rw [← sum_homogeneousComponent p]
  exact W.sum_mem fun k _ => hl k _ (homogeneousComponent_isHomogeneous _ _)

private theorem independent_lifts {A ι : Type} [CommRing A] [Algebra K A] {m : ℕ}
    {f : Fin m → A} (b : ι → A)
    (h : LinearIndependent K (fun p : (Fin m → ℕ) × ι => (∏ i, f i ^ p.1 i) * b p.2)) :
    LinearIndependent (Algebra.adjoin K (Set.range f)) b := by
  classical
  let z (m : Fin m →₀ ℕ) : A := ∏ i, f i ^ m i
  have hz : LinearIndependent K (fun p : (Fin m →₀ ℕ) × ι => z p.1 * b p.2) :=
    (linearIndependent_equiv (Equiv.prodCongr Finsupp.equivFunOnFinite (Equiv.refl ι))).mpr h
  have he (m : Fin m →₀ ℕ) (r : K) :
      aeval f (monomial m r) = r • z m := by
    rw [aeval_monomial, Algebra.smul_def]
    dsimp only [z]
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (by simp)]
  rw [linearIndependent_iff']
  intro s g hg
  have hsurj (j : ι) : ∃ c : Poly K m, aeval f c = (g j).val := by
    have hm : (g j).val ∈ (aeval (R := K) f).range := by
      rw [aeval_range]
      exact (g j).property
    exact hm
  choose c hc using hsurj
  let M := s.biUnion fun j => (c j).support
  have hsub {j : ι} (hj : j ∈ s) : (c j).support ⊆ M :=
    fun m hm => Finset.mem_biUnion.mpr ⟨j, hj, hm⟩
  have hex (j : ι) (hj : j ∈ s) : (g j).val = ∑ m ∈ M, coeff m (c j) • z m := by
    rw [← hc j]
    conv_lhs => rw [(c j).as_sum, map_sum]
    simp_rw [he]
    apply Finset.sum_subset (hsub hj)
    intro m _ hm
    rw [notMem_support_iff.mp hm, zero_smul]
  have hrel : ∑ p ∈ M ×ˢ s, coeff p.1 (c p.2) • (z p.1 * b p.2) = 0 := by
    rw [Finset.sum_product, Finset.sum_comm]
    calc
      _ = ∑ j ∈ s, (g j).val * b j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hex j hj, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Algebra.smul_def, mul_assoc]
      _ = 0 := hg
  intro j hj
  apply Subtype.ext
  change (g j).val = 0
  rw [hex j hj]
  apply Finset.sum_eq_zero
  intro m hm
  have h0 := linearIndependent_iff'.mp hz (M ×ˢ s)
    (fun p => coeff p.1 (c p.2)) hrel (m, j) (Finset.mem_product.mpr ⟨hm, hj⟩)
  rw [h0, zero_smul]

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem finrank_fraction (f : Fin n → Poly K n) :
    Module.finrank
        (IntermediateField.adjoin K
          (Set.range fun i => algebraMap (Poly K n) (FractionRing (Poly K n)) (f i)))
        (FractionRing (Poly K n)) =
      Module.finrank (Algebra.adjoin K (Set.range f)) (Poly K n) := by
  let F := FractionRing (Poly K n)
  let S := Algebra.adjoin K (Set.range f)
  let ψ : Poly K n →ₐ[K] F := IsScalarTower.toAlgHom K (Poly K n) F
  let T := Set.range (ψ ∘ f)
  let U := Algebra.adjoin K T
  let E := IntermediateField.adjoin K T
  have hmap : S.map ψ = U := by
    change (Algebra.adjoin K (Set.range f)).map ψ = Algebra.adjoin K (Set.range (ψ ∘ f))
    rw [Set.range_comp, Algebra.adjoin_image]
  let e : S ≃ₐ[K] U :=
    (S.equivMapOfInjective ψ (IsFractionRing.injective _ _)).trans
      (Subalgebra.equivOfEq _ _ hmap)
  have he : Module.finrank S F = Module.finrank U F :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F)
      (RingHom.ext fun _ => rfl)
  calc
    Module.finrank E F = Module.finrank U F := IsFractionRing.finrank_right_eq U E F
    _ = Module.finrank S F := he.symm
    _ = Module.finrank S (Poly K n) := (IsFractionRing.finrank_left_eq S (Poly K n) F).symm

end

end OMA.Mo418594

open OMA.Mo418594 in
theorem OMA.solution : type_of% @OMA.S_mo_418594.main := by
  classical
  intro K _ n f d hf hd hr _
  let : Fintype (Box d) := Fintype.ofEquiv _ (boxEquiv d).symm
  obtain ⟨b, hb, B, hB⟩ := homogeneous_lifts hf hr.toIsWeaklyRegular
  have hB' : LinearIndependent K (fun j => q (initialIdeal f n) (b j)) := by
    simpa only [← hB] using B.linearIndependent
  have hi := independent_lifts b (independent_products b hr.toIsWeaklyRegular hB')
  have hs := span_lifts hf hd b (fun j => j.val.degree) hb B hB
  let b' := Module.Basis.mk hi (ge_of_eq hs)
  rw [finrank_fraction f, Module.finrank_eq_card_basis b', Fintype.card_congr (boxEquiv d),
    Fintype.card_pi]
  simp
