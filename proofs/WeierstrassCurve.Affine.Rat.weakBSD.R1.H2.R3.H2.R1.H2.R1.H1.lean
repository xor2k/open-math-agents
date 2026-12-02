import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
Restriction preserves local triviality under the equivariant identification of geometric points.
-/

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

namespace OMA.RestrictionSha

section Cohomology

universe u v

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

-- adapted from `dict_iCycles_injective` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem iCycles_injective.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) :
    Function.Injective (C.iCycles i) := by
  let e := Limits.IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (C.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (C.d i (i + 1))) = C.iCycles i :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ Limits.WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = C.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

-- adapted from `dict_d_iCycles` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem d_iCycles_apply.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (z : C.cycles i) : C.d i (i + 1) (C.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (C.iCycles_d i (i + 1)) z

-- adapted from `dict_iCycles_toCycles` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem iCycles_toCycles_apply.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (b : C.X i) : C.iCycles (i + 1) (C.toCycles i (i + 1) b) = C.d i (i + 1) b :=
  ConcreteCategory.congr_hom (C.toCycles_i i (i + 1)) b

-- adapted from `dict_homologyπ_toCycles` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem homologyπ_toCycles_apply.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (b : C.X i) : C.homologyπ (i + 1) (C.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ i (i + 1)) b

-- adapted from `dict_surj_aux` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem homologyπ_surjective_of_cokernel.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (e' : C.homology (i + 1) ≅ TopModuleCat.coker (C.toCycles i (i + 1)))
    (he' : CategoryStruct.comp (C.homologyπ (i + 1)) e'.hom =
      TopModuleCat.cokerπ (C.toCycles i (i + 1))) :
    Function.Surjective (C.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (C.homologyπ (i + 1) z) = e'.hom x :=
    (ConcreteCategory.congr_hom he' z).trans hz
  calc C.homologyπ (i + 1) z = e'.inv (e'.hom (C.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

-- adapted from `dict_zero_aux` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_boundary_of_cokernel.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (e' : C.homology (i + 1) ≅ TopModuleCat.coker (C.toCycles i (i + 1)))
    (he' : CategoryStruct.comp (C.homologyπ (i + 1)) e'.hom =
      TopModuleCat.cokerπ (C.toCycles i (i + 1)))
    (z : C.cycles (i + 1)) (h : C.homologyπ (i + 1) z = 0) :
    ∃ b : C.X i, C.toCycles i (i + 1) b = z := by
  have h1 : (C.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (C.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (C.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

-- adapted from `dict_homologyπ_surjective` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem homologyπ_surjective_succ.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) :
    Function.Surjective (C.homologyπ (i + 1)) :=
  homologyπ_surjective_of_cokernel C i _
    (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (C.homologyIsCokernel i (i + 1) (by simp))
      (TopModuleCat.isColimitCoker (C.toCycles i (i + 1))) Limits.WalkingParallelPair.one)

-- adapted from `dict_exists_toCycles_of_homologyπ_eq_zero` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_boundary_of_homologyπ_eq_zero.{w}
    (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) (z : C.cycles (i + 1))
    (h : C.homologyπ (i + 1) z = 0) : ∃ b : C.X i, C.toCycles i (i + 1) b = z :=
  exists_boundary_of_cokernel C i _
    (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (C.homologyIsCokernel i (i + 1) (by simp))
      (TopModuleCat.isColimitCoker (C.toCycles i (i + 1))) Limits.WalkingParallelPair.one) z h

-- adapted from `dict_inv₀` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem equivariant_cochain₀ (X : TopRep k G) (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

-- adapted from `dict_inv₁` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem equivariant_cochain₁ (X : TopRep k G) (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

-- adapted from `dict_d₀_apply` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem homogeneous_d₀ (X : TopRep k G) (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

-- adapted from `dict_d₁_apply` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem homogeneous_d₁ (X : TopRep k G) (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

-- adapted from `dict_cochain_eq` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem cochain₁_eq_sub {X : TopRep k G} (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      ((homogeneousCochains X).iCycles 1 z).1 1 y -
        ((homogeneousCochains X).iCycles 1 z).1 1 x := by
  have h := d_iCycles_apply (homogeneousCochains X) 1 z
  have h2 := homogeneous_d₁ X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  exact (sub_eq_zero.mp h2.symm)

-- adapted from `dict_inhom_cocyclesMap` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem inhomogeneous_restrict {X : TopRep k G} (φ : H →ₜ* G) (z : cocycles X 1) (τ : H) :
    ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
      (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ =
      ((homogeneousCochains X).iCycles 1 z).1 1 (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]

-- adapted from `dict_surjective` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem π_surjective_one (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective_succ (homogeneousCochains X) 0 x

-- adapted from `dict_mul` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem cocycle_mul {X : TopRep k G} (z : cocycles X 1) (σ τ : G) :
    ((homogeneousCochains X).iCycles 1 z).1 1 (σ * τ) =
      ((homogeneousCochains X).iCycles 1 z).1 1 σ +
        X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ) := by
  have h1 := cochain₁_eq_sub z σ (σ * τ)
  have h2 := equivariant_cochain₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  rw [h2]
  abel

-- adapted from `dict_principal_of_zero` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem principal_of_π_eq_zero {X : TopRep k G} (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_boundary_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles_apply _ 0 b
  have h2 := equivariant_cochain₀ X b σ σ
  rw [inv_mul_cancel] at h2
  rw [h1, h2]
  exact homogeneous_d₀ X b 1 σ

-- adapted from `dict_zero_of_principal` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem π_eq_zero_of_principal {X : TopRep k G} (z : cocycles X 1) (a : X)
    (h : ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a) : π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show ((homogeneousCochains X).iCycles 1 z).1 1 σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles_apply (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain₁_eq_sub z x y, h, h]
    refine (homogeneous_d₀ X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles_apply _ 0 b

-- adapted from `dict_res_zero_iff` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem restriction_zero_iff {X : TopRep k G} (φ : H →ₜ* G) (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0 ↔
      ∃ a : X, ∀ τ : H, ((homogeneousCochains X).iCycles 1 z).1 1 (φ τ) = X.ρ (φ τ) a - a := by
  have hmap : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
    ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z
  rw [hmap]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := principal_of_π_eq_zero _ h
    exact ⟨a, fun τ ↦ (inhomogeneous_restrict φ z τ).symm.trans (ha τ)⟩
  · rintro ⟨a, ha⟩
    exact π_eq_zero_of_principal _ a fun τ ↦ (inhomogeneous_restrict φ z τ).trans (ha τ)

-- adapted from `dict_map` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem map_cocycle {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G)
    (f : res (φ : H →* G) X ⟶ Y) (z : cocycles X 1) :
    ∃ z' : cocycles Y 1, π Y 1 z' = ContinuousCohomology.map φ f 1 (π X 1 z) ∧
      ∀ τ : H, ((homogeneousCochains Y).iCycles 1 z').1 1 τ =
        f.hom (((homogeneousCochains X).iCycles 1 z).1 1 (φ τ)) := by
  refine ⟨cocyclesMap φ f 1 z, (ConcreteCategory.congr_hom (π_map φ f 1) z).symm,
    fun τ ↦ ?_⟩
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show f.hom (((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ)) = _
  rw [map_one]

end Cohomology

-- adapted from `theta_map_spec` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_equivariant_closure_embedding {K V : Type} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x

-- adapted from `loct_exists_algEquiv_of_ringHom` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_algEquiv_of_embeddings {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Normal K L] (f g : L →+* M)
    (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

-- adapted from `loct_exists_galois_of_ringHom` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_galois_of_embeddings {K M : Type} [Field K] [Field M]
    (f g : AlgebraicClosure K →+* M)
    (hfg : ∀ r : K, g (algebraMap K (AlgebraicClosure K) r) =
      f (algebraMap K (AlgebraicClosure K) r)) :
    ∃ ρ : Field.absoluteGaloisGroup K, ∀ x, g x = f (ρ.toAlgHom x) :=
  exists_algEquiv_of_embeddings f g hfg

-- adapted from `loct_crossed_conj` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem principal_of_conjugate {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G) (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

-- adapted from `theta_ex_algEquiv` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_equivariant_closure_equiv (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L, ∀ τ x,
      e ((Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom x) = τ.toAlgHom (e x) := by
  obtain ⟨g₀, hK, h⟩ := exists_equivariant_closure_embedding (algebraMap K L)
  have := Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
  have hc : ∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
      algebraMap K (AlgebraicClosure L) r := fun r ↦
    (hK r).trans (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) r).symm
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := { g₀ with commutes' := hc }
  exact ⟨.ofBijective g (Algebra.IsAlgebraic.algHom_bijective₂ IsAlgClosed.lift g).2, h⟩

-- adapted from `exists_theta` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_equivariant_point_bijection (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (E : WeierstrassCurve.Affine K) :
    ∃ Θ : (E⁄(AlgebraicClosure K)).Point →+ ((E⁄L)⁄(AlgebraicClosure L)).Point,
      Function.Bijective Θ ∧
      ∀ (τ : Field.absoluteGaloisGroup L) (P : (E⁄(AlgebraicClosure K)).Point),
        Θ (Point.map (W' := E)
            (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom P) =
          Point.map (W' := E⁄L) τ.toAlgHom (Θ P) := by
  obtain ⟨e, he⟩ := exists_equivariant_closure_equiv K L
  refine ⟨Point.map (W' := E) e.toAlgHom, ⟨Point.map_injective _, fun Q ↦
    ⟨_, (Point.map_map (W' := E) e.symm.toAlgHom _ Q).trans ?_⟩⟩, fun τ ↦ ?_⟩
  · rw [AlgEquiv.comp_symm]
    cases Q <;> rfl
  rintro (_ | ⟨x, y, h⟩)
  · rfl
  exact (Point.some.injEq ..).mpr ⟨he τ x, he τ y⟩

-- adapted from `locf2_comap_ne_bot` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem prime_comap_ne_bot (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  exact Ideal.comap_ne_bot_of_integral_mem hx0 hx
    (Algebra.IsIntegral.isIntegral (R := 𝓞 K) x)

-- adapted from `exists_ringHom_adicCompletion` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_ringHom_adicCompletion (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : v.adicCompletion K →+* w.adicCompletion L),
      ∀ r : K, j (algebraMap K (v.adicCompletion K) r) =
        algebraMap L (w.adicCompletion L) (algebraMap K L r) := by
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)), Ideal.comap_isPrime _ _,
      prime_comap_ne_bot K L w⟩
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hc := (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L v w).continuous
  refine ⟨v, (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom _ hc).comp
      (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom), fun r => ?_⟩
  apply HeightOneSpectrum.adicCompletion.ext
  change UniformSpace.Completion.mapRingHom _ hc
      ((algebraMap K (WithVal (v.valuation K)) r : WithVal (v.valuation K)) :
        UniformSpace.Completion (WithVal (v.valuation K))) =
    ((algebraMap L (WithVal (w.valuation L)) (algebraMap K L r) : WithVal (w.valuation L)) :
        UniformSpace.Completion (WithVal (w.valuation L)))
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

-- adapted from `exists_ringHom_completion` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem exists_ringHom_completion (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w : InfinitePlace L) :
    ∃ (v : InfinitePlace K) (j : v.Completion →+* w.Completion),
      ∀ r : K, j (algebraMap K v.Completion r) =
        algebraMap L w.Completion (algebraMap K L r) := by
  let v : InfinitePlace K := w.comap (algebraMap K L)
  have : w.LiesOver v := ⟨rfl⟩
  refine ⟨v, NumberField.LiesOver.completionMap, fun r ↦ ?_⟩
  have h : algebraMap K v.Completion r =
      ((WithAbs.toAbs v.1 r : WithAbs v.1) : v.Completion) := rfl
  rw [h, NumberField.LiesOver.completionMap_coe]
  apply InfinitePlace.Completion.ext
  rw [InfinitePlace.Completion.algebraMap_toCompletion, UniformSpace.Completion.algebraMap_def]
  simp [WithAbs.algebraMap_left_apply, WithAbs.algebraMap_right_apply]

-- Embeddings extending the same map on the base field give conjugate
-- restrictions, so a local coboundary remains principal.
-- adapted from `local_transfer` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem principal_over_extension {K : Type} [Field K] (E : WeierstrassCurve.Affine K)
    (z : cocycles (galoisRepresentation E) 1)
    (V W : Type) [Field V] [Field W] [Algebra K V] (j : V →+* W)
    (ψ : Field.absoluteGaloisGroup W → Field.absoluteGaloisGroup K)
    (g₁ : AlgebraicClosure K →+* AlgebraicClosure W)
    (hg₁ : ∀ r : K, g₁ (algebraMap K (AlgebraicClosure K) r) =
      algebraMap W (AlgebraicClosure W) (j (algebraMap K V r)))
    (hψ : ∀ (τ : Field.absoluteGaloisGroup W) (x : AlgebraicClosure K),
      g₁ ((ψ τ).toAlgHom x) = τ.toAlgHom (g₁ x))
    (hV : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π (galoisRepresentation E) 1 z) = 0) :
    ∃ a : (E⁄(AlgebraicClosure K)).Point, ∀ τ : Field.absoluteGaloisGroup W,
      ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1 (ψ τ) =
        Point.map (W' := E) (ψ τ).toAlgHom a - a := by
  obtain ⟨(Q : (E⁄(AlgebraicClosure K)).Point), hQ⟩ :=
    (restriction_zero_iff (Field.absoluteGaloisGroup.map (algebraMap K V)) z).mp hV
  obtain ⟨gV, hgV₀, hgV⟩ := exists_equivariant_closure_embedding (algebraMap K V)
  obtain ⟨gj, hgj₀, hgj⟩ := exists_equivariant_closure_embedding j
  obtain ⟨ρ', hρ⟩ := exists_galois_of_embeddings (K := K) g₁ (gj.comp gV) (fun r ↦ by
    rw [RingHom.comp_apply, hgV₀, hgj₀, hg₁])
  refine ⟨Point.map (W' := E) (ρ'⁻¹⁻¹).toAlgHom (Q +
    show (E⁄(AlgebraicClosure K)).Point from
      ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1 ρ'⁻¹), fun τ ↦ ?_⟩
  have h1 : ψ τ * ρ' = ρ' * Field.absoluteGaloisGroup.map (algebraMap K V)
      (Field.absoluteGaloisGroup.map j τ) := by
    apply AlgEquiv.ext
    intro x
    apply g₁.injective
    show g₁ ((ψ τ).toAlgHom (ρ'.toAlgHom x)) = g₁ (ρ'.toAlgHom
      ((Field.absoluteGaloisGroup.map (algebraMap K V)
        (Field.absoluteGaloisGroup.map j τ)).toAlgHom x))
    rw [hψ, ← hρ, ← hρ]
    show τ.toAlgHom (gj (gV x)) = gj (gV ((Field.absoluteGaloisGroup.map (algebraMap K V)
      (Field.absoluteGaloisGroup.map j τ)).toAlgHom x))
    rw [hgV, hgj]
  have hrs : Field.absoluteGaloisGroup.map (algebraMap K V) (Field.absoluteGaloisGroup.map j τ) *
      ρ'⁻¹ = ρ'⁻¹ * ψ τ := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h1, mul_inv_cancel_right]
  exact principal_of_conjugate (M := (E⁄(AlgebraicClosure K)).Point)
    (fun a : Field.absoluteGaloisGroup K ↦ Point.map (W' := E) a.toAlgHom)
    (fun a b m ↦ (Point.map_map (W' := E) b.toAlgHom a.toAlgHom m).symm)
    (fun m ↦ Point.map_id' m)
    (fun σ ↦ ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1 σ)
    (fun a b ↦ cocycle_mul z a b) _ ρ'⁻¹ (ψ τ) hrs Q (hQ _)

-- adapted from `mem_local` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem restriction_zero_at_completion (K L : Type) [Field K] [Field L] [Algebra K L]
    (E : WeierstrassCurve.Affine K)
    (Θ : (E⁄(AlgebraicClosure K)).Point →+ ((E⁄L)⁄(AlgebraicClosure L)).Point)
    (hΘ : ∀ (τ : Field.absoluteGaloisGroup L) (P : (E⁄(AlgebraicClosure K)).Point),
      Θ (Point.map (W' := E) (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom P) =
        Point.map (W' := E⁄L) τ.toAlgHom (Θ P))
    (z : cocycles (galoisRepresentation E) 1) (z' : cocycles (galoisRepresentation (E⁄L)) 1)
    (hz' : ∀ τ : Field.absoluteGaloisGroup L,
      ((homogeneousCochains (galoisRepresentation (E⁄L))).iCycles 1 z').1 1 τ =
        Θ (((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1
          (Field.absoluteGaloisGroup.map (algebraMap K L) τ)))
    (Lw V : Type) [Field Lw] [Field V] {_ : Algebra L Lw} {_ : Algebra K V} (j : V →+* Lw)
    (hj : ∀ r : K, j (algebraMap K V r) = algebraMap L Lw (algebraMap K L r))
    (hV : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π (galoisRepresentation E) 1 z) = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap L Lw))
      (𝟙 _) 1).hom (π (galoisRepresentation (E⁄L)) 1 z') = 0 := by
  obtain ⟨gw, hgwK, hgw⟩ := exists_equivariant_closure_embedding (algebraMap L Lw)
  obtain ⟨g₀, hg₀K, hg₀⟩ := exists_equivariant_closure_embedding (algebraMap K L)
  obtain ⟨a, ha⟩ := principal_over_extension E z V Lw j
    (fun τ ↦ Field.absoluteGaloisGroup.map (algebraMap K L)
      (Field.absoluteGaloisGroup.map (algebraMap L Lw) τ)) (gw.comp g₀)
    (fun r ↦ by rw [RingHom.comp_apply, hg₀K, hgwK, hj])
    (fun τ x ↦ by rw [RingHom.comp_apply, RingHom.comp_apply, hg₀, hgw]) hV
  refine (restriction_zero_iff (Field.absoluteGaloisGroup.map (algebraMap L Lw)) z').mpr
    ⟨Θ a, fun τ ↦ ?_⟩
  rw [hz', ha τ, map_sub, hΘ]
  rfl

-- adapted from `res_mem_sha` in WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R2.H2.lean
private theorem restriction_mem_tateShafarevich (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (E : WeierstrassCurve.Affine K)
    (Θ : (E⁄(AlgebraicClosure K)).Point →+ ((E⁄L)⁄(AlgebraicClosure L)).Point)
    (hΘ : ∀ (τ : Field.absoluteGaloisGroup L) (P : (E⁄(AlgebraicClosure K)).Point),
      Θ (Point.map (W' := E) (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom P) =
        Point.map (W' := E⁄L) τ.toAlgHom (Θ P))
    (r : continuousCohomology 1 (galoisRepresentation E) →+
        continuousCohomology 1 (galoisRepresentation (E⁄L)))
    (hr : ∀ z : cocycles (galoisRepresentation E) 1,
        ∃ z' : cocycles (galoisRepresentation (E⁄L)) 1,
          π (galoisRepresentation (E⁄L)) 1 z' = r (π (galoisRepresentation E) 1 z) ∧
          ∀ τ : Field.absoluteGaloisGroup L,
            ((homogeneousCochains (galoisRepresentation (E⁄L))).iCycles 1 z').1 1 τ =
              Θ (((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1
                (Field.absoluteGaloisGroup.map (algebraMap K L) τ)))
    (x : continuousCohomology 1 (galoisRepresentation E)) (hx : x ∈ E.tateShafarevich) :
    r x ∈ WeierstrassCurve.Affine.tateShafarevich (E⁄L) := by
  obtain ⟨z, rfl⟩ := π_surjective_one _ x
  obtain ⟨z', hz'π, hz'⟩ := hr z
  rw [← hz'π]
  refine ⟨(mem_tateShafarevich _ _ _ _).mpr fun w ↦ ?_,
    (mem_tateShafarevich _ _ _ _).mpr fun w ↦ ?_⟩
  · obtain ⟨v, j, hj⟩ := exists_ringHom_completion K L w
    exact restriction_zero_at_completion K L E Θ hΘ z z' hz' w.Completion v.Completion j hj
      ((mem_tateShafarevich _ _ _ _).mp hx.1 v)
  · obtain ⟨v, j, hj⟩ := exists_ringHom_adicCompletion K L w
    exact restriction_zero_at_completion K L E Θ hΘ z z' hz' (w.adicCompletion L)
      (v.adicCompletion K) j hj ((mem_tateShafarevich _ _ _ _).mp hx.2 v)

end OMA.RestrictionSha

open OMA.RestrictionSha in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro K _ _ E
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨Θ, hbij, hΘ⟩ := exists_equivariant_point_bijection ℚ K E
  have : DiscreteTopology (galoisRepresentation E).V :=
    ⟨(galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  let F : res φ.toMonoidHom E.galoisRepresentation ⟶ (E⁄K).galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
      { toLinearMap := Θ.toIntLinearMap
        cont := continuous_of_discreteTopology
        isIntertwining' := fun τ ↦ by
          ext P
          exact hΘ τ P }
  refine ⟨F, hbij, fun x ↦ ?_⟩
  let r := (ContinuousCohomology.map φ F 1).hom.toAddMonoidHom
  apply restriction_mem_tateShafarevich ℚ K E Θ hΘ r _ x.val x.property
  intro z
  exact map_cocycle φ F z
