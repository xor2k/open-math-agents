import OMAStatements.S_mo_266535
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.DualNumber

namespace OMA.P_mo_266535

open CategoryTheory AlgebraicGeometry TensorProduct
open OMA.S_mo_266535

private lemma finite_coordinates {k V ι A : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] (b : Module.Basis ι k V) (t : V ⊗[k] A) :
    ∃ J : Finset ι, ∀ j ∉ J,
      TensorProduct.map (b.coord j) (LinearMap.id : A →ₗ[k] A) t = 0 := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun j _ => map_zero _⟩
  | tmul v a =>
    refine ⟨(b.repr v).support, fun j hj => ?_⟩
    have hz : b.coord j v = 0 := Finsupp.notMem_support_iff.mp hj
    simp [TensorProduct.map_tmul, hz]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨J₁, h₁⟩ := ih₁
    obtain ⟨J₂, h₂⟩ := ih₂
    refine ⟨J₁ ∪ J₂, fun j hj => ?_⟩
    rw [map_add, h₁ j (fun h => hj (Finset.mem_union_left _ h)),
      h₂ j (fun h => hj (Finset.mem_union_right _ h)), add_zero]

private lemma spec_dual_reduction_surjective (k : Type) [Field k] :
    Function.Surjective (Spec.map
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) := by
  let r := (TrivSqZeroExt.fstHom k k k).toRingHom
  change Function.Surjective (PrimeSpectrum.comap r)
  intro q
  change q ∈ Set.range (PrimeSpectrum.comap r)
  rw [range_comap_of_surjective k r TrivSqZeroExt.fst_surjective]
  intro z hz
  have hz' : TrivSqZeroExt.fst z = 0 := hz
  have hnz : IsNilpotent z := by
    rw [TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst, hz']
    exact ⟨1, pow_one _⟩
  obtain ⟨n, hn⟩ := hnz
  exact q.2.mem_of_pow_mem n (hn ▸ q.asIdeal.zero_mem)

end OMA.P_mo_266535

open CategoryTheory AlgebraicGeometry TensorProduct OMA.S_mo_266535 OMA.P_mo_266535 in
theorem OMA.solution : type_of% @OMA.S_mo_266535.main := by
  classical
  intro k V _ _ _ hV
  rintro ⟨X, s, ⟨e⟩⟩
  let K := CommAlgCat.of k k
  let D := CommAlgCat.of k (DualNumber k)
  let r : D ⟶ K := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)
  let p₀ : (kSchemeFunctor k X s).obj K := e.inv.app K (0 : V ⊗[k] k)
  let x₀ : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  obtain ⟨A, i, hi, y, hy⟩ := X.exists_Spec_apply_eq (p₀.1 x₀)
  let ρ : CommRingCat.of k ⟶ A := Spec.preimage (i ≫ s)
  let _ : Algebra k A := ρ.hom.toAlgebra
  let B := CommAlgCat.of k A
  let a : (kSchemeFunctor k X s).obj B := ⟨i, (Spec.map_preimage (i ≫ s)).symm⟩
  -- The affine neighborhood supplies a tensor with finitely many basis coordinates.
  let t : V ⊗[k] A := e.hom.app B a
  let b := Module.Basis.ofVectorSpace k V
  let _ : Infinite (Module.Basis.ofVectorSpaceIndex k V) :=
    not_finite_iff_infinite.mp (fun h => hV (Module.Finite.of_basis b))
  obtain ⟨J, hJ⟩ := finite_coordinates b t
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset J
  let u : (tensorFunctor k V).obj D := b j ⊗ₜ[k] DualNumber.eps
  let p : (kSchemeFunctor k X s).obj D := e.inv.app D u
  have hu : (tensorFunctor k V).map r u = (0 : V ⊗[k] k) := by
    change TensorProduct.map LinearMap.id (TrivSqZeroExt.fstHom k k k).toLinearMap
      (b j ⊗ₜ[k] DualNumber.eps) = 0
    simp [TensorProduct.map_tmul]
  have hred : Spec.map (CommRingCat.ofHom r.hom.toRingHom) ≫ p.1 = p₀.1 := by
    have h := e.inv.naturality_apply r u
    rw [hu] at h
    exact congrArg Subtype.val h.symm
  -- Reduction is surjective on points, so the dual-number point lands in the neighborhood.
  have hrange : Set.range p.1 ⊆ Set.range i := by
    rintro z ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := spec_dual_reduction_surjective k w
    have hx : x = x₀ := Subsingleton.elim _ _
    subst x
    exact ⟨y, hy.trans (congrArg (fun f : Spec (CommRingCat.of k) ⟶ X => f x₀) hred).symm⟩
  let g := IsOpenImmersion.lift i p.1 hrange
  have hg : g ≫ i = p.1 := IsOpenImmersion.lift_fac i p.1 hrange
  let ψ : A ⟶ CommRingCat.of (DualNumber k) := Spec.preimage g
  have hψ : Spec.map ψ = g := Spec.map_preimage g
  have hρψ : ρ ≫ ψ = CommRingCat.ofHom (algebraMap k (DualNumber k)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, Spec.map_preimage, ← Category.assoc, hg]
    exact p.2
  let φ : A →ₐ[k] DualNumber k :=
    { ψ.hom with
      commutes' := fun c => congrArg (fun f : CommRingCat.of k ⟶ _ => f c) hρψ }
  have hp : (kSchemeFunctor k X s).map (CommAlgCat.ofHom φ) a = p := by
    apply Subtype.ext
    change Spec.map ψ ≫ i = p.1
    rw [hψ, hg]
  have ht : u = TensorProduct.map LinearMap.id φ.toLinearMap t := by
    have h := e.hom.naturality_apply (CommAlgCat.ofHom φ) a
    rw [hp] at h
    exact ((e.app D).inv_hom_id_apply u).symm.trans h
  -- Base change preserves the vanishing of the j-th coordinate of the universal tensor.
  have heps : (1 : k) ⊗ₜ[k] (DualNumber.eps : DualNumber k) = 0 := by
    calc
      _ = TensorProduct.map (b.coord j) LinearMap.id u := by
        simp [u, TensorProduct.map_tmul, Module.Basis.coord_apply]
      _ = TensorProduct.map (b.coord j) LinearMap.id
            (TensorProduct.map LinearMap.id φ.toLinearMap t) := congrArg _ ht
      _ = TensorProduct.map LinearMap.id φ.toLinearMap
            (TensorProduct.map (b.coord j) LinearMap.id t) := by
        simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp,
          LinearMap.comp_id, LinearMap.id_comp]
      _ = 0 := by rw [hJ j hj, map_zero]
  simpa using congrArg (fun z => (TensorProduct.lid k (DualNumber k) z).snd) heps
