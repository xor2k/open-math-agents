import OMAStatements.S_mo_346179
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic

namespace OMA.S_mo_346179.SolutionHelpers

open scoped TensorProduct
open TensorProduct

private noncomputable def inclusion (R : Type*) [CommRing R] {I : Type*}
    (A : I → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (i : I) :
    A i →ₐ[R] algCoproduct R A := by
  let q := Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A))
  have scalar (r : R) : q (MvPolynomial.X ⟨i, algebraMap R (A i) r⟩) =
      q (MvPolynomial.C r) := by
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span (Or.inr (Or.inr ⟨i, r, rfl⟩))
  exact
    { toFun := fun a => q (MvPolynomial.X ⟨i, a⟩)
      map_one' := by simpa only [map_one] using scalar 1
      map_zero' := by simpa only [map_zero] using scalar 0
      commutes' := scalar
      map_add' := fun a b => by
        rw [← map_add, Ideal.Quotient.eq, sub_add_eq_sub_sub]
        exact Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩)
      map_mul' := fun a b => by
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.subset_span (Or.inr (Or.inl ⟨i, a, b, rfl⟩)) }

private def RelAt (R : Type*) [CommRing R] {I : Type*} (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (i : I)
    (p : MvPolynomial (Σ i : I, A i) R) : Prop :=
  (∃ a b : A i, p = MvPolynomial.X ⟨i, a + b⟩ -
    MvPolynomial.X ⟨i, a⟩ - MvPolynomial.X ⟨i, b⟩) ∨
  (∃ a b : A i, p = MvPolynomial.X ⟨i, a * b⟩ -
    MvPolynomial.X ⟨i, a⟩ * MvPolynomial.X ⟨i, b⟩) ∨
  (∃ r : R, p = MvPolynomial.X ⟨i, algebraMap R (A i) r⟩ - MvPolynomial.C r)

private lemma exists_relAt {R : Type*} [CommRing R] {I : Type*} {A : I → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    {p : MvPolynomial (Σ i : I, A i) R} (hp : p ∈ algCoproductRelSet R A) :
    ∃ i, RelAt R A i p := by
  rcases hp with ⟨i, a, b, h⟩ | ⟨i, a, b, h⟩ | ⟨i, r, h⟩
  · exact ⟨i, Or.inl ⟨a, b, h⟩⟩
  · exact ⟨i, Or.inr (Or.inl ⟨a, b, h⟩)⟩
  · exact ⟨i, Or.inr (Or.inr ⟨r, h⟩)⟩

private lemma map_relation {R : Type*} [CommRing R] {I : Type*} {A : I → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    {C : Type*} [CommRing C] [Algebra R C]
    (ψ : MvPolynomial (Σ i : I, A i) R →ₐ[R] C) {i : I}
    (f : A i →ₐ[R] C) (hf : ∀ a, ψ (MvPolynomial.X ⟨i, a⟩) = f a)
    {p : MvPolynomial (Σ i : I, A i) R} (hp : RelAt R A i p) :
    ψ p = 0 := by
  rcases hp with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨r, rfl⟩
  · simp [hf, map_add]
  · simp [hf, map_mul]
  · rw [map_sub, hf, f.commutes, ← MvPolynomial.algebraMap_eq, ψ.commutes, sub_self]

private lemma universal (R : Type*) [CommRing R] (I : Type*) (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (C : Type*) [CommRing C] [Algebra R C] (f : ∀ i : I, A i →ₐ[R] C) :
    ∃! Φ : algCoproduct R A →ₐ[R] C, ∀ i : I, Φ.comp (inclusion R A i) = f i := by
  let J := Ideal.span (algCoproductRelSet R A)
  let ψ : MvPolynomial (Σ i : I, A i) R →ₐ[R] C :=
    MvPolynomial.aeval (fun p : Σ i : I, A i => f p.1 p.2)
  have hψ : J ≤ RingHom.ker ψ.toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨i, hi⟩ := exists_relAt hp
    exact map_relation ψ (f i) (fun a => MvPolynomial.aeval_X _ _) hi
  let Φ : algCoproduct R A →ₐ[R] C :=
    Ideal.Quotient.liftₐ J ψ (fun p hp => hψ hp)
  have hΦ (i : I) : Φ.comp (inclusion R A i) = f i := by
    apply AlgHom.ext
    intro a
    change Φ (Ideal.Quotient.mk J (MvPolynomial.X ⟨i, a⟩)) = f i a
    rw [show Φ (Ideal.Quotient.mk J (MvPolynomial.X ⟨i, a⟩)) =
        ψ (MvPolynomial.X ⟨i, a⟩) from
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J ψ (fun p hp => hψ hp)) _]
    exact MvPolynomial.aeval_X _ _
  refine ⟨Φ, hΦ, ?_⟩
  intro Φ' hΦ'
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  rintro ⟨i, a⟩
  change Φ' (inclusion R A i a) = Φ (inclusion R A i a)
  exact DFunLike.congr_fun ((hΦ' i).trans (hΦ i).symm) a

private lemma splits_baseChange {R A B X : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup X] [Module R X] {d : ℕ}
    (φ : A →ₐ[R] B) (h : splitsModule R A X d) :
    splitsModule R B X d := by
  obtain ⟨e⟩ := h
  let : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  exact ⟨(AlgebraTensorModule.cancelBaseChange R A B B X).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl B B) e ≪≫ₗ
    TensorProduct.piScalarRight A B B (Fin d)⟩

private lemma finite_target
    (k : Type u) [Field k] {I : Type v} (A : I → Type w)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)]
    (s : Finset I) :
    ∃ (T : Type (max u w)) (_ : CommRing T) (_ : Algebra k T) (_ : Nontrivial T),
      Nonempty (∀ i ∈ s, A i →ₐ[k] T) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨ULift.{w, u} k, inferInstance, inferInstance, inferInstance,
      ⟨fun _ hi => (Finset.notMem_empty _ hi).elim⟩⟩
  | @insert i s hi ih =>
    obtain ⟨T, hTcomm, hTalg, hTnontriv, ⟨f⟩⟩ := ih
    have hTensor : Nontrivial (A i ⊗[k] T) :=
      TensorProduct.nontrivial_of_linearMap_injective_of_flat_left k (A i) T
        (Algebra.linearMap k T) (RingHom.injective (algebraMap k T))
    refine ⟨A i ⊗[k] T, inferInstance, inferInstance, hTensor, ⟨?_⟩⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      exact Algebra.TensorProduct.includeLeft
    · exact Algebra.TensorProduct.includeRight.comp (f j ((Finset.mem_insert.mp hj).resolve_left hji))

private lemma coproduct_nontrivial
    (k : Type*) [Field k] (I : Type*) (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)] :
    Nontrivial (algCoproduct k A) := by
  classical
  rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.eq_top_iff_one]
  intro h1
  obtain ⟨c, hc, hsum⟩ := Submodule.mem_span_set.mp h1
  let index (p : c.support) : I := (exists_relAt (hc p.property)).choose
  let s : Finset I := c.support.attach.image index
  obtain ⟨T, hTcomm, hTalg, hTnontriv, ⟨f⟩⟩ := finite_target k A s
  let ψ : MvPolynomial (Σ i : I, A i) k →ₐ[k] T :=
    MvPolynomial.aeval (fun x : Σ i : I, A i => if hx : x.1 ∈ s then f x.1 hx x.2 else 0)
  have hzero : ψ (c.sum fun p r => r • p) = 0 := by
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero ?_
    intro p hp
    let i := index ⟨p, hp⟩
    have hi : i ∈ s := Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
    have hrel : RelAt k A i p := (exists_relAt (hc hp)).choose_spec
    have hz : ψ p = 0 :=
      map_relation ψ (f i hi) (fun a => by simp [ψ, hi]) hrel
    rw [smul_eq_mul, map_mul, hz, mul_zero]
  rw [hsum, map_one] at hzero
  exact one_ne_zero hzero

private lemma no_unit (I : Type*) [Infinite I] (A : I → Type*)
    [∀ i, Ring (A i)] [∀ i, Nontrivial (A i)] :
    ¬ ∃ e : { f : ∀ i : I, A i // Set.Finite { i : I | f i ≠ 0 } },
        ∀ x : { f : ∀ i : I, A i // Set.Finite { i : I | f i ≠ 0 } },
          ∀ i : I, e.1 i * x.1 i = x.1 i := by
  classical
  rintro ⟨e, he⟩
  obtain ⟨i, hi⟩ := e.property.exists_notMem
  have he0 : e.1 i = 0 := not_ne_iff.mp hi
  let x : ∀ j : I, A j := Pi.single i 1
  have hx : Set.Finite { j | x j ≠ 0 } := by
    refine (Set.finite_singleton i).subset ?_
    intro j hj
    by_contra hji
    exact hj (Pi.single_eq_of_ne hji 1)
  have h := he ⟨x, hx⟩ i
  change e.1 i * Pi.single i 1 i = Pi.single i 1 i at h
  simp [he0] at h

end OMA.S_mo_346179.SolutionHelpers

open OMA.S_mo_346179 OMA.S_mo_346179.SolutionHelpers in
theorem OMA.solution : type_of% @OMA.S_mo_346179.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ I A _ _
    exact ⟨inclusion R A, fun _ _ => rfl, universal R I A⟩
  · intro R _ I A _ _ X _ _ d h i
    exact splits_baseChange (inclusion R A i) (h i)
  · intro k _ I A _ _ _
    let := coproduct_nontrivial k I A
    exact ⟨inferInstance, RingHom.injective (algebraMap k (algCoproduct k A))⟩
  · exact no_unit
  · intro R _ A₁ A₂ _ _ _ _ X _ _ d h
    exact ⟨splits_baseChange (AlgHom.fst R A₁ A₂) h,
      splits_baseChange (AlgHom.snd R A₁ A₂) h⟩
