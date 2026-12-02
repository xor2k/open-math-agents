import OMAStatements.S_mo_278869
import Mathlib

namespace OMA.Help_mo_278869
open OMA.S_mo_278869
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

lemma closed_two {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, DiscreteTopology (X i)] (i j : ι) (P : X i → X j → Prop) :
    IsClosed {σ : ∀ i, X i | P (σ i) (σ j)} := by
  have hc : Continuous (fun σ : ∀ i, X i => (σ i, σ j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (isClosed_discrete {p : X i × X j | P p.1 p.2}).preimage hc

theorem sol : ∀ [IsGalois F K] (M₁ M₂ : IntermediateField F K) (γ : M₁ ≃ₐ[F] M₂),
    letI : ∀ L : FiniteGaloisIntermediateField F K, TopologicalSpace (L ≃ₐ[F] L) := fun _ => ⊥
    (∀ N, IsClosed (Cylinder γ N)) ∧
    (∀ s : Finset (FiniteGaloisIntermediateField F K), (⋂ N ∈ s, Cylinder γ N).Nonempty) ∧
    (⋂ N, Cylinder γ N) ⊆ {σ | ∀ N, CompatibleBelow σ N} := by
  intro hG M₁ M₂ γ
  letI : ∀ L : FiniteGaloisIntermediateField F K, TopologicalSpace (L ≃ₐ[F] L) := fun _ => ⊥
  haveI : ∀ L : FiniteGaloisIntermediateField F K, DiscreteTopology (L ≃ₐ[F] L) :=
    fun L => ⟨rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro N
    have h1 : IsClosed {σ : Family F K | ∀ (x : N) (hx : (x : K) ∈ M₁),
        (σ N x : K) = (γ ⟨(x : K), hx⟩ : K)} := by
      have : {σ : Family F K | ∀ (x : N) (hx : (x : K) ∈ M₁), (σ N x : K) = (γ ⟨(x : K), hx⟩ : K)}
          = {σ : Family F K | (fun (a : N ≃ₐ[F] N) (_ : N ≃ₐ[F] N) =>
              ∀ (x : N) (hx : (x : K) ∈ M₁), (a x : K) = (γ ⟨(x : K), hx⟩ : K)) (σ N) (σ N)} := rfl
      rw [this]
      exact closed_two (X := fun L : FiniteGaloisIntermediateField F K => L ≃ₐ[F] L) N N
        (fun (a : N ≃ₐ[F] N) (_ : N ≃ₐ[F] N) =>
              ∀ (x : N) (hx : (x : K) ∈ M₁), (a x : K) = (γ ⟨(x : K), hx⟩ : K))
    have h2 : IsClosed {σ : Family F K | CompatibleBelow σ N} := by
      have : {σ : Family F K | CompatibleBelow σ N} =
          ⋂ L : FiniteGaloisIntermediateField F K, ⋂ h : L ≤ N, ⋂ x : L,
            {σ : Family F K | (fun (a : L ≃ₐ[F] L) (b : N ≃ₐ[F] N) =>
              (a x : K) = (b (IntermediateField.inclusion
                (show L.toIntermediateField ≤ N.toIntermediateField from h) x) : K)) (σ L) (σ N)} := by
        ext σ; simp [CompatibleBelow]
      rw [this]
      refine isClosed_iInter fun L => isClosed_iInter fun h => isClosed_iInter fun x => ?_
      exact closed_two (X := fun L : FiniteGaloisIntermediateField F K => L ≃ₐ[F] L) L N
        (fun (a : L ≃ₐ[F] L) (b : N ≃ₐ[F] N) =>
              (a x : K) = (b (IntermediateField.inclusion
                (show L.toIntermediateField ≤ N.toIntermediateField from h) x) : K))
    exact h1.inter h2
  · intro s
    let ϕ : M₁ →ₐ[F] K := M₂.val.comp γ.toAlgHom
    let τ : K →ₐ[F] K := ϕ.liftNormal K
    have hτ : ∀ m : M₁, τ (m : K) = (γ m : K) := fun m => by
      have := ϕ.liftNormal_commutes K m
      simpa [τ, ϕ] using this
    refine ⟨fun N => τ.restrictNormal' N, ?_⟩
    simp only [Set.mem_iInter]
    intro N _
    have key : ∀ (L : FiniteGaloisIntermediateField F K) (x : L),
        ((τ.restrictNormal' L x : L) : K) = τ (x : K) := fun L x =>
      τ.restrictNormal_commutes L x
    refine ⟨fun x hx => ?_, fun L h x => ?_⟩
    · rw [key]; exact hτ ⟨x, hx⟩
    · rw [key, key]; rfl
  · intro σ hσ N
    exact (Set.mem_iInter.1 hσ N).2

end OMA.Help_mo_278869

theorem OMA.solution : type_of% @OMA.S_mo_278869.main := fun {_} => OMA.Help_mo_278869.sol
