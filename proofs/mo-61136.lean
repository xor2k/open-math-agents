import OMAStatements.S_mo_61136
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_61136

lemma det_smul {V N : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N] {k : ℕ}
    (b : Module.Basis (Fin k) ℝ V) (f : V [⋀^Fin k]→ₗ[ℝ] N) (w : Fin k → V) :
    f w = b.det w • f b := by
  have : f = b.det.smulRight (f b) := by
    refine Module.Basis.ext_alternating b fun i h => ?_
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (b ∘ σ) = (b.det.smulRight (f b)) (b ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  conv_lhs => rw [this]
  simp

lemma ιMulti_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (u : Fin n → V)
    (hu : LinearIndependent ℝ u) : exteriorPower.ιMulti ℝ n u ≠ 0 := by
  let W := Submodule.span ℝ (Set.range u)
  let b' := Module.Basis.span hu
  have h1 : exteriorPower.ιMulti ℝ n u =
      exteriorPower.map n W.subtype (exteriorPower.ιMulti ℝ n b') := by
    rw [exteriorPower.map_apply_ιMulti]; congr 1; funext i; simp [b', Module.Basis.span_apply]
  rw [h1]
  intro h
  have h2 : exteriorPower.ιMulti ℝ n b' = 0 :=
    exteriorPower.map_injective_field (Submodule.subtype_injective _) (by rw [h, map_zero])
  have := congrArg (exteriorPower.alternatingMapLinearEquiv b'.det) h2
  simp [Module.Basis.det_self] at this

end OMA_Helpers

open OMA.S_mo_61136 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_61136.main := by
  refine ⟨?_, ?_⟩
  · intro d k P hk
    let b : Module.Basis (Fin k) ℝ P := Module.finBasisOfFinrankEq ℝ P hk
    refine ⟨b, ?_⟩
    intro v z
    have hv : LinearIndependent ℝ v := b.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
    have hz : z = exteriorPower.map k P.subtype (exteriorPower.ιMulti ℝ k b) := by
      rw [exteriorPower.map_apply_ιMulti]; rfl
    have hspan : Submodule.span ℝ (Set.range v) = P := by
      rw [show v = P.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span, b.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    refine ⟨ιMulti_ne_zero v hv, ?_, ?_, ?_, ?_⟩
    · unfold tangentLine
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        have hy : y ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k (M := P))) := by
          rw [exteriorPower.ιMulti_span]; trivial
        induction hy using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨w, rfl⟩ := hx
          rw [det_smul b (exteriorPower.ιMulti ℝ k) w, map_smul, ← hz]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
      · rw [Submodule.span_le, Set.singleton_subset_iff, hz]; exact ⟨_, rfl⟩
    · ext x
      simp only [carrier, Set.mem_ofPred_eq, SetLike.mem_coe]
      have key : ExteriorAlgebra.ι ℝ x * (z : ExteriorAlgebra ℝ (Coord d)) =
          ((exteriorPower.ιMulti ℝ (k+1) (Fin.cons x v : Fin (k+1) → Coord d)) :
            ExteriorAlgebra ℝ (Coord d)) := by
        simp [z, Matrix.vecTail]
      rw [key]
      constructor
      · intro h
        by_contra hx
        have hli : LinearIndependent ℝ (Fin.cons x v : Fin (k+1) → Coord d) :=
          linearIndependent_finCons.2 ⟨hv, by rw [hspan]; exact hx⟩
        exact ιMulti_ne_zero _ hli (Subtype.ext h)
      · intro hx
        have : ¬ LinearIndependent ℝ (Fin.cons x v : Fin (k+1) → Coord d) := by
          rw [linearIndependent_finCons]; push Not; intro _; rw [hspan]; exact hx
        rw [AlternatingMap.map_linearDependent _ _ this]; rfl
    · intro j ω
      simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      constructor
      · intro h s _
        have := congrArg (fun f => f (b ∘ s)) h
        exact this
      · intro h
        apply Module.Basis.ext_alternating b
        intro s hs
        exact h s hs
    · intro ω
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
        ← AlternatingMap.map_basis_eq_zero_iff b]
      rfl
  · intro u x hu hd
    have hdiff : ∀ m : Fin 5, DifferentiableAt ℝ (fun y => firstJet u y m) x := by
      intro m
      fin_cases m <;> simp [firstJet]
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).differentiableAt
      · exact hu
      · exact hd 0
      · exact hd 1
    have hJ : ∀ w, fderiv ℝ (firstJet u) x w = ![w 0, w 1, fderiv ℝ u x w,
        fderiv ℝ (coordinateDeriv 0 u) x w, fderiv ℝ (coordinateDeriv 1 u) x w] := by
      intro w
      rw [show firstJet u = fun y m => firstJet u y m from rfl, fderiv_pi hdiff]
      funext m
      fin_cases m <;> simp [firstJet]
      · exact congrArg (fun L => L w)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).fderiv (x := x))
      · exact congrArg (fun L => L w)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).fderiv (x := x))
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg (exteriorPower.alternatingMapToDual ℝ (Coord 5) 2
        ![LinearMap.proj 0, LinearMap.proj 1]) h
      simp [jetBivector, hJ, Matrix.det_fin_two] at this
    · simp [laplacePairing, jetBivector, Matrix.det_fin_two, hJ, coordinateDeriv]
