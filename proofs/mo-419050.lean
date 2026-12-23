import OMAStatements.S_mo_419050
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_419050

theorem key {R D E I J S : Type} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup E] [Module R E] [Fintype I] [CommRing S] [Algebra R S]
    (a : Module.Basis J R D) (b : Module.Basis I R E) (d : D →ₗ[R] E)
    (q : (E ⧸ LinearMap.range d) →ₗ[R] S) :
    cuts a b d (coords b (LinearMap.range d) q) := by
  intro k
  have h1 : q ((LinearMap.range d).mkQ (d (a k))) = 0 := by
    have : (LinearMap.range d).mkQ (d (a k)) = 0 := by
      simp
    rw [this, map_zero]
  have h2 : q ((LinearMap.range d).mkQ (∑ i, b.equivFun (d (a k)) i • b i))
      = ∑ i, algebraMap R S (b.equivFun (d (a k)) i) * q ((LinearMap.range d).mkQ (b i)) := by
    simp only [map_sum, map_smul, Algebra.smul_def]
  rw [b.sum_equivFun, h1] at h2
  exact h2.symm

end OMA_Helpers

open OMA_Helpers OMA.S_mo_419050 in
theorem OMA.solution : type_of% @OMA.S_mo_419050.main := by
  intro R D E I J _ _ _ _ _ _ _ a b d S _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j u hj
    constructor
    · intro hc
      let φ : E →ₗ[R] S := b.constr ℕ u
      have hφ : ∀ i, φ (b i) = u i := fun i => b.constr_basis ℕ u i
      have hle : LinearMap.range d ≤ LinearMap.ker φ := by
        rw [LinearMap.range_le_ker_iff]
        refine a.ext fun k => ?_
        have := hc k
        show b.constr ℕ u (d (a k)) = 0
        rw [Module.Basis.constr_apply_fintype]
        simpa [Algebra.smul_def] using this
      have hcoords : coords b (LinearMap.range d) ((LinearMap.range d).liftQ φ hle) = u := by
        funext i
        simp [coords, hφ]
      refine ⟨(LinearMap.range d).liftQ φ hle, ⟨by rw [hcoords]; exact hj, hcoords⟩, ?_⟩
      rintro q ⟨_, hq⟩
      apply Submodule.linearMap_qext
      refine b.ext fun i => ?_
      have h1 := congrFun hq i
      have h2 := congrFun hcoords i
      simp only [coords] at h1 h2
      simp only [LinearMap.comp_apply]
      rw [h1, h2]
    · rintro ⟨q, ⟨_, hq⟩, _⟩
      rw [← hq]
      exact key a b d q
  · intro T _ _ f q
    have h : coords b (LinearMap.range d) (f.toLinearMap.comp q) = f ∘ coords b (LinearMap.range d) q := by
      funext i
      simp [coords]
    refine ⟨h, ?_⟩
    rw [← h]
    exact key a b d _
  · intro q k v hv
    have h : coords b (LinearMap.range d) (v • q) = (fun i => v * coords b (LinearMap.range d) q i) := by
      funext i
      simp [coords]
    refine ⟨?_, h, ?_⟩
    · rw [h]; exact hv
    · rw [← h]; exact key a b d _
