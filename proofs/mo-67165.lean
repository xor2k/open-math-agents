import OMAStatements.S_mo_67165
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_67165

lemma eq_const {G : Type} [TopologicalSpace G] [DiscreteTopology G] (n : ℕ)
    (c : C(Delta n, G)) : ∃ g : G, c = ContinuousMap.const _ g := by
  haveI : PreconnectedSpace (Delta n) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  haveI : Nonempty (Delta n) := ⟨⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩⟩
  refine ⟨c (Classical.arbitrary _), ?_⟩
  ext x
  exact PreconnectedSpace.constant inferInstance c.continuous

lemma hom_ext {M B : Type} [AddCommGroup B] (f g : MonoidAlgebra ℤ M →+ B)
    (h : ∀ m, f (MonoidAlgebra.single m 1) = g (MonoidAlgebra.single m 1)) : f = g := by
  refine MonoidAlgebra.addMonoidHom_ext fun c r => ?_
  have hr : (MonoidAlgebra.single c r : MonoidAlgebra ℤ M) = r • MonoidAlgebra.single c 1 := by
    simp
  rw [hr, map_zsmul, map_zsmul, h]

end OMA_Helpers

open OMA.S_mo_67165 in
theorem OMA.solution : type_of% @OMA.S_mo_67165.main := by
  intro G _ _ _ _
  refine ⟨?_, ?_⟩
  · intro n B _ q hq
    refine OMA_Helpers.hom_ext _ _ fun c => ?_
    obtain ⟨g, rfl⟩ := OMA_Helpers.eq_const (n + 1) c
    exact hq g
  · intro A _ j hA
    let p : Delta 0 := ⟨_, single_mem_stdSimplex ℝ (0 : Fin (0 + 1))⟩
    let φ : C(Delta 0, G) →* A :=
      { toFun := fun c => j (c p)
        map_one' := by simp
        map_mul' := by intro a b; simp }
    let F := MonoidAlgebra.lift ℤ A C(Delta 0, G) φ
    have hF : ∀ g : G, F (MonoidAlgebra.single (ContinuousMap.const _ g) 1) = j g := by
      intro g
      simp [F, φ]
    obtain ⟨u, hu, -⟩ := hA (MonoidAlgebra ℤ C(Delta 0, G))
      (fun g => MonoidAlgebra.single (ContinuousMap.const _ g) 1)
    have h1 : u.comp (F : _ →+ A) = AddMonoidHom.id _ := by
      refine OMA_Helpers.hom_ext _ _ fun c => ?_
      obtain ⟨g, rfl⟩ := OMA_Helpers.eq_const 0 c
      exact (congrArg u (hF g)).trans (hu g)
    have h2 : (F : _ →+ A).comp u = AddMonoidHom.id _ := by
      refine (hA A j).unique (fun g => ?_) (fun g => rfl)
      exact (congrArg F (hu g)).trans (hF g)
    exact ⟨RingEquiv.ofBijective F ⟨fun a b h => by
        have ha := DFunLike.congr_fun h1 a
        have hb := DFunLike.congr_fun h1 b
        have h' : u (F a) = u (F b) := congrArg u h
        exact ha.symm.trans (h'.trans hb),
      fun a => ⟨u a, DFunLike.congr_fun h2 a⟩⟩, hF⟩
