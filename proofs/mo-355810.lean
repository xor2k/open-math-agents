import OMAStatements.S_mo_355810
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace PlaneCurve

private theorem quotient (R : Type) [CommRing R] (a b u v : R)
    (h : u * a + v * b = 1) :
    Nonempty (((R × R) ⧸ Submodule.span R ({(a, b)} : Set (R × R))) ≃ₗ[R] R) := by
  let d : (R × R) →ₗ[R] R :=
    { toFun := fun p => a * p.2 - b * p.1
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := by intros; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  have hs : Function.Surjective d := by
    intro t
    refine ⟨(-v * t, u * t), ?_⟩
    change a * (u * t) - b * (-v * t) = t
    linear_combination t * h
  have hk : Submodule.span R ({(a, b)} : Set (R × R)) = LinearMap.ker d := by
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      apply LinearMap.mem_ker.mpr
      change a * b - b * a = 0
      ring
    · rintro ⟨x, y⟩ hp
      rw [LinearMap.mem_ker] at hp
      change a * y - b * x = 0 at hp
      refine Submodule.mem_span_singleton.mpr ⟨u * x + v * y, ?_⟩
      apply Prod.ext
      · change (u * x + v * y) * a = x
        linear_combination x * h + v * hp
      · change (u * x + v * y) * b = y
        linear_combination y * h - u * hp
  rw [hk]
  exact ⟨d.quotKerEquivOfSurjective hs⟩

end PlaneCurve

theorem OMA.solution : type_of% @OMA.S_mo_355810.main := by
  intro k _ q f A ι I R π h
  have hm : (1 : A) ∈ Ideal.span ({ι f, ι (MvPolynomial.pderiv 0 f),
      ι (MvPolynomial.pderiv 1 f)} : Set A) := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨c, z, hz, he⟩ := Ideal.mem_span_insert.mp hm
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hz
  have hf : Ideal.Quotient.mk I (ι f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  refine PlaneCurve.quotient R _ _ (Ideal.Quotient.mk I u) (Ideal.Quotient.mk I v) ?_
  have e := congrArg (Ideal.Quotient.mk I) he.symm
  simp only [map_add, map_mul, hf, mul_zero, zero_add, map_one] at e
  exact e
