import OMAStatements.S_mo_159209
import Mathlib

section Helpers

open CategoryTheory
open scoped ModuleCat.Algebra

private lemma isExample_of_section_and_nonzero_ker
    {R S : Type u} [CommRing R] [CommRing S]
    (projection : R →+* S)
    (sec : letI : Algebra R S := projection.toAlgebra; S →ₗ[R] R)
    (hsec : ∀ s, projection (sec s) = s)
    (t : R) (ht_ker : projection t = 0) (ht_ne : t ≠ 0) :
    OMA.S_mo_159209.IsExample projection := by
  let : Algebra R S := projection.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · -- Module.Finite R S
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro s _
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨sec s, ?_⟩
    change projection (sec s) * 1 = s
    rw [hsec, mul_one]
  · -- Module.Projective R S
    let p : R →ₗ[R] S :=
      { toFun := projection
        map_add' := projection.map_add
        map_smul' := fun r x => by
          change projection (r * x) = projection r * projection x
          exact projection.map_mul r x }
    exact Module.Projective.of_split sec p (LinearMap.ext hsec)
  · -- ¬ IsMoritaEquivalent R R (Module.End R S)
    rintro ⟨⟨e⟩⟩
    have h_alg_zero : algebraMap R (Module.End R S) t = 0 := by
      ext s
      change projection t * s = 0
      rw [ht_ker, zero_mul]
    have h_obj_zero : ∀ Y : ModuleCat (Module.End R S), (t • (𝟙 Y)) = 0 := by
      intro Y
      ext y
      change (algebraMap R (Module.End R S) t) • y = 0
      rw [h_alg_zero, zero_smul]
    let X : ModuleCat R := ModuleCat.of R R
    have h_map_zero : e.eqv.functor.map (t • (𝟙 X)) = 0 := by
      rw [e.linear.map_smul, e.eqv.functor.map_id, h_obj_zero]
    have h_id_zero : (t • (𝟙 X)) = 0 := by
      apply e.eqv.functor.map_injective
      simpa using h_map_zero
    have h_eval : (t • (𝟙 X)) (1 : R) = (0 : R) := by
      rw [h_id_zero]
      rfl
    simp [X] at h_eval
    exact ht_ne h_eval

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_159209.main := by
  intro S T _ _ _ _
  constructor
  · let : Algebra (S × T) S := (RingHom.fst S T).toAlgebra
    refine isExample_of_section_and_nonzero_ker (RingHom.fst S T)
      { toFun := fun s => (s, 0)
        map_add' := fun a b => by simp
        map_smul' := fun r s => by
          change ((r.1 * s, 0) : S × T) = (r.1 * s, r.2 * 0)
          simp }
      (fun s => rfl) (0, 1) rfl ?_
    intro h
    have : (1 : T) = 0 := congrArg Prod.snd h
    exact one_ne_zero this
  · let : Algebra (S × T) T := (RingHom.snd S T).toAlgebra
    refine isExample_of_section_and_nonzero_ker (RingHom.snd S T)
      { toFun := fun t => (0, t)
        map_add' := fun a b => by simp
        map_smul' := fun r t => by
          change ((0, r.2 * t) : S × T) = (r.1 * 0, r.2 * t)
          simp }
      (fun t => rfl) (1, 0) rfl ?_
    intro h
    have : (1 : S) = 0 := congrArg Prod.fst h
    exact one_ne_zero this
