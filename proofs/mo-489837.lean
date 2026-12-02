import OMAStatements.S_mo_489837

open OMA.S_mo_489837

universe u

/-- The sequence difference operator on a space of linear maps is invertible
by applying the inverse on the target module pointwise. -/
private theorem complete_linearMaps {A : Type u} [CommRing A] {I : Ideal A}
    (N M : ModuleCat.{u} A) (hM : IsDerivedComplete I M) :
    IsDerivedComplete I (ModuleCat.of A (N →ₗ[A] M)) := by
  intro f hf
  let d : (ℕ → M) →ₗ[A] (ℕ → M) :=
    LinearMap.pi fun n => LinearMap.proj n - f • LinearMap.proj (n + 1)
  let e := LinearEquiv.ofBijective d (hM f hf)
  constructor
  · intro x y h
    funext n
    apply LinearMap.ext
    intro z
    have hxy : (fun k => x k z) = (fun k => y k z) := e.injective (by
      funext k
      exact LinearMap.congr_fun (congrFun h k) z)
    exact congrFun hxy n
  · intro y
    let s : N →ₗ[A] (ℕ → M) := e.symm.toLinearMap.comp (LinearMap.pi y)
    refine ⟨fun n => (LinearMap.proj n).comp s, ?_⟩
    funext n
    apply LinearMap.ext
    intro z
    exact congrFun (e.apply_symm_apply ((LinearMap.pi y) z)) n

/-- Following Guisado Villalgordo's answer (https://mathoverflow.net/a/491089, Proposition 4),
use Mallory's construction of multiplication by extending the scalar action to `B`. -/
theorem OMA.solution : type_of% @OMA.S_mo_489837.main := by
  intro A _ I _ B η h
  obtain ⟨hB, hη⟩ := h
  obtain ⟨κ, hκ⟩ :=
    (hη (ModuleCat.of A (Module.End A B)) (complete_linearMaps B B hB)).2
      (LinearMap.lsmul A B)
  have hκ_apply (a : A) (x : B) : κ (η a) x = a • x :=
    LinearMap.congr_fun (LinearMap.congr_fun hκ a) x
  -- Evaluation at `η 1` is inverse to `κ`, so multiplication corresponds to composition.
  have eval_comp : (LinearMap.applyₗ (η 1)).comp κ = (LinearMap.id : B →ₗ[A] B) := by
    apply (hη B hB).1
    apply LinearMap.ext
    intro a
    change κ (η a) (η 1) = η a
    rw [hκ_apply]
    simpa using (η.map_smul a (1 : A)).symm
  have eval_κ (x : B) : κ x (η 1) = x := LinearMap.congr_fun eval_comp x
  have eval_injective : Function.Injective (fun g : Module.End A B => g (η 1)) := by
    intro g g' hg
    apply (hη B hB).1
    apply (LinearMap.ringLmapEquivSelf A A B).injective
    exact hg
  have κ_comp (x y : B) : κ (κ x y) = (κ x).comp (κ y) := by
    apply eval_injective
    change κ (κ x y) (η 1) = κ x (κ y (η 1))
    rw [eval_κ, eval_κ]
  let ring : Ring B :=
    { (inferInstance : AddCommGroup B) with
      one := η 1
      mul := fun x y => κ x y
      one_mul := fun x => (hκ_apply 1 x).trans (one_smul A x)
      mul_one := eval_κ
      mul_assoc := fun x y z => LinearMap.congr_fun (κ_comp x y) z
      zero_mul := fun x => LinearMap.congr_fun κ.map_zero x
      mul_zero := fun x => (κ x).map_zero
      left_distrib := fun x y z => (κ x).map_add y z
      right_distrib := fun x y z => LinearMap.congr_fun (κ.map_add x y) z }
  refine ⟨ring, rfl, rfl, ?_⟩
  intro a b
  change η (a * b) = κ (η a) (η b)
  rw [hκ_apply]
  exact η.map_smul a b
