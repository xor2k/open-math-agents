import OMAStatements.S_mo_500456
import Mathlib.LinearAlgebra.Quotient.Bilinear

open OMA.S_mo_500456

namespace AdicHom

variable {R : Type} [CommRing R] (I : Ideal R)
  {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

def level (b : M →ₗ[R] N →ₗ[R] P) (n : ℕ) :
    AdicQuot R I M n →ₗ[R] AdicQuot R I N n →ₗ[R] AdicQuot R I P n := by
  let q := (I ^ n • (⊤ : Submodule R P)).mkQ
  refine LinearMap.liftQ₂ _ _ (b.compr₂ q) ?_ ?_
  · intro x hx
    apply LinearMap.ext
    intro y
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_top_le_comap_smul_top (I ^ n) (b.flip y) hx)
  · intro y hy
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_top_le_comap_smul_top (I ^ n) (b x) hy)

lemma transition (b : M →ₗ[R] N →ₗ[R] P) (n : ℕ)
    (x : AdicQuot R I M (n + 1)) (y : AdicQuot R I N (n + 1)) :
    adicTransition I n (level I b (n + 1) x y) =
      level I b n (adicTransition I n x) (adicTransition I n y) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

def extend (b : M →ₗ[R] N →ₗ[R] P) :
    AdicCompletion R I M →ₗ[R] AdicCompletion R I N →ₗ[R] AdicCompletion R I P :=
  LinearMap.mk₂ R (fun x y => ⟨fun n => level I b n (x.val n) (y.val n),
    fun n => by rw [transition, x.property n, y.property n]⟩)
    (by intros; apply Subtype.ext; funext n; simp)
    (by intros; apply Subtype.ext; funext n; simp)
    (by intros; apply Subtype.ext; funext n; simp)
    (by intros; apply Subtype.ext; funext n; simp)

end AdicHom

open AdicHom

theorem OMA.solution : type_of% @OMA.S_mo_500456.main := by
  intro R _ I C
  refine ⟨fun X => toAdicCompletion I (C.id X),
    fun {X Y Z} => extend I (C.comp (X := X) (Y := Y) (Z := Z)),
    ?_, ?_, ?_, fun _ => rfl, fun _ _ => rfl⟩
  · intro X Y f
    apply Subtype.ext
    funext n
    change level I C.comp n (f.val n) (Submodule.Quotient.mk (C.id X)) = f.val n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (f.val n)
    rw [← ha]
    exact congrArg (fun t => (Submodule.Quotient.mk t : AdicQuot R I (C.Hom X Y) n))
      (C.comp_id a)
  · intro X Y f
    apply Subtype.ext
    funext n
    change level I C.comp n (Submodule.Quotient.mk (C.id Y)) (f.val n) = f.val n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (f.val n)
    rw [← ha]
    exact congrArg (fun t => (Submodule.Quotient.mk t : AdicQuot R I (C.Hom X Y) n))
      (C.id_comp a)
  · intro W X Y Z h g f
    apply Subtype.ext
    funext n
    change level I C.comp n (level I C.comp n (h.val n) (g.val n)) (f.val n) =
      level I C.comp n (h.val n) (level I C.comp n (g.val n) (f.val n))
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (h.val n)
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (g.val n)
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (f.val n)
    rw [← ha, ← hb, ← hc]
    exact congrArg (fun t => (Submodule.Quotient.mk t : AdicQuot R I (C.Hom W Z) n))
      (C.comp_assoc a b c)
