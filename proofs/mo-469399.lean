import OMAStatements.S_mo_469399
import Mathlib

namespace OMA.P469399
open OMA.S_mo_469399

section
variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]

theorem assoc_iff (m : A →ₗ[k] A →ₗ[k] A) :
    (∀ x y z, defMul m (defMul m x y) z = defMul m x (defMul m y z)) ↔ IsCocycle m := by
  constructor
  · intro h a b c
    have := congrArg Prod.snd (h (a, 0) (b, 0) (c, 0))
    simp only [defMul, mul_zero, zero_mul, zero_add, add_zero] at this
    rw [sub_add_eq_add_sub, ← this]
    abel
  · rintro h ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩
    have := h a b c
    refine Prod.ext (mul_assoc a b c) ?_
    simp only [defMul, mul_add, add_mul, mul_assoc]
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel

theorem shift_unique (Φ : (A × A) →ₗ[k] (A × A)) (he : ∀ x, Φ (eps x) = eps (Φ x))
    (h1 : ∀ x, (Φ x).1 = x.1) : ∃! D : A →ₗ[k] A, ∀ x, Φ x = shift D x := by
  refine ⟨LinearMap.snd k A A ∘ₗ Φ ∘ₗ LinearMap.inl k A A, ?_, ?_⟩
  · rintro ⟨a, a'⟩
    have e : ((a, a') : A × A) = (a, 0) + eps (a', 0) := by simp [eps]
    refine Prod.ext (h1 _) ?_
    have h2 : Φ (a, a') = Φ (a, 0) + eps (Φ (a', 0)) := by rw [e, map_add, he]
    rw [h2]
    simp [eps, shift, h1, add_comm]
  · intro D hD
    ext a
    simp [hD, shift]

theorem shift_iff (m m' : A →ₗ[k] A →ₗ[k] A) (D : A →ₗ[k] A) :
    (∀ x y, shift D (defMul m x y) = defMul m' (shift D x) (shift D y)) ↔ IsCobound m m' D := by
  constructor
  · intro h a b
    have := congrArg Prod.snd (h (a, 0) (b, 0))
    simp only [defMul, shift, mul_zero, zero_mul, zero_add] at this
    rw [eq_sub_of_add_eq this]
    abel
  · rintro h ⟨a, a'⟩ ⟨b, b'⟩
    have := h a b
    refine Prod.ext rfl ?_
    simp only [defMul, shift, mul_add, add_mul]
    rw [sub_eq_iff_eq_add.1 this]
    abel

theorem inner (x : A) : ∃ D : A →ₗ[k] A, (∀ a, D a = x * a - a * x) ∧
    IsCobound (0 : A →ₗ[k] A →ₗ[k] A) 0 D ∧
    (∀ y, defMul (0 : A →ₗ[k] A →ₗ[k] A) (defMul (0 : A →ₗ[k] A →ₗ[k] A) (1, x) y) (1, -x) = shift D y) ∧
    ((∀ y, shift D y = y) ↔ x ∈ Subalgebra.center k A) := by
  have hD : ∀ a, (LinearMap.mulLeft k x - LinearMap.mulRight k x) a = x * a - a * x := fun a => by simp
  refine ⟨LinearMap.mulLeft k x - LinearMap.mulRight k x, hD, ?_, ?_, ?_⟩
  · intro a b
    simp only [hD, LinearMap.zero_apply, mul_sub, sub_mul, mul_assoc]
    abel
  · rintro ⟨a, a'⟩
    refine Prod.ext (by simp [defMul, shift]) ?_
    simp only [defMul, shift, hD, LinearMap.zero_apply, one_mul, mul_one, add_zero, mul_neg]
    abel
  · rw [Subalgebra.mem_center_iff]
    constructor
    · intro h a
      have := congrArg Prod.snd (h (a, 0))
      simp only [shift, hD, zero_add] at this
      exact (sub_eq_zero.1 this).symm
    · intro h y
      refine Prod.ext rfl ?_
      simp only [shift, hD, h y.1, sub_self, add_zero]
end

theorem ground (k : Type) [CommRing k] :
    Subalgebra.center k k = ⊤ ∧
      (∀ D : k →ₗ[k] k, IsCobound (0 : k →ₗ[k] k →ₗ[k] k) 0 D → D = 0) ∧
      ∀ m : k →ₗ[k] k →ₗ[k] k, IsCocycle m → ∃ D : k →ₗ[k] k, IsCobound m 0 D := by
  refine ⟨Subalgebra.center_eq_top k k, ?_, ?_⟩
  · intro D h
    have := h 1 1
    simp only [LinearMap.zero_apply, one_mul, mul_one, sub_self, zero_add] at this
    exact LinearMap.ext_ring this.symm
  · intro m _
    refine ⟨LinearMap.lsmul k k (m 1 1), fun a b => ?_⟩
    have h1 : m a b = a * (b * m 1 1) := by
      have ha : m a = a • m 1 := by rw [← map_smul]; simp
      have hb : m 1 b = b • m 1 1 := by rw [← map_smul]; simp
      rw [ha, LinearMap.smul_apply, hb]; simp
    rw [h1]
    simp only [LinearMap.zero_apply, LinearMap.lsmul_apply, smul_eq_mul]
    ring

end OMA.P469399

theorem OMA.solution : type_of% @OMA.S_mo_469399.main :=
  ⟨fun _ _ _ _ _ => ⟨OMA.P469399.assoc_iff, OMA.P469399.shift_unique, OMA.P469399.shift_iff,
    OMA.P469399.inner⟩, fun k _ => OMA.P469399.ground k⟩
