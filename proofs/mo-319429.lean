import OMAStatements.S_mo_319429
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

open scoped TensorProduct
open OMA.S_mo_319429

namespace AmitsurProof

variable (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M]

lemma square (n : ℕ) :
    (amitsurDiff A B M (n + 1)).comp (amitsurDiff A B M n) = 0 := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro x
    change (1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] x) -
      (1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] x) = 0
    exact sub_self _
  | succ n ih =>
    apply LinearMap.ext
    intro x
    let f := amitsurDiff A B M n
    let g := amitsurDiff A B M (n + 1)
    have h (z : B ⊗[A] amitsurObj A B M n) : g.lTensor B (f.lTensor B z) = 0 := by
      rw [← LinearMap.lTensor_comp_apply, show g.comp f = 0 from ih,
        LinearMap.lTensor_zero, LinearMap.zero_apply]
    change (1 : B) ⊗ₜ[A] (g x) - g.lTensor B ((1 : B) ⊗ₜ[A] x - f.lTensor B x) = 0
    rw [map_sub, LinearMap.lTensor_tmul, sub_sub_cancel]
    exact h x

variable [Module.FaithfullyFlat A B]

lemma descent {X : Type} [AddCommGroup X] [Module A X]
    (f : X →ₗ[A] B ⊗[A] X) (x : B ⊗[A] X)
    (h : (1 : B) ⊗ₜ[A] x = f.lTensor B x) : x ∈ LinearMap.range f := by
  let q := (LinearMap.range f).mkQ
  have hf : q.comp f = 0 := by
    apply LinearMap.ext
    intro y
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
  have hz : q x = 0 := by
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) _
    rw [map_zero]
    change q.lTensor B ((1 : B) ⊗ₜ[A] x) = 0
    rw [h, ← LinearMap.lTensor_comp_apply, hf, LinearMap.lTensor_zero, LinearMap.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

lemma exactDiff (n : ℕ) :
    Function.Exact (amitsurDiff A B M n) (amitsurDiff A B M (n + 1)) := by
  intro x
  constructor
  · intro hx
    exact descent A B (X := amitsurObj A B M n) (amitsurDiff A B M n) x
      (sub_eq_zero.mp hx)
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (square A B M n) y

lemma degreeZero :
    Nonempty (LinearMap.ker (amitsurDiff A B M 1) ≃ₗ[A] M) := by
  have hi : Function.Injective (amitsurDiff A B M 0) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) M
  exact ⟨(LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp (exactDiff A B M 0))).trans
    (LinearEquiv.ofInjective _ hi).symm⟩

lemma higher (n : ℕ) :
    Subsingleton ((LinearMap.ker (amitsurDiff A B M (n + 2))) ⧸
      (LinearMap.range (amitsurDiff A B M (n + 1))).comap
        (LinearMap.ker (amitsurDiff A B M (n + 2))).subtype) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  rw [← LinearMap.exact_iff.mp (exactDiff A B M (n + 1))]
  exact top_unique fun x _ => x.property

end AmitsurProof

open AmitsurProof

theorem OMA.solution : type_of% @OMA.S_mo_319429.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B M _ _ _ _ _ _
    exact ⟨Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) M,
      exactDiff A B M⟩
  · intro A B M _ _ _ _ _ _
    exact ⟨degreeZero A B M, fun n => LinearMap.exact_iff.mp (exactDiff A B M (n + 1))⟩
  · intro A B₁ B₂ M _ _ _ _ _ _ _ _ _
    obtain ⟨e₁⟩ := degreeZero A B₁ M
    obtain ⟨e₂⟩ := degreeZero A B₂ M
    refine ⟨⟨e₁.trans e₂.symm⟩, ?_⟩
    intro n
    letI := higher A B₁ M n
    letI := higher A B₂ M n
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
