import OMAStatements.S_mo_238820
import Mathlib

namespace OMA.P238820
open OMA.S_mo_238820

lemma pow_cancel {G : Type} [Group G] (x : G) (a b : ℕ) (hab : a < b) (h : x ^ a = x ^ b) :
    ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
  refine ⟨b - a, by omega, ?_⟩
  have : x ^ a * x ^ (b - a) = x ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one]; exact h.symm
  exact mul_left_cancel this

lemma torsion (x : (AlgebraicClosure (ZMod 2))ˣ) : ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
  have hint : IsIntegral (ZMod 2) (x : AlgebraicClosure (ZMod 2)) :=
    Algebra.IsIntegral.isIntegral _
  have : Module.Finite (ZMod 2) (Algebra.adjoin (ZMod 2) {(x : AlgebraicClosure (ZMod 2))}) :=
    (Algebra.finite_adjoin_simple_of_isIntegral hint)
  have : Finite (Algebra.adjoin (ZMod 2) {(x : AlgebraicClosure (ZMod 2))}) :=
    Module.finite_of_finite (ZMod 2)
  let f : ℕ → Algebra.adjoin (ZMod 2) {(x : AlgebraicClosure (ZMod 2))} := fun n =>
    ⟨(x : AlgebraicClosure (ZMod 2)) ^ n, pow_mem (Algebra.self_mem_adjoin_singleton _ _) n⟩
  obtain ⟨a, b, hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hf' : x ^ a = x ^ b := by
    apply Units.ext
    have := congrArg Subtype.val hf
    simpa [f] using this
  rcases lt_or_gt_of_ne hne with h | h
  · exact pow_cancel x a b h hf'
  · exact pow_cancel x b a h hf'.symm


lemma tprod_eq_zero (n : ℕ) (hn : 2 ≤ n)
    (f : Fin n → Additive (AlgebraicClosure (ZMod 2))ˣ) :
    PiTensorProduct.tprod ℤ f = (0 : TensorPower (AlgebraicClosure (ZMod 2)) n) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  obtain ⟨N, hNpos, hN⟩ := torsion (f i1).toMul
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((f i0).toMul : AlgebraicClosure (ZMod 2)) hNpos
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow hNpos.ne'] at hz
    exact (f i0).toMul.ne_zero hz.symm
  let a' : Additive (AlgebraicClosure (ZMod 2))ˣ := Additive.ofMul (Units.mk0 z hz0)
  have ha : f i0 = (N : ℤ) • a' := by
    apply Additive.toMul.injective
    rw [toMul_zsmul]
    apply Units.ext
    simp [a', hz]
  have hb : (N : ℤ) • f i1 = 0 := by
    apply Additive.toMul.injective
    rw [toMul_zsmul]
    simpa using hN
  set g := Function.update f i0 a' with hg
  have hgi : g i1 = f i1 := Function.update_of_ne h01 _ _
  have h1 : PiTensorProduct.tprod ℤ f = (N : ℤ) • PiTensorProduct.tprod ℤ g := by
    have : f = Function.update f i0 ((N : ℤ) • a') := by
      rw [← ha]; exact (Function.update_eq_self _ _).symm
    rw [this, (PiTensorProduct.tprod ℤ).map_update_smul]
  have h2 : (N : ℤ) • PiTensorProduct.tprod ℤ g = PiTensorProduct.tprod ℤ (Function.update g i1 ((N : ℤ) • g i1)) := by
    rw [(PiTensorProduct.tprod ℤ).map_update_smul, Function.update_eq_self]
  rw [h1, h2, hgi, hb]
  exact (PiTensorProduct.tprod ℤ).map_update_zero _ _

lemma tensor_zero (n : ℕ) (hn : 2 ≤ n) (x : TensorPower (AlgebraicClosure (ZMod 2)) n) : x = 0 := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [tprod_eq_zero n hn f, smul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end OMA.P238820

theorem OMA.solution : type_of% @OMA.S_mo_238820.main := by
  refine ⟨AlgebraicClosure (ZMod 2), inferInstance, inferInstance, ?_⟩
  intro n hn
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
  apply Quotient.sound
  rw [OMA.P238820.tensor_zero n hn x, OMA.P238820.tensor_zero n hn y]
