import OMAStatements.S_mo_499881
import Mathlib

namespace OMA.Sol499881
open scoped TensorProduct
open OMA.S_mo_499881

section
variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

lemma exch_tmul (a a' : A) (b : B) :
    exchange (((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] a' : LeftSpace A B)) = (a' ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] a := by
  unfold exchange
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  simp [reassoc, mirror]

lemma exch_exch (x : LeftSpace A B) : exchange (exchange x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z a' =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [exch_tmul, exch_tmul]
    | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma exch_equiv {Γ : Type*} [Group Γ] (ρ : Representation ℂ Γ A) (τ : Representation ℂ Γ B)
    (g : Γ) (x : LeftSpace A B) :
    exchange (((ρ.tprod τ).tprod ρ) g x) = ((ρ.tprod τ).tprod ρ) g (exchange x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z a' =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, exch_tmul]
    | add z w hz hw =>
      simp only [TensorProduct.add_tmul, map_add, hz, hw]
  | add x y hx hy => simp only [map_add, hx, hy]

end

lemma part1 (Γ A B M : Type*) [Group Γ] [AddCommGroup A] [Module ℂ A]
      [AddCommGroup B] [Module ℂ B] [AddCommGroup M] [Module ℂ M]
      (ρ : Representation ℂ Γ A) (τ : Representation ℂ Γ B) (σ : Representation ℂ Γ M)
      (h : Multiplicity ρ τ σ) : ∃ t : Multiplicity ρ τ σ,
        (∀ m, t m = exchange (h m)) ∧ (∀ m, exchange (t m) = h m) := by
  let t : Multiplicity ρ τ σ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap (ρ := σ) (σ := (ρ.tprod τ).tprod ρ)
      (f := (exchange : LeftSpace A B ≃ₗ[ℂ] LeftSpace A B).toLinearMap ∘ₗ h.toLinearMap)
      (hf := fun g v => by
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
        have := h.isIntertwining' g
        have h2 : h.toLinearMap (σ g v) = ((ρ.tprod τ).tprod ρ) g (h.toLinearMap v) := by
          have := congrArg (fun f => f v) this
          simpa using this
        rw [h2]
        exact exch_equiv ρ τ g (h.toLinearMap v))
  refine ⟨t, fun m => rfl, fun m => ?_⟩
  exact exch_exch (h m)

noncomputable def cc (a b : ℕ) : ℂ := if a = 2 ∧ b = 1 then Complex.I else 1

noncomputable def FF (a b : ℕ) : (ℂ ⊗[ℂ] ℂ) →ₗ[ℂ] ℂ := cc a b • LinearMap.mul' ℂ ℂ

lemma part2 : (∃ F : ℕ → ℕ → ((ℂ ⊗[ℂ] ℂ) →ₗ[ℂ] ℂ),
      (∀ a b, ‖F a b ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))‖ = 1) ∧
      (∀ a b (z : Circle) (x y : ℂ),
        F a b (((z : ℂ)^a*x) ⊗ₜ[ℂ] ((z : ℂ)^b*y)) =
          (z : ℂ)^(a+b) * F a b (x ⊗ₜ[ℂ] y)) ∧
      (∃ i j : ℕ,
        let one := (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)
        let l := F (i+j) i (F i j one ⊗ₜ[ℂ] 1)
        let r := F i (j+i) (1 ⊗ₜ[ℂ] F j i one)
        (l/r)^2 ≠ 1)) := by
  refine ⟨FF, ?_, ?_, ?_⟩
  · intro a b
    simp only [FF, LinearMap.smul_apply, LinearMap.mul'_apply, smul_eq_mul, mul_one]
    unfold cc
    split_ifs <;> simp
  · intro a b z x y
    simp only [FF, LinearMap.smul_apply, LinearMap.mul'_apply, smul_eq_mul]
    ring
  · refine ⟨1, 1, ?_⟩
    simp only [FF, cc, LinearMap.smul_apply, LinearMap.mul'_apply, smul_eq_mul]
    norm_num

end OMA.Sol499881

theorem OMA.solution : type_of% @OMA.S_mo_499881.main :=
  ⟨fun Γ A B M => @OMA.Sol499881.part1 Γ A B M, OMA.Sol499881.part2⟩
