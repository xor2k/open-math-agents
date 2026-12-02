import OMAStatements.S_mo_496509

open scoped BigOperators

namespace OMA.P_mo_496509

open OMA.S_mo_496509

private def bitSign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private theorem bitSign_add : ∀ a b : ZMod 2, bitSign (a + b) = bitSign a * bitSign b := by
  decide

private theorem bitSign_self : ∀ a : ZMod 2, bitSign a * bitSign a = 1 := by
  decide

private theorem bitSign_ne : ∀ a b : ZMod 2, a ≠ b → bitSign a * bitSign b = -1 := by
  decide

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

private theorem sign_orthogonality [Fintype V] (f g : V →ₗ[ZMod 2] ZMod 2) :
    (∑ x : V, bitSign (f x) * bitSign (g x)) =
      if f = g then (Fintype.card V : ℤ) else 0 := by
  classical
  by_cases h : f = g
  · subst g
    simp [bitSign_self]
  · rw [if_neg h]
    have hex : ∃ y : V, f y ≠ g y := by
      by_contra! he
      exact h (LinearMap.ext he)
    obtain ⟨y, hy⟩ := hex
    have hsum :
        (∑ x : V, bitSign (f x) * bitSign (g x)) =
          -(∑ x : V, bitSign (f x) * bitSign (g x)) := by
      calc
        _ = ∑ x : V, bitSign (f (y + x)) * bitSign (g (y + x)) :=
          (Equiv.sum_comp (Equiv.addLeft y) (fun x => bitSign (f x) * bitSign (g x))).symm
        _ = ∑ x : V, -(bitSign (f x) * bitSign (g x)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [map_add, map_add, bitSign_add, bitSign_add,
            mul_mul_mul_comm, bitSign_ne _ _ hy, neg_one_mul]
        _ = _ := Finset.sum_neg_distrib _
    omega

private theorem sign_sum_weight {m : ℕ} (l : Fin m → V →ₗ[ZMod 2] ZMod 2)
    (b : Fin m → ZMod 2) (x : V) :
    (∑ i, bitSign (b i) * bitSign (l i x)) = (m : ℤ) - 2 * weight l b x := by
  unfold weight
  have hcard : (∑ _ : Fin m, (1 : ℤ)) = (m : ℤ) := by simp
  rw [Finset.mul_sum, ← hcard, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bitSign_add, add_comm (b i)]
  unfold bitSign
  split <;> norm_num

private theorem sign_sum_grouped [Fintype (V →ₗ[ZMod 2] ZMod 2)] {m : ℕ}
    (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) :
    (∑ f : V →ₗ[ZMod 2] ZMod 2, signedMultiplicity l b f * bitSign (f x)) =
      ∑ i, bitSign (b i) * bitSign (l i x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ l (fun i => bitSign (b i) * bitSign (l i x))]
  apply Finset.sum_congr rfl
  intro f _
  rw [signedMultiplicity, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [bitSign, (Finset.mem_filter.mp hi).2]

private theorem recover_coefficient [Fintype V] [Fintype (V →ₗ[ZMod 2] ZMod 2)]
    (c : (V →ₗ[ZMod 2] ZMod 2) → ℤ) (g : V →ₗ[ZMod 2] ZMod 2) :
    (∑ x : V, (∑ f : V →ₗ[ZMod 2] ZMod 2, c f * bitSign (f x)) * bitSign (g x)) =
      c g * (Fintype.card V : ℤ) := by
  classical
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sign_orthogonality, mul_ite, mul_zero]
  simp

end OMA.P_mo_496509

open OMA.S_mo_496509 OMA.P_mo_496509 in
theorem OMA.solution : type_of% @OMA.S_mo_496509.main := by
  classical
  intro V _ _ _ m l₀ l₁ b₀ b₁
  let : Fintype (V →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofInjective (fun f : V →ₗ[ZMod 2] ZMod 2 => (f : V → ZMod 2))
      DFunLike.coe_injective
  have expand (l : Fin m → V →ₗ[ZMod 2] ZMod 2) (b : Fin m → ZMod 2) (x : V) :
      (∑ f : V →ₗ[ZMod 2] ZMod 2, signedMultiplicity l b f * bitSign (f x)) =
        (m : ℤ) - 2 * weight l b x :=
    (sign_sum_grouped l b x).trans (sign_sum_weight l b x)
  constructor
  · intro h g
    have hs (x : V) :
        (∑ f : V →ₗ[ZMod 2] ZMod 2, signedMultiplicity l₀ b₀ f * bitSign (f x)) =
          ∑ f : V →ₗ[ZMod 2] ZMod 2, signedMultiplicity l₁ b₁ f * bitSign (f x) := by
      rw [expand, expand, h x]
    have hc :
        signedMultiplicity l₀ b₀ g * (Fintype.card V : ℤ) =
          signedMultiplicity l₁ b₁ g * (Fintype.card V : ℤ) := by
      rw [← recover_coefficient (signedMultiplicity l₀ b₀) g,
        ← recover_coefficient (signedMultiplicity l₁ b₁) g]
      simp_rw [hs]
    have hcard : (Fintype.card V : ℤ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact mul_right_cancel₀ hcard hc
  · intro h x
    have hw := (expand l₀ b₀ x).symm.trans (by simp_rw [h]; exact expand l₁ b₁ x)
    omega
