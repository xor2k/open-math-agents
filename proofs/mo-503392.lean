import OMAStatements.S_mo_503392
import Mathlib

namespace OMA.P_mo_503392

open OMA.S_mo_503392 Finset
open scoped TensorProduct

section
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

lemma rs_succ (F : V →ₗ[K] V) (v : V) (m j : ℕ) :
    rootString F v m (j + 1) = (((j : K) + 1) * ((m : K) - (j : K)))⁻¹ • F (rootString F v m j) :=
  rfl

lemma H_rs (F H : V →ₗ[K] V) (v : V) (m : ℕ) (hHv : H v = (m : K) • v)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (j : ℕ) :
    H (rootString F v m j) = ((m : K) - 2 * (j : K)) • rootString F v m j := by
  induction j with
  | zero => simp [rootString, hHv]
  | succ j ih =>
    have e : ∀ x, H (F x) = F (H x) + (-2 : K) • F x := by
      intro x
      have := congrArg (fun T : V →ₗ[K] V => T x) hHF
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
      rw [← this]; abel
    rw [rs_succ, map_smul, e, ih, map_smul, ← add_smul, smul_smul, smul_smul]
    congr 1
    push_cast; ring

lemma E_rs_other {I : Type*} (E : I → V →ₗ[K] V) (i : I) (F : V →ₗ[K] V) (v : V) (m : ℕ)
    (hEv : ∀ j : I, E j v = 0) (hc : ∀ j : I, j ≠ i → (E j).comp F = F.comp (E j))
    (l : I) (hl : l ≠ i) (j : ℕ) : E l (rootString F v m j) = 0 := by
  induction j with
  | zero => simp [rootString, hEv]
  | succ j ih =>
    rw [rs_succ, map_smul]
    have := congrArg (fun T : V →ₗ[K] V => T (rootString F v m j)) (hc l hl)
    simp only [LinearMap.comp_apply] at this
    rw [this, ih, map_zero, smul_zero]

lemma EF_rs {I : Type*} (E : I → V →ₗ[K] V) (i : I) (F H : V →ₗ[K] V) (v : V) (m : ℕ)
    (hEv : ∀ j : I, E j v = 0) (hHv : H v = (m : K) • v)
    (hEF : (E i).comp F - F.comp (E i) = H)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (j : ℕ) :
    E i (F (rootString F v m j)) = (((j : K) + 1) * ((m : K) - (j : K))) • rootString F v m j := by
  have e : ∀ x, E i (F x) = F (E i x) + H x := by
    intro x
    have := congrArg (fun T : V →ₗ[K] V => T x) hEF
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
    rw [← this]; abel
  induction j with
  | zero => simp [rootString, e, hEv, hHv]
  | succ j ih =>
    rw [e, H_rs F H v m hHv hHF]
    by_cases h0 : (((j : K) + 1) * ((m : K) - (j : K))) = 0
    · have : rootString F v m (j+1) = 0 := by rw [rs_succ, h0, inv_zero, zero_smul]
      rw [this]; simp
    · have h1 : E i (rootString F v m (j+1)) = rootString F v m j := by
        rw [rs_succ, map_smul, ih, smul_smul, inv_mul_cancel₀ h0, one_smul]
      have h2 : F (rootString F v m j) =
          (((j : K) + 1) * ((m : K) - (j : K))) • rootString F v m (j+1) := by
        rw [rs_succ, smul_smul, mul_inv_cancel₀ h0, one_smul]
      rw [h1, h2, ← add_smul]
      congr 1
      push_cast; ring

lemma c_ne (m j : ℕ) (hj : j < m) : (((j : K) + 1) * ((m : K) - (j : K))) ≠ 0 := by
  have h1 : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h2 : ((m : K) - (j : K)) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (Nat.ne_of_gt hj)
  exact mul_ne_zero h1 h2

lemma diag_tmul (A : V →ₗ[K] V) (x y : V) :
    diagonalAction A (x ⊗ₜ[K] y) = A x ⊗ₜ[K] y + x ⊗ₜ[K] A y := by
  simp [diagonalAction]

end

theorem main_aux :
    ∀ (K V I : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      (E : I → V →ₗ[K] V) (i : I) (F H : V →ₗ[K] V) (v : V) (m : ℕ),
      v ≠ 0 → (∀ j : I, E j v = 0) → H v = (m : K) • v →
      (E i).comp F - F.comp (E i) = H →
      H.comp F - F.comp H = (-2 : K) • F →
      (∀ j : I, j ≠ i → (E j).comp F = F.comp (E j)) →
      ∀ k : ℕ, k ≤ m →
        let w := tensorVector F v m k
        w ≠ 0 ∧ (∀ j : I, diagonalAction (E j) w = 0) ∧
        diagonalAction H w = (2 * (m : K) - 2 * (k : K)) • w ∧
        TensorProduct.comm K V V w = ((-1 : K) ^ k) • w := by
  intro K V I _ _ _ _ E i F H v m hv hEv hHv hEF hHF hc k hk
  have EF := EF_rs E i F H v m hEv hHv hEF hHF
  have Elt : ∀ j, j < m → E i (rootString F v m (j+1)) = rootString F v m j := by
    intro j hj
    rw [rs_succ, map_smul, EF, smul_smul, inv_mul_cancel₀ (c_ne m j hj), one_smul]
  have hE0 : ∀ l, E l (rootString F v m 0) = 0 := hEv
  have hne : ∀ j, j ≤ m → rootString F v m j ≠ 0 := by
    intro j
    induction j with
    | zero => intro _; exact hv
    | succ j ih =>
      intro hj h0
      apply ih (by omega)
      rw [← Elt j (by omega), h0, map_zero]
  have Hr := H_rs F H v m hHv hHF
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- nonzero, via two separating functionals
    have hind : LinearIndependent K (fun j : Fin (m+1) => rootString F v m j) :=
      Module.End.eigenvectors_linearIndependent' H (fun j : Fin (m+1) => (m : K) - 2 * (j : K))
        (by
          intro a b hab
          have : ((a : ℕ) : K) = ((b : ℕ) : K) := by
            have := hab; simp only at this; linear_combination (-1/2 : K) * this
          exact Fin.ext (by exact_mod_cast this))
        _ (fun j => ⟨Module.End.mem_eigenspace_iff.2 (Hr j), hne j (by omega)⟩)
    have sep : ∀ a : Fin (m+1), ∃ φ : Module.Dual K V, φ (rootString F v m a) ≠ 0 ∧
        ∀ j : Fin (m+1), j ≠ a → φ (rootString F v m j) = 0 := by
      intro a
      have hx : rootString F v m a ∉ Submodule.span K
          ((fun j : Fin (m+1) => rootString F v m j) '' {j | j ≠ a}) :=
        hind.notMem_span_image (by simp)
      obtain ⟨φ, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
      refine ⟨φ, h1, fun j hj => ?_⟩
      have hm : φ (rootString F v m j) ∈ (Submodule.span K
          ((fun j : Fin (m+1) => rootString F v m j) '' {j | j ≠ a})).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [h2] at hm
      simpa using hm
    obtain ⟨φ, hφ1, hφ2⟩ := sep 0
    obtain ⟨ψ, hψ1, hψ2⟩ := sep ⟨k, by omega⟩
    intro hw
    have := congrArg (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ φ ψ)) hw
    simp only [w, tensorVector, map_sum, map_smul, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_zero] at this
    rw [Finset.sum_eq_single 0] at this
    · simp only [pow_zero, one_smul, Nat.sub_zero] at this
      exact mul_ne_zero hφ1 hψ1 this
    · intro j hj hj0
      have : φ (rootString F v m j) = 0 :=
        hφ2 ⟨j, by simp at hj; omega⟩ (by intro h; apply hj0; simpa using congrArg Fin.val h)
      simp [this]
    · intro h; simp at h
  · intro l
    by_cases hl : l = i
    · subst hl
      simp only [w, tensorVector, map_sum, map_smul, diag_tmul, smul_add, Finset.sum_add_distrib]
      rcases k with _ | n
      · simp [hE0]
      · have h1 : ∑ j ∈ range (n + 1 + 1),
            ((-1 : K) ^ j) • (E l (rootString F v m j) ⊗ₜ[K] rootString F v m (n + 1 - j)) =
            ∑ j ∈ range (n + 1), (-((-1 : K) ^ j)) •
              (rootString F v m j ⊗ₜ[K] rootString F v m (n - j)) := by
          rw [Finset.sum_range_succ']
          simp only [hE0, TensorProduct.zero_tmul, smul_zero, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp at hj
          rw [Elt j (by omega), pow_succ, show n + 1 - (j + 1) = n - j by omega]
          simp
        have h2 : ∑ j ∈ range (n + 1 + 1),
            ((-1 : K) ^ j) • (rootString F v m j ⊗ₜ[K] E l (rootString F v m (n + 1 - j))) =
            ∑ j ∈ range (n + 1), ((-1 : K) ^ j) •
              (rootString F v m j ⊗ₜ[K] rootString F v m (n - j)) := by
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, hE0, TensorProduct.tmul_zero, smul_zero, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp at hj
          rw [show n + 1 - j = (n - j) + 1 by omega, Elt (n - j) (by omega)]
        rw [h1, h2, ← Finset.sum_add_distrib]
        simp
    · have h0 := E_rs_other E i F v m hEv hc l hl
      simp [w, tensorVector, diag_tmul, h0]
  · simp only [w, tensorVector, map_sum, map_smul, diag_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp at hj
    rw [Hr, Hr]
    simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← add_smul]
    congr 1
    rw [Nat.cast_sub hj]; ring
  · simp only [w, tensorVector, map_sum, map_smul, TensorProduct.comm_tmul, Finset.smul_sum]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp at hj
    rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, smul_smul]
    congr 1
    have e : ((-1 : K))^k = (-1)^(k-j) * (-1)^j := by rw [← pow_add, Nat.sub_add_cancel hj]
    rw [e, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

end OMA.P_mo_503392

theorem OMA.solution : type_of% @OMA.S_mo_503392.main := OMA.P_mo_503392.main_aux
