import OMAStatements.S_mo_250205

namespace OMA.Helper
open MvPolynomial

abbrev A := MvPolynomial (ℕ →₀ ℕ) ℚ

noncomputable def D (i : ℕ) : Derivation ℚ A A :=
  MvPolynomial.mkDerivation ℚ (fun α => X (α + Finsupp.single i 1))

lemma D_X (i : ℕ) (α : ℕ →₀ ℕ) : D i (X α) = X (α + Finsupp.single i 1) := by
  simp [D, MvPolynomial.mkDerivation_X]

lemma D_comm (i j : ℕ) (p : A) : D i (D j p) = D j (D i p) := by
  have h : ⁅D i, D j⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro α
    rw [Derivation.commutator_apply]
    simp [D_X, add_assoc, add_comm (Finsupp.single i 1)]
  have := congrArg (fun d => d p) h
  simp [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

def S (n : ℕ) (α : ℕ →₀ ℕ) : Prop := ∃ j < n, α j ≠ 0

open Classical in
noncomputable def φ (n : ℕ) : A →ₐ[ℚ] A :=
  aeval (fun α => if S n α then 0 else X α)

lemma φ_X (n : ℕ) (α : ℕ →₀ ℕ) [Decidable (S n α)] :
    φ n (X α) = if S n α then 0 else X α := by
  classical
  simp only [φ, aeval_X]
  split_ifs <;> rfl

lemma φ_comp (m n : ℕ) (h : m ≤ n) (p : A) : φ n (φ m p) = φ n p := by
  classical
  have : (φ n).comp (φ m) = φ n := by
    apply MvPolynomial.algHom_ext
    intro α
    simp only [AlgHom.comp_apply, φ_X]
    by_cases hm : S m α
    · have hn : S n α := by
        obtain ⟨j, hj, h2⟩ := hm
        exact ⟨j, by omega, h2⟩
      simp [hm, hn]
    · simp [hm, φ_X]
  exact congrArg (fun f => f p) this

lemma key (n i : ℕ) (p : A) : φ n (D i p) = φ n (D i (φ n p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [φ, MvPolynomial.derivation_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p α hp =>
    have hX : φ n (D i (X α)) = φ n (D i (φ n (X α))) := by
      rw [φ_X]
      by_cases h : S n α
      · have h' : S n (α + Finsupp.single i 1) := by
          obtain ⟨j, hj, h2⟩ := h
          exact ⟨j, hj, by simp [Finsupp.add_apply]; omega⟩
        simp [h, D_X, φ_X, h']
      · simp [h]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    rw [hp, hX, φ_comp n n le_rfl, φ_comp n n le_rfl]

end OMA.Helper

open OMA.Helper MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_250205.main := by
  classical
  intro J A'
  refine ⟨D, D_comm, D_X, fun n => RingHom.ker (φ n).toRingHom, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    apply lt_of_le_of_ne
    · intro p hp
      rw [RingHom.mem_ker] at *
      change φ (n+1) p = 0
      change φ n p = 0 at hp
      rw [← φ_comp n (n+1) (by omega), hp, map_zero]
    · intro h
      have h1 : (X (Finsupp.single n 1) : A) ∈ RingHom.ker (φ (n+1)).toRingHom := by
        rw [RingHom.mem_ker]
        change φ (n+1) _ = 0
        rw [φ_X, if_pos ⟨n, by omega, by simp⟩]
      rw [← h, RingHom.mem_ker] at h1
      change φ n _ = 0 at h1
      rw [φ_X, if_neg] at h1
      · exact X_ne_zero _ h1
      · rintro ⟨j, hj, h2⟩
        apply h2
        rw [Finsupp.single_apply, if_neg (by omega)]
  · intro n
    exact RingHom.ker_isPrime _
  · intro n i p hp
    rw [RingHom.mem_ker] at *
    change φ n p = 0 at hp
    change φ n (D i p) = 0
    rw [key, hp, map_zero, map_zero]
