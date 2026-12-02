import OMAStatements.S_mo_208877
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex OMA.S_mo_208877
open scoped BigOperators ComplexConjugate

private theorem omega_primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (ω n) n := by
  simpa only [ω, neg_mul, neg_div, exp_neg] using
    (Complex.isPrimitiveRoot_exp n hn.ne').inv

private theorem orthogonal {n : ℕ} (hn : 0 < n) (t t' : Fin n) :
    ∑ s : Fin n, ω n ^ ((t : ℕ) * (s : ℕ)) *
        (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ))) =
      if t = t' then (n : ℂ) else 0 := by
  have hroot := omega_primitive hn
  have hnorm : ‖ω n‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) hroot.pow_eq_one
    simp only [norm_pow, norm_one] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (h.trans (one_pow n).symm)
  have hunit (k : ℕ) : ω n ^ k * conj (ω n ^ k) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, hnorm, one_pow, one_pow, ofReal_one]
  let a := ω n ^ (t : ℕ) * conj (ω n ^ (t' : ℕ))
  have hsum : (∑ s : Fin n, ω n ^ ((t : ℕ) * (s : ℕ)) *
        (starRingEnd ℂ) (ω n ^ ((t' : ℕ) * (s : ℕ)))) = ∑ s : Fin n, a ^ (s : ℕ) := by
    apply Finset.sum_congr rfl
    intro s _
    simp only [a, pow_mul, mul_pow, map_pow]
  rw [hsum]
  split_ifs with heq
  · subst t'
    simp [a, hunit]
  · have ha : a ≠ 1 := by
      intro ha
      apply heq
      apply Fin.ext
      apply hroot.pow_inj t.isLt t'.isLt
      calc
        ω n ^ (t : ℕ) = ω n ^ (t : ℕ) * (ω n ^ (t' : ℕ) * conj (ω n ^ (t' : ℕ))) := by
          rw [hunit, mul_one]
        _ = a * ω n ^ (t' : ℕ) := by dsimp [a]; ring
        _ = ω n ^ (t' : ℕ) := by rw [ha, one_mul]
    have han : a ^ n = 1 := by
      have hpow (k : ℕ) : (ω n ^ k) ^ n = 1 := by
        rw [← pow_mul, Nat.mul_comm k n, pow_mul, hroot.pow_eq_one, one_pow]
      dsimp only [a]
      rw [mul_pow, ← map_pow, hpow, hpow, map_one, mul_one]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq ha, han, sub_self, zero_div]

private theorem parseval {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    (∑ s, ‖dft n x s‖ ^ 2) = (n : ℝ) * ∑ t, ‖x t‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [ofReal_mul, ofReal_natCast, ofReal_sum, Complex.sq_norm, ← Complex.mul_conj]
  calc
    (∑ s, dft n x s * conj (dft n x s)) =
        ∑ s : Fin n, ∑ t : Fin n, ∑ t' : Fin n,
          (x t * conj (x t')) *
            (ω n ^ ((t : ℕ) * (s : ℕ)) * conj (ω n ^ ((t' : ℕ) * (s : ℕ)))) := by
      simp only [dft, map_sum, map_mul]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro t' _
      rw [Nat.mul_comm (s : ℕ) (t : ℕ), Nat.mul_comm (s : ℕ) (t' : ℕ)]
      ring
    _ = ∑ t : Fin n, ∑ t' : Fin n,
        (x t * conj (x t')) *
          (∑ s : Fin n, ω n ^ ((t : ℕ) * (s : ℕ)) *
            conj (ω n ^ ((t' : ℕ) * (s : ℕ)))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (n : ℂ) * ∑ t, x t * conj (x t) := by
      simp only [orthogonal hn, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      exact mul_comm _ _

private theorem exists_large_coefficient {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    ∃ s : Fin n, Real.sqrt (∑ t, ‖x t‖ ^ 2) ≤ ‖dft n x s‖ := by
  by_contra! h
  have hsqrt : (Real.sqrt (∑ t, ‖x t‖ ^ 2)) ^ 2 = ∑ t, ‖x t‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg ‖x t‖)
  have hsq (s : Fin n) : ‖dft n x s‖ ^ 2 < ∑ t, ‖x t‖ ^ 2 := by
    rw [← hsqrt]
    exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr (h s)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne (fun s _ => hsq s)
  have hconst : (∑ _s : Fin n, ∑ t, ‖x t‖ ^ 2) = (n : ℝ) * ∑ t, ‖x t‖ ^ 2 := by
    simp [nsmul_eq_mul]
  rw [parseval hn, hconst] at hlt
  exact (lt_irrefl _) hlt

theorem OMA.solution : type_of% @OMA.S_mo_208877.main := by
  intro n hn
  refine ⟨orthogonal hn, exists_large_coefficient hn, ?_⟩
  intro x hx
  have hnorm (t : Fin n) : ‖x t‖ = 1 := by
    rcases hx t with h | h <;> simp [h]
  simpa [hnorm] using exists_large_coefficient hn x
