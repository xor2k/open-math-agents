import OMAStatements.S_mo_395914
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Polynomial.Roots

open Polynomial Polynomial.Chebyshev

namespace OMA.ChebyshevAux

private theorem pell (m : ℤ) :
    (T ℂ m) ^ 2 - 1 = (X ^ 2 - 1) * (U ℂ (m - 1)) ^ 2 := by
  apply Polynomial.funext
  intro z
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective z
  simp only [eval_sub, eval_pow, eval_one, eval_mul, eval_X, T_complex_cos]
  have hs := U_complex_cos θ (m - 1)
  rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at hs
  calc
    Complex.cos ((m : ℂ) * θ) ^ 2 - 1 =
        -(Complex.sin ((m : ℂ) * θ) ^ 2) := by
          linear_combination Complex.sin_sq_add_cos_sq ((m : ℂ) * θ)
    _ = -(Complex.sin θ ^ 2) * ((U ℂ (m - 1)).eval (Complex.cos θ)) ^ 2 := by
          rw [← hs]
          ring
    _ = (Complex.cos θ ^ 2 - 1) * ((U ℂ (m - 1)).eval (Complex.cos θ)) ^ 2 := by
          rw [show -(Complex.sin θ ^ 2) = Complex.cos θ ^ 2 - 1 by
            linear_combination -(Complex.sin_sq_add_cos_sq θ)]

private theorem mul_angle {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) * ((k : ℝ) * Real.pi / n) = k * Real.pi := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [mul_comm (n : ℝ), div_mul_cancel₀ _ hn']

private theorem roots_U {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (U ℂ ((n : ℤ) - 1)).eval z = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ z = (Real.cos ((k : ℝ) * Real.pi / n) : ℂ) := by
  classical
  let p := U ℂ ((n : ℤ) - 1)
  let f (k : ℕ) : ℂ := Real.cos ((k : ℝ) * Real.pi / n)
  let s := (Finset.Ico 1 n).image f
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have angle_pos (k : ℕ) (hk : 1 ≤ k) : 0 < (k : ℝ) * Real.pi / n :=
    div_pos (mul_pos (by exact_mod_cast (show 0 < k by omega)) Real.pi_pos) hn'
  have angle_lt (k : ℕ) (hk : k < n) : (k : ℝ) * Real.pi / n < Real.pi := by
    apply (div_lt_iff₀ hn').2
    rw [mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) Real.pi_pos
  have antitone_nodes {i j : ℕ} (hi : 1 ≤ i) (hj : j < n) (hij : i < j) :
      Real.cos ((j : ℝ) * Real.pi / n) < Real.cos ((i : ℝ) * Real.pi / n) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (angle_pos i hi).le (angle_lt j hj).le
      ((div_lt_div_iff_of_pos_right hn').2
        (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos))
  have hinj : Set.InjOn f (↑(Finset.Ico 1 n) : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_Ico.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_Ico.mp (Finset.mem_coe.mp hj)
    have he' : Real.cos ((i : ℝ) * Real.pi / n) =
        Real.cos ((j : ℝ) * Real.pi / n) := Complex.ofReal_injective he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((antitone_nodes hi'.1 hj'.2 hij).ne he'.symm)
    · exact hij
    · exact False.elim ((antitone_nodes hj'.1 hi'.2 hij).ne he')
  have hp : p ≠ 0 := U_ne_zero ℂ _ (by omega)
  have hdeg : p.natDegree = n - 1 := by
    dsimp [p]
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, natDegree_U_natCast]
  have hsub : s ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
    rw [Multiset.mem_toFinset, mem_roots hp]
    have hs := U_real_cos (θ := (k : ℝ) * Real.pi / n) (n := (n : ℤ) - 1)
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel, Int.cast_natCast,
      mul_angle hn, Real.sin_nat_mul_pi] at hs
    have hr := (mul_eq_zero.mp hs).resolve_right
      (Real.sin_pos_of_pos_of_lt_pi (angle_pos k hk₁) (angle_lt k hk₂)).ne'
    change p.eval (f k) = 0
    simpa only [p, f, ← complex_ofReal_eval_U, Complex.ofReal_eq_zero] using hr
  have he : s = p.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    calc
      p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := card_roots' p
      _ = s.card := hdeg.trans ((Finset.card_image_of_injOn hinj).trans (Nat.card_Ico 1 n)).symm
  change p.eval z = 0 ↔ _
  rw [← show IsRoot p z ↔ p.eval z = 0 from Iff.rfl, ← mem_roots hp,
    ← Multiset.mem_toFinset, ← he]
  simp only [s, Finset.mem_image, Finset.mem_Ico, f]
  constructor
  · rintro ⟨k, ⟨hk₁, hk₂⟩, rfl⟩
    exact ⟨k, hk₁, hk₂, rfl⟩
  · rintro ⟨k, hk₁, hk₂, rfl⟩
    exact ⟨k, ⟨hk₁, hk₂⟩, rfl⟩

end OMA.ChebyshevAux

open OMA.ChebyshevAux

theorem OMA.solution : type_of% @OMA.S_mo_395914.main := by
  intro n hn
  have hP := pell (n : ℤ)
  have hD (z : ℂ) : (T ℂ n).derivative.eval z = 0 ↔
      (U ℂ ((n : ℤ) - 1)).eval z = 0 := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast,
      mul_eq_zero, or_iff_right hn']
  refine ⟨hP, ?_, fun z => (hD z).trans (roots_U hn z), ?_⟩
  · intro z hz
    have h := congrArg (fun p : ℂ[X] => p.eval z) hP
    simp only [eval_sub, eval_pow, eval_one, eval_mul, eval_X, (hD z).mp hz,
      zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact mul_self_eq_one_iff.mp (by simpa only [pow_two] using sub_eq_zero.mp h)
  · intro k _ _
    rw [← complex_ofReal_eval_T, T_real_cos, Int.cast_natCast, mul_angle hn]
    exact_mod_cast Real.cos_nat_mul_pi k
