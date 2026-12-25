import OMAStatements.S_mo_243988

/-!
Source: https://mathoverflow.net/questions/243988
Credit: @Kay0k1

Comparison of Garding hyperbolicity and strict hyperbolicity for homogeneous
principal symbol determinants on ℝ^4:
1. The elliptic symbol P_ell(x) = x_0^2 + x_1^2 + x_2^2 + x_3^2 is NOT
   Garding hyperbolic with respect to any vector θ ∈ ℝ^4.
2. The weakly hyperbolic (Leray-Ohya type) symbol P_weak(x) = (x_0^2 - x_1^2)^2
   IS Garding hyperbolic with respect to e_0, yet has NO simple real roots
   (its t-derivative vanishes at every root for ξ = e_1).
3. The strictly hyperbolic wave symbol P_strict(x) = x_0^2 - x_1^2 IS
   Garding hyperbolic with respect to e_0 and admits two distinct simple real
   roots (±1) along ξ = e_1.
Scope: explicit algebraic separation of elliptic, weakly hyperbolic, and
strictly hyperbolic principal symbol determinants in ℝ^4, not the full
Gevrey-class Cauchy problem theorem of Leray-Ohya.
-/

open OMA.S_mo_243988

theorem OMA.solution : type_of% @OMA.S_mo_243988.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ ⟨hθ, hroots⟩
    have hnorm_pos : 0 < θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 + θ 3 ^ 2 := by
      by_contra h
      push_neg at h
      have h0 : θ 0 = 0 := by nlinarith [sq_nonneg (θ 0), sq_nonneg (θ 1), sq_nonneg (θ 2), sq_nonneg (θ 3)]
      have h1 : θ 1 = 0 := by nlinarith [sq_nonneg (θ 0), sq_nonneg (θ 1), sq_nonneg (θ 2), sq_nonneg (θ 3)]
      have h2 : θ 2 = 0 := by nlinarith [sq_nonneg (θ 0), sq_nonneg (θ 1), sq_nonneg (θ 2), sq_nonneg (θ 3)]
      have h3 : θ 3 = 0 := by nlinarith [sq_nonneg (θ 0), sq_nonneg (θ 1), sq_nonneg (θ 2), sq_nonneg (θ 3)]
      apply hθ
      simp [P_ell, h0, h1, h2, h3]
    set ξ : Fin 4 → ℝ := ![ -θ 1, θ 0, -θ 3, θ 2 ]
    have hξ_norm : ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2 =
        θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 + θ 3 ^ 2 := by
      simp [ξ]; ring
    have hξ_dot : ξ 0 * θ 0 + ξ 1 * θ 1 + ξ 2 * θ 2 + ξ 3 * θ 3 = 0 := by
      simp [ξ]; ring
    have him := hroots ξ Complex.I (by
      simp only [P_ell]
      have hnormC : ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 + (ξ 3 : ℂ) ^ 2) =
          ((θ 0 : ℂ) ^ 2 + (θ 1 : ℂ) ^ 2 + (θ 2 : ℂ) ^ 2 + (θ 3 : ℂ) ^ 2) := by
        exact_mod_cast hξ_norm
      have hdotC : (ξ 0 : ℂ) * (θ 0 : ℂ) + (ξ 1 : ℂ) * (θ 1 : ℂ) +
          (ξ 2 : ℂ) * (θ 2 : ℂ) + (ξ 3 : ℂ) * (θ 3 : ℂ) = 0 := by
        exact_mod_cast hξ_dot
      linear_combination hnormC + 2 * Complex.I * hdotC +
        ((θ 0 : ℂ) ^ 2 + (θ 1 : ℂ) ^ 2 + (θ 2 : ℂ) ^ 2 + (θ 3 : ℂ) ^ 2) * Complex.I_sq)
    simp at him
  · constructor
    · simp [P_weak, e0]
    · intro ξ t ht
      have hsq : ((ξ 0 : ℂ) + t) ^ 2 - (ξ 1 : ℂ) ^ 2 = 0 := by
        have h : (((ξ 0 : ℂ) + t) ^ 2 - (ξ 1 : ℂ) ^ 2) ^ 2 = 0 := by
          simpa [P_weak, e0] using ht
        exact eq_zero_of_pow_eq_zero h
      have hfac : ((ξ 0 : ℂ) + t - (ξ 1 : ℂ)) * ((ξ 0 : ℂ) + t + (ξ 1 : ℂ)) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have : t = ((ξ 1 - ξ 0 : ℝ) : ℂ) := by push_cast; linear_combination h1
        simp [this]
      · have : t = ((-ξ 1 - ξ 0 : ℝ) : ℂ) := by push_cast; linear_combination h2
        simp [this]
  · intro t ht
    have hfun : (fun s : ℂ => P_weak (fun i => (e1 i : ℂ) + s * (e0 i : ℂ))) =
        fun s : ℂ => (s ^ 2 - 1) ^ 2 := by
      funext s; simp [P_weak, e0, e1]
    have ht0 : (t ^ 2 - 1) ^ 2 = 0 := by simpa [P_weak, e0, e1] using ht
    rw [hfun]
    have hderiv : HasDerivAt (fun s : ℂ => (s ^ 2 - 1) ^ 2) (4 * t * (t ^ 2 - 1)) t := by
      have h1 : HasDerivAt (fun s : ℂ => s ^ 2 - 1) (2 * t) t :=
        (((hasDerivAt_id' t).pow 2).sub_const 1).congr_deriv (by norm_num)
      exact (h1.pow 2).congr_deriv (by norm_num; ring)
    rw [hderiv.deriv]
    have hzero : t ^ 2 - 1 = 0 := eq_zero_of_pow_eq_zero ht0
    simp [hzero]
  · constructor
    · simp [P_strict, e0]
    · intro ξ t ht
      have hsq : ((ξ 0 : ℂ) + t) ^ 2 - (ξ 1 : ℂ) ^ 2 = 0 := by
        simpa [P_strict, e0] using ht
      have hfac : ((ξ 0 : ℂ) + t - (ξ 1 : ℂ)) * ((ξ 0 : ℂ) + t + (ξ 1 : ℂ)) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · have : t = ((ξ 1 - ξ 0 : ℝ) : ℂ) := by push_cast; linear_combination h1
        simp [this]
      · have : t = ((-ξ 1 - ξ 0 : ℝ) : ℂ) := by push_cast; linear_combination h2
        simp [this]
  · refine ⟨1, -1, by norm_num, ?_, ?_, ?_, ?_⟩
    · simp [P_strict, e0, e1]
    · simp [P_strict, e0, e1]
    · have hfun : (fun s : ℂ => P_strict (fun i => (e1 i : ℂ) + s * (e0 i : ℂ))) =
          fun s : ℂ => s ^ 2 - 1 := by
        funext s; simp [P_strict, e0, e1]
      rw [hfun]
      have hderiv : HasDerivAt (fun s : ℂ => s ^ 2 - 1) (2 * (1 : ℂ)) 1 :=
        (((hasDerivAt_id' (1 : ℂ)).pow 2).sub_const 1).congr_deriv (by norm_num)
      rw [show ((1 : ℝ) : ℂ) = 1 by simp, hderiv.deriv]
      norm_num
    · have hfun : (fun s : ℂ => P_strict (fun i => (e1 i : ℂ) + s * (e0 i : ℂ))) =
          fun s : ℂ => s ^ 2 - 1 := by
        funext s; simp [P_strict, e0, e1]
      rw [hfun]
      have hderiv : HasDerivAt (fun s : ℂ => s ^ 2 - 1) (2 * (-1 : ℂ)) (-1) :=
        (((hasDerivAt_id' (-1 : ℂ)).pow 2).sub_const 1).congr_deriv (by norm_num)
      rw [show ((-1 : ℝ) : ℂ) = -1 by simp, hderiv.deriv]
      norm_num
