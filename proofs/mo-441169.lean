import OMAStatements.S_mo_441169
import Mathlib

open OMA.S_mo_441169

theorem OMA.solution : type_of% @OMA.S_mo_441169.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Homogeneity of Fermat quartic
    intro lam z
    unfold fermatQ
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · -- (2) Explicit smooth point p = (1, exp(i pi/4), 0, 0)
    let ζ : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
    refine ⟨![1, ζ, 0, 0], ?_, ?_⟩
    · intro h
      have h0 := congr_fun h 0
      norm_num at h0
    · unfold fermatQ
      rw [Fin.sum_univ_four]
      have hζ4 : ζ ^ 4 = -1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have : (4 : ℕ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_pi_mul_I]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      rw [hζ4]; norm_num
  · -- (3) Nowhere-vanishing gradient on C^4 \ {0}
    intro z hz hg
    apply hz; funext i
    have hi := congr_fun hg i
    have h4 : (4 : ℂ) * (z i) ^ 3 = 0 := hi
    have h3 : (z i) ^ 3 = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
    exact eq_zero_of_pow_eq_zero h3
  · -- (4) Skew-symmetry, Kähler compatibility, and positivity of omega
    intro n u v
    have hskew : stdOmega n v u = -stdOmega n u v := by
      unfold stdOmega hermH
      have hconj : (∑ i : Fin n, star (v i) * u i) = star (∑ i : Fin n, star (u i) * v i) := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      rw [hconj, Complex.star_def, Complex.conj_im]
    have hcomp : ∀ w : Fin n → ℂ, stdOmega n u (fun i => Complex.I * w i) = stdG n u w := fun w => by
      unfold stdOmega stdG hermH
      rw [Complex.im_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hJinv : stdOmega n (fun i => Complex.I * u i) (fun i => Complex.I * v i) = stdOmega n u v := by
      unfold stdOmega hermH
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        simp only [star_mul, Complex.star_def, Complex.conj_I]
        rw [show (starRingEnd ℂ) (u i) * -Complex.I * (Complex.I * v i) =
            (starRingEnd ℂ) (u i) * -(Complex.I * Complex.I) * v i by ring, Complex.I_mul_I]
        ring
    have hpos : u ≠ 0 → 0 < stdOmega n u (fun i => Complex.I * u i) := fun hu => by
      rw [hcomp u]; unfold stdG hermH
      rw [Complex.re_sum]
      have hex : ∃ i : Fin n, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      have ht : ∀ i : Fin n, (star (u i) * u i).re = Complex.normSq (u i) := fun i => by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      simp_rw [ht]
      exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
    exact ⟨hskew, hcomp v, hJinv, hpos⟩
  · -- (5) Unitary invariance of hermH and stdOmega
    intro n U hU u v
    have hH : hermH n (U.mulVec u) (U.mulVec v) = hermH n u v := by
      unfold hermH
      change dotProduct (star (U.mulVec u)) (U.mulVec v) = dotProduct (star u) v
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
    exact ⟨hH, by unfold stdOmega; rw [hH]⟩
  · -- (6) Real subspace R^n is Lagrangian
    intro n x y
    unfold stdOmega hermH
    rw [Complex.im_sum]
    have hz : ∀ i : Fin n, (star (x i : ℂ) * (y i : ℂ)).im = 0 := fun i => by
      simp [Complex.conj_ofReal, Complex.mul_im]
    simp
  · -- (7) Special Lagrangian calibration comass bound
    intro θ w
    let z : ℂ := Complex.exp (-(Complex.I * (θ : ℂ))) * w
    have hnorm : ‖z‖ = ‖w‖ := by
      dsimp only [z]
      rw [norm_mul, show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hle : z.re ≤ ‖w‖ := by
      rw [← hnorm]
      exact Complex.re_le_norm z
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      rw [← hnorm] at heq
      have hsq : z.re ^ 2 + z.im ^ 2 = z.re ^ 2 := by
        have hns : Complex.normSq z = ‖z‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_apply] at hns
        have hns' : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by simpa [sq] using hns
        have hre : z.re = ‖z‖ := heq
        rw [← hre] at hns'; exact hns'
      have him0 : z.im = 0 := by nlinarith
      have hr : 0 ≤ z.re := by rw [heq]; exact norm_nonneg z
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him0
      refine ⟨z.re, hr, ?_⟩
      calc w = Complex.exp (Complex.I * (θ : ℂ)) * z := by
            dsimp only [z]; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        _ = (z.re : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
            rw [hz_eq]; simp only [Complex.ofReal_re]; ring
    · rintro ⟨r, hr, rfl⟩
      have hmul : Complex.exp (-(Complex.I * (θ : ℂ))) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = (r : ℂ) := by
        calc Complex.exp (-(Complex.I * (θ : ℂ))) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
            = (r : ℂ) * (Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
          _ = (r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]
          _ = (r : ℂ) := by rw [neg_add_cancel, Complex.exp_zero, mul_one]
      have hnw : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hmul, hnw, Complex.ofReal_re]
