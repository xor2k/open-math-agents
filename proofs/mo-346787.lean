import OMAStatements.S_mo_346787
import Mathlib

open OMA.S_mo_346787

namespace O262M346787

lemma lin_deriv {n : ℕ} (a b c : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ k, 2 * (a k + t * b k) * c k) (∑ k, 2 * b k * c k) 0 := by
  refine HasDerivAt.fun_sum fun k _ => ?_
  have := ((((hasDerivAt_id' (0 : ℝ)).mul_const (b k)).const_add (a k)).const_mul 2).mul_const (c k)
  exact this.congr_deriv (by ring)

lemma sq_deriv {n : ℕ} (a b : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ k, (a k + t * b k) ^ 2) (∑ k, 2 * a k * b k) 0 := by
  refine HasDerivAt.fun_sum fun k _ => ?_
  have := (((hasDerivAt_id' (0 : ℝ)).mul_const (b k)).const_add (a k)).pow 2
  exact this.congr_deriv (by simp)

lemma dC_eq (n : ℕ) (x w : (Fin n → ℝ) × (Fin n → ℝ)) :
    dC n x w = ∑ k, 2 * x.2 k * w.1 k := by
  have e : (fun t : ℝ => phi n (x + t • J n w)) = fun t => ∑ k, (x.2 k + t * w.1 k) ^ 2 := by
    funext t
    simp [phi, J]
  unfold dC
  rw [e]
  exact (sq_deriv _ _).deriv

lemma omegaPhi_eq (n : ℕ) (x v w : (Fin n → ℝ) × (Fin n → ℝ)) :
    omegaPhi n x v w = 2 * omegaCan n v w := by
  have e1 : (fun t : ℝ => dC n (x + t • v) w) = fun t => ∑ k, 2 * (x.2 k + t * v.2 k) * w.1 k := by
    funext t
    simp [dC_eq]
  have e2 : (fun t : ℝ => dC n (x + t • w) v) = fun t => ∑ k, 2 * (x.2 k + t * w.2 k) * v.1 k := by
    funext t
    simp [dC_eq]
  unfold omegaPhi
  rw [e1, e2, (lin_deriv _ _ _).deriv, (lin_deriv _ _ _).deriv]
  simp only [omegaCan, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma tame (n : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ)) (hv : v ≠ 0) : 0 < omegaCan n v (J n v) := by
  have hex : ∃ k, v.1 k ≠ 0 ∨ v.2 k ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext k
    · exact (h k).1
    · exact (h k).2
  obtain ⟨k0, hk0⟩ := hex
  unfold omegaCan J
  apply Finset.sum_pos'
  · intro k _
    simp only [Pi.neg_apply]
    nlinarith [sq_nonneg (v.1 k), sq_nonneg (v.2 k)]
  · refine ⟨k0, Finset.mem_univ _, ?_⟩
    simp only [Pi.neg_apply]
    rcases hk0 with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (v.2 k0)]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (v.1 k0)]

end O262M346787

theorem OMA.solution : type_of% @OMA.S_mo_346787.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    ext k <;> simp [J]
  · intro v
    funext k
    simp only [toC, J, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
    linear_combination (-(v.2 k : ℂ)) * Complex.I_sq
  · intro x m
    simp [phi]
  · intro c x hx k
    have h1 : x.2 k ^ 2 ≤ c := by
      refine le_trans ?_ hx
      exact Finset.single_le_sum (f := fun k => x.2 k ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ k)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h1
  · exact O262M346787.omegaPhi_eq n
  · intro v w
    simp only [omegaCan, J, Pi.neg_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  · exact O262M346787.tame n
  · intro x v hv
    rw [O262M346787.omegaPhi_eq]
    have := O262M346787.tame n v hv
    linarith
  · intro x v w
    rw [O262M346787.omegaPhi_eq]
    simp only [omegaCan, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
