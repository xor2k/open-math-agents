import OMAStatements.S_mo_401492
import Mathlib

namespace OMA_Helpers
open MvPolynomial

lemma prodUpd {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (v : ℂ) (m : Fin n →₀ ℕ) :
    ∏ j, (Function.update z i v j) ^ m j = v ^ m i * ∏ j ∈ Finset.univ.erase i, z j ^ m j := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma aff {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (h : ∀ m ∈ P.support, ∀ i : Fin n, m i ≤ 1)
    (z : Fin n → ℂ) (i : Fin n) (w : ℂ) :
    eval (Function.update z i w) P = eval (Function.update z i 0) P
      + w * (eval (Function.update z i 1) P - eval (Function.update z i 0) P) := by
  rw [eval_eq', eval_eq', eval_eq', ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [prodUpd, prodUpd, prodUpd]
  have := h m hm i
  have : m i = 0 ∨ m i = 1 := by omega
  rcases this with h0 | h0 <;> rw [h0] <;> simp <;> ring

lemma part2 (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hs : (∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i)) < ‖P.coeff 0‖)
    (z : Fin n → ℂ) (hz : ∀ i, z i ∈ Metric.closedBall (0 : ℂ) r) : eval z P ≠ 0 := by
  have hnn : 0 ≤ ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i) :=
    Finset.sum_nonneg (fun m _ => by positivity)
  have h0 : (0 : Fin n →₀ ℕ) ∈ P.support := by
    by_contra hc
    rw [MvPolynomial.notMem_support_iff] at hc
    rw [hc] at hs
    simp at hs
    linarith
  rw [eval_eq', ← Finset.add_sum_erase _ _ h0]
  intro he
  have e1 : ‖∑ m ∈ P.support.erase 0, P.coeff m * ∏ i, z i ^ m i‖ ≤
      ∑ m ∈ P.support.erase 0, ‖P.coeff m‖ * r ^ (∑ i : Fin n, m i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro m _
    rw [norm_mul]
    gcongr
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro j _
    rw [norm_pow]
    have := hz j
    rw [mem_closedBall_zero_iff] at this
    gcongr
  have : ∑ m ∈ P.support.erase 0, P.coeff m * ∏ i, z i ^ m i = - (P.coeff 0 * ∏ i, z i ^ (0 : Fin n →₀ ℕ) i) := by
    linear_combination he
  rw [this] at e1
  simp at e1
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_401492.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n P hP z i c r hr
    obtain ⟨A, B, hAB⟩ : ∃ A B : ℂ, ∀ w, MvPolynomial.eval (Function.update z i w) P = A + w * B :=
      ⟨_, _, OMA_Helpers.aff P hP z i⟩
    have hB : MvPolynomial.eval (Function.update z i 1) P - MvPolynomial.eval (Function.update z i 0) P = B := by
      rw [hAB 1, hAB 0]; ring
    rw [hB, hAB c]
    simp only [Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨w, hw, h0⟩
      rw [hAB w] at h0
      have : A + c * B = B * (c - w) := by linear_combination h0
      rw [this, norm_mul]
      have := norm_sub_rev c w
      nlinarith [norm_nonneg B]
    · intro h
      by_cases hB0 : B = 0
      · have hA : A = 0 := by
          rw [hB0] at h
          simpa using h
        refine ⟨c, by simp [hr], ?_⟩
        rw [hAB, hA, hB0]; ring
      · refine ⟨-A / B, ?_, ?_⟩
        · have hBn : 0 < ‖B‖ := norm_pos_iff.mpr hB0
          have : -A / B - c = -(A + c * B) / B := by field_simp; ring
          rw [this, norm_div, norm_neg, div_le_iff₀ hBn]
          linarith
        · rw [hAB]
          field_simp
          try ring
  · exact fun n P r hr hs z hz => OMA_Helpers.part2 n P r hr hs z hz
  · refine ⟨?_, ![Complex.I, Complex.I], ?_, ?_⟩
    · intro m hm i
      have hd := MvPolynomial.monomial_le_degreeOf i hm
      refine hd.trans ?_
      have hX : ∀ j k : Fin 2, MvPolynomial.degreeOf k (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ) = if k = j then 1 else 0 :=
        fun j k => MvPolynomial.degreeOf_X k j
      unfold OMA.S_mo_401492.examplePoly
      have m1 : MvPolynomial.degreeOf i (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ≤ 1 := by
        refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
        rw [hX, hX]
        fin_cases i <;> simp
      have m2 : MvPolynomial.degreeOf i (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ≤ 1 := by
        rw [hX]; split_ifs <;> simp
      have m3 : MvPolynomial.degreeOf i (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ≤ 1 := by
        rw [hX]; split_ifs <;> simp
      have m4 : MvPolynomial.degreeOf i (1 : MvPolynomial (Fin 2) ℂ) ≤ 1 := by
        rw [MvPolynomial.degreeOf_one]; omega
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ((MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le m1 m2)) m3)) m4)
    · intro i
      fin_cases i <;> simp
    · simp [OMA.S_mo_401492.examplePoly]
