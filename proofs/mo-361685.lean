import OMAStatements.S_mo_361685
import Mathlib

namespace OMA_Helpers

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem tri (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
  rw [this, Nat.add_mul_div_right _ _ two_pos]

theorem totient_moeb (n : ℕ) (hn : 0 < n) :
    (Nat.totient n : ℤ) = ∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ) := by
  have := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n => (Nat.totient n : ℤ))
    (g := fun n => (n : ℤ))).mp (fun n _ => by exact_mod_cast Nat.sum_totient n) n hn
  rw [← this]
  simp only [Int.cast_id]
  exact Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℤ) * (b : ℤ))

theorem part6 (Q : ℕ) : (∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℤ)) =
    ∑ d ∈ Finset.Icc 1 Q, (μ d : ℤ) * (((Q / d) * (Q / d + 1) / 2 : ℕ) : ℤ) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : ∑ d ∈ Finset.Icc 1 Q, (μ d : ℤ) * (((Q / d) * (Q / d + 1) / 2 : ℕ) : ℤ)
        = ∑ d ∈ Finset.Icc 1 (Q + 1), (μ d : ℤ) * (((Q / d) * (Q / d + 1) / 2 : ℕ) : ℤ) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp [Nat.div_eq_of_lt (Nat.lt_succ_self Q)]
    rw [h1]
    have h2 : ∀ d ∈ Finset.Icc 1 (Q + 1),
        (μ d : ℤ) * ((((Q + 1) / d) * ((Q + 1) / d + 1) / 2 : ℕ) : ℤ) =
        (μ d : ℤ) * (((Q / d) * (Q / d + 1) / 2 : ℕ) : ℤ) +
          if d ∣ Q + 1 then (μ d : ℤ) * (((Q + 1) / d : ℕ) : ℤ) else 0 := by
      intro d _
      rw [Nat.succ_div]
      split_ifs with h
      · rw [tri]; push_cast; ring
      · simp
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, add_right_inj, ← Finset.sum_filter]
    have h3 : Finset.filter (· ∣ Q + 1) (Finset.Icc 1 (Q + 1)) = (Q + 1).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
    rw [h3, totient_moeb _ (by omega)]

theorem part6b (Q : ℕ) : ∑ q ∈ Finset.Icc 1 Q, Nat.totient q ≤ Q * (Q + 1) / 2 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), tri]
    have := Nat.totient_le (Q + 1)
    omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_361685.main := by
  open OMA.S_mo_361685 in
  refine ⟨?_, ?_, ?_, ?_, ?_, fun Q => ⟨OMA_Helpers.part6 Q, OMA_Helpers.part6b Q⟩⟩
  · intro d q _ χ u v a
    have hN : quadNorm d (quadMul d u v) = quadNorm d u * quadNorm d v := by
      simp only [quadNorm, quadMul]; ring
    refine ⟨hN, ?_, ?_, ?_⟩
    · unfold normChar; rw [hN]; push_cast; exact map_mul χ _ _
    · simp [normChar, quadNorm]
    · simp only [normChar, quadNorm]; push_cast; simp [map_pow]
  · intro α β c X χF h
    rcases h with rfl | rfl | rfl <;> simp [localGL2] <;> ring
  · intro D D₁ D₂ p h
    rw [← h, jacobiSym.mul_left]
  · intro D hD
    apply ((Set.finite_Icc (-|D|) |D|).prod (Set.finite_Icc (-|D|) |D|)).subset
    rintro ⟨a, b⟩ h
    simp only [Set.mem_setOf_eq] at h
    have ha : a ≠ 0 := by rintro rfl; simp at h; exact hD h.symm
    have hb : b ≠ 0 := by rintro rfl; simp at h; exact hD h.symm
    have h1 : 1 ≤ |a| := Int.one_le_abs ha
    have h2 : 1 ≤ |b| := Int.one_le_abs hb
    have hab : |D| = |a| * |b| := by rw [← h, abs_mul]
    have e1 : |a| ≤ |D| := by nlinarith
    have e2 : |b| ≤ |D| := by nlinarith
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp e1, abs_le.mp e2⟩
  · intro Q hQ
    rw [Real.log_pow, Real.log_pow]
    have : Real.log Q ≠ 0 := (Real.log_pos hQ).ne'
    push_cast
    field_simp
    norm_num
