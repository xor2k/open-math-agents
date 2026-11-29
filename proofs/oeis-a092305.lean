import OMAStatements.S_oeis_a092305
import Mathlib

/-!
Disproof of A092305 conjecture: the formula asserts a(1) = 3, a(3) = 21, a(10) = 63. Since the
period modulo 3 is 3 and modulo 7 is 21, 21 is a period modulo 21 (CRT), so a(10) ≤ 21.
-/

namespace OMA.P_oeis_a092305

open OMA.S_oeis_a092305

theorem formula_one : formula 1 = 3 := by
  have h : (2 * 1 + 1).primeFactors = {3} := Nat.Prime.primeFactors (by norm_num)
  simp [formula, h]

theorem formula_three : formula 3 = 21 := by
  have h : (2 * 3 + 1).primeFactors = {7} := Nat.Prime.primeFactors (by norm_num)
  simp [formula, h]

theorem formula_ten : formula 10 = 63 := by
  have h : (2 * 10 + 1).primeFactors = {3, 7} := by
    rw [show 2 * 10 + 1 = 3 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  simp [formula, h]

theorem mem_of_a {n t : ℕ} (h : a n = t) (ht : 0 < t) : IsPeriod (2 * n + 1) t := by
  have hne : {t : ℕ | 0 < t ∧ IsPeriod (2 * n + 1) t}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    unfold a at h
    rw [hc, Nat.sInf_empty] at h
    omega
  have := Nat.sInf_mem hne
  unfold a at h
  rw [h] at this
  exact this.2

theorem period_mul {m t : ℕ} (h : IsPeriod m t) (j : ℕ) : IsPeriod m (t * j) := by
  obtain ⟨k₀, hk⟩ := h
  refine ⟨k₀, fun k hk' => ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have := hk (k + t * j) (by omega)
    rw [show k + t * (j + 1) = k + t * j + t by ring]
    exact this.trans ih

theorem crt {x y : ℚ} (h3 : x ≡ y [PMOD (3 : ℚ)]) (h7 : x ≡ y [PMOD (7 : ℚ)]) :
    x ≡ y [PMOD (21 : ℚ)] := by
  obtain ⟨z₁, hz₁⟩ := AddCommGroup.modEq_iff_zsmul'.1 h3
  obtain ⟨z₂, hz₂⟩ := AddCommGroup.modEq_iff_zsmul'.1 h7
  have hz : (z₁ * 3 : ℤ) = z₂ * 7 := by
    have : ((z₁ * 3 : ℤ) : ℚ) = ((z₂ * 7 : ℤ) : ℚ) := by
      push_cast
      simp only [zsmul_eq_mul] at hz₁ hz₂
      linarith
    exact_mod_cast this
  have h7d : (7 : ℤ) ∣ z₁ := by omega
  obtain ⟨w, hw⟩ := h7d
  refine AddCommGroup.modEq_iff_zsmul'.2 ⟨w, ?_⟩
  rw [hz₁, hw]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end OMA.P_oeis_a092305

open OMA.S_oeis_a092305 OMA.P_oeis_a092305 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092305.main) := by
  intro h
  have h1 : a 1 = 3 := (h 1).1.trans formula_one
  have h3 : a 3 = 21 := (h 3).1.trans formula_three
  have h10 : a 10 = 63 := (h 10).1.trans formula_ten
  have p3 := period_mul (mem_of_a h1 (by norm_num)) 7
  have p7 := mem_of_a h3 (by norm_num)
  obtain ⟨k₁, hk₁⟩ := p3
  obtain ⟨k₂, hk₂⟩ := p7
  have p21 : IsPeriod (2 * 10 + 1) 21 := by
    refine ⟨max k₁ k₂, fun k hk => ?_⟩
    have a3 := hk₁ k (le_of_max_le_left hk)
    have a7 := hk₂ k (le_of_max_le_right hk)
    norm_num at a3 a7 ⊢
    exact crt a3 a7
  have hle : a 10 ≤ 21 := Nat.sInf_le ⟨by norm_num, p21⟩
  omega
