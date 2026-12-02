import OMAStatements.S_mo_495186
import Mathlib
namespace OMA.H495186

theorem bnd (a b c : ℕ) (h : OMA.S_mo_495186.Good a b c) : 9 * b ^ 2 ≤ 100 * a ^ 3 ∧ b < c := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  have hbc : b < c := by nlinarith
  refine ⟨?_, hbc⟩
  have e1 : (c:ℤ) + 1 ≤ a + b := by exact_mod_cast h1
  have e2 : (a:ℤ) ^ 2 + b ^ 2 < c ^ 2 := by exact_mod_cast h2
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hc' : (0:ℤ) < c := by exact_mod_cast hc
  have k1 : (c:ℤ)^2 ≤ (a+b-1)^2 := by nlinarith
  have k2 : 2*(b:ℤ) ≤ 2*a*b - ((c:ℤ)^2 - a^2 - b^2) := by nlinarith
  have k3 : 2*(a:ℤ)*b ≤ 2*a*b + ((c:ℤ)^2 - a^2 - b^2) := by nlinarith
  have k4 : 2*(b:ℤ) * (2*a*b) ≤ (2*a*b - ((c:ℤ)^2 - a^2 - b^2)) * (2*a*b + ((c:ℤ)^2 - a^2 - b^2)) :=
    mul_le_mul k2 k3 (by positivity) (by nlinarith)
  have k5 : 9 * (b:ℤ)^2 * (4*a) ≤ 100 * a^3 * (4*a) := by nlinarith
  have k6 : 9 * (b:ℤ)^2 ≤ 100 * a^3 := le_of_mul_le_mul_right k5 (by positivity)
  exact_mod_cast k6

end OMA.H495186

theorem OMA.solution : type_of% @OMA.S_mo_495186.main := by
  refine ⟨by unfold OMA.S_mo_495186.Good; norm_num, ?_, ?_⟩
  · intro a b c h
    by_contra hlt
    obtain ⟨hb, hbc⟩ := OMA.H495186.bnd a b c h
    have hcab := h.2.2.2.1
    have ha := h.1
    have : a ≤ 5 := by omega
    have : b ≤ 37 := by
      have : a^3 ≤ 125 := Nat.pow_le_pow_left (this) 3
      nlinarith
    unfold OMA.S_mo_495186.Good at h
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  · intro b c h
    obtain ⟨hb, hbc⟩ := OMA.H495186.bnd 6 b c h
    have hcab := h.2.2.2.1
    have : b ≤ 49 := by nlinarith
    unfold OMA.S_mo_495186.Good at h
    interval_cases b <;> interval_cases c <;> omega
