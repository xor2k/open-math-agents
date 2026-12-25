import OMAStatements.S_mo_475035
import Mathlib

namespace OMA.P_mo_475035

open OMA.S_mo_475035

end OMA.P_mo_475035

open OMA.P_mo_475035 OMA.S_mo_475035 in
theorem OMA.solution : type_of% @OMA.S_mo_475035.main := by
  intro p hp
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G V _ _ hpV c1 L
    constructor
    · rw [map_nsmul, hpV]
    · rw [map_neg, map_nsmul]
      have hdecomp : p • c1 L = (p - 1) • c1 L + c1 L := by
        calc p • c1 L = ((p - 1) + 1) • c1 L := by rw [show p - 1 + 1 = p by omega]
          _ = (p - 1) • c1 L + 1 • c1 L := add_nsmul _ _ _
          _ = (p - 1) • c1 L + c1 L := by rw [one_nsmul]
      have hz : (p - 1) • c1 L + c1 L = 0 := hdecomp.symm.trans (hpV (c1 L))
      exact neg_eq_iff_add_eq_zero.mpr hz
  · intro G V _ _ hpV c1 A L hAL hAnL ⟨P, hP⟩
    have hc : c1 (-((p - 1 : ℕ) • L)) = c1 L := by
      rw [map_neg, map_nsmul]
      have hdecomp : p • c1 L = (p - 1) • c1 L + c1 L := by
        calc p • c1 L = ((p - 1) + 1) • c1 L := by rw [show p - 1 + 1 = p by omega]
          _ = (p - 1) • c1 L + 1 • c1 L := add_nsmul _ _ _
          _ = (p - 1) • c1 L + c1 L := by rw [one_nsmul]
      have hz : (p - 1) • c1 L + c1 L = 0 := hdecomp.symm.trans (hpV (c1 L))
      exact neg_eq_iff_add_eq_zero.mpr hz
    exact hAnL ((hP _).mpr (hc ▸ (hP _).mp hAL))
  · intro f
    constructor
    · rw [Polynomial.derivative_pow]
      rw [ZMod.natCast_self, map_zero, zero_mul, zero_mul]
    · have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
        have h : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, show p - 1 + 1 = p by omega, ZMod.natCast_self]
        rw [Nat.cast_one] at h
        exact eq_neg_of_add_eq_zero_left h
      rw [hp1, neg_smul, one_smul, neg_neg]
  · have h1eq : ((1 : ℤ) : ZMod p) = ((-(p - 1 : ℤ)) : ZMod p) := by
      have hsub : ((-(p - 1 : ℤ)) : ZMod p) - ((1 : ℤ) : ZMod p) = 0 := by
        push_cast; rw [ZMod.natCast_self]; ring
      exact (sub_eq_zero.mp hsub).symm
    have hp0 : ((p : ℤ) : ZMod p) = ((0 : ℤ) : ZMod p) := by
      simp [ZMod.natCast_self]
    have hno : ¬ ∃ P : ZMod p → Prop, ∀ d : ℤ, 0 < d ↔ P (d : ZMod p) := by
      rintro ⟨P, hP⟩
      have hpos : P ((1 : ℤ) : ZMod p) := (hP 1).mp (by omega)
      have hneg : 0 < (-(p - 1 : ℤ)) := (hP (-(p - 1 : ℤ))).mpr (by
        simp only [Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one,
          ZMod.natCast_self, zero_sub, neg_neg]
        simpa using hpos)
      omega
    have hsurj : ∀ c : ZMod p, (∃ d₁ : ℤ, 0 < d₁ ∧ (d₁ : ZMod p) = c) ∧
        (∃ d₂ : ℤ, d₂ < 0 ∧ (d₂ : ZMod p) = c) := fun c => by
      refine ⟨⟨(c.val : ℤ) + (p : ℤ), by omega, ?_⟩, ⟨(c.val : ℤ) - (p : ℤ), ?_, ?_⟩⟩
      · push_cast; simp [ZMod.natCast_self]
      · have hlt : c.val < p := ZMod.val_lt c; omega
      · push_cast; simp [ZMod.natCast_self]
    exact ⟨h1eq, by omega, by omega, hp0, hno, hsurj⟩
  · intro d hd h
    have h' : (p : ℤ) * d = 0 := by linarith
    have hp0 : (p : ℤ) ≠ 0 := by omega
    exact mul_ne_zero hp0 hd h'
