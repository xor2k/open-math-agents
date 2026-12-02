import OMAStatements.S_mo_227924
import Mathlib

open OMA.S_mo_227924 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227924.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes ((⌈|C|⌉₊ + 2)^2)
  have : Fact p.Prime := ⟨hpp⟩
  have hp1 : 1 ≤ p := hpp.one_lt.le
  set s := Real.sqrt p with hs
  have hs2 : s * s = p := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hN : ((⌈|C|⌉₊ : ℝ) + 2) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hp
  have hCle : |C| ≤ ⌈|C|⌉₊ := Nat.le_ceil _
  have hs2' : 2 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) ⌈|C|⌉₊]
  have hcard : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hpp]
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hcardR : ((Finset.univ : Finset (ZMod p)ˣ).card : ℝ) = p - 1 := by
    rw [hcard, Nat.cast_sub hp1]; simp
  have h := hC p hp1 0 0 Finset.univ ⟨0, fun q _ _ => ⟨-q, Finset.mem_univ _, by simp⟩⟩ (by
      rw [hcardR]; nlinarith) 
  have hK : Kl p 0 0 Finset.univ = ((p:ℂ) - 1) := by
    have : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := hcard
    have h1 : ∀ q ∈ (Finset.univ : Finset (ZMod p)ˣ), e p (((q : ZMod p) * ((0:ℤ):ZMod p) + ((0:ℤ):ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p))) = 1 := by
      intro q _
      have h0 : (q : ZMod p) * ((0:ℤ):ZMod p) + ((0:ℤ):ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p) = 0 := by
        rw [Int.cast_zero, mul_zero, zero_mul, add_zero]
      rw [h0]
      unfold e
      rw [ZMod.val_zero]
      simp
    unfold Kl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, this]
    simp [Nat.cast_sub hp1]
  rw [hK] at h
  have : ‖((p:ℂ) - 1)‖ = (p:ℝ) - 1 := by
    have : ((p:ℂ) - 1) = (((p:ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [this] at h
  nlinarith [abs_nonneg C, le_abs_self C]
