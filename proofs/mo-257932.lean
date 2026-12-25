import OMAStatements.S_mo_257932

open OMA.S_mo_257932

namespace O259W257932

theorem theta_wd (N p : ℕ) (hN : 0 < N) (hev : Even (N * p)) (a a' : ℤ)
    (h : (a : ZMod N) = (a' : ZMod N)) : theta N p a = theta N p a' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a a' N).mp h
  obtain ⟨m, hm⟩ := hev
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ha' : a' = a + N * k := by linarith
  have hmC : (N : ℂ) * (p : ℂ) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
  unfold theta
  have key : (Real.pi : ℂ) * Complex.I * ((p : ℂ) * ((a' : ℤ) : ℂ) ^ 2 / (N : ℂ)) =
      (Real.pi : ℂ) * Complex.I * ((p : ℂ) * ((a : ℤ) : ℂ) ^ 2 / (N : ℂ)) +
        (((p : ℤ) * a * k + (m : ℤ) * k ^ 2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [ha']
    push_cast
    have e : (p : ℂ) * ((a : ℂ) + (N : ℂ) * (k : ℂ)) ^ 2 / (N : ℂ) =
        (p : ℂ) * (a : ℂ) ^ 2 / (N : ℂ) + 2 * (p : ℂ) * (a : ℂ) * (k : ℂ) +
          (k : ℂ) ^ 2 * ((N : ℂ) * (p : ℂ)) := by
      field_simp
      ring
    rw [e, hmC]
    ring
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem theta_add (N p : ℕ) (a b : ℤ) :
    theta N p (a + b) = theta N p a * theta N p b * monodromy N p a b := by
  unfold theta monodromy
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mono_one (N p : ℕ) (hN : 0 < N) (a b : ℤ) :
    monodromy N p a b = 1 ↔ (N : ℤ) ∣ (p : ℤ) * a * b := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  unfold monodromy
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have e1 : (p : ℂ) * (a : ℂ) * (b : ℂ) / (N : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hn]
      ring
    rw [div_eq_iff hN'] at e1
    have e2 : (((p : ℤ) * a * b : ℤ) : ℂ) = (((N : ℤ) * n : ℤ) : ℂ) := by
      push_cast
      rw [e1]
      ring
    exact_mod_cast e2
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have e2 : (((p : ℤ) * a * b : ℤ) : ℂ) = (((N : ℤ) * n : ℤ) : ℂ) := by rw [hn]
    push_cast at e2
    rw [e2]
    field_simp

theorem cards (N p : ℕ) (hN : 0 < N) :
    Nat.card (transparent N p) = Nat.gcd N p ∧
    Nat.card (ZMod N ⧸ gaugeShift N p) = Nat.gcd N p ∧
    Nat.card (allowedB N p) = Nat.gcd N p := by
  have : NeZero N := ⟨hN.ne'⟩
  set f : ZMod N →+ ZMod N := AddMonoidHom.mulLeft (p : ZMod N) with hf
  have hrange : f.range = AddSubgroup.zmultiples (p : ZMod N) := by
    ext x
    rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(ZMod.cast y : ℤ), ?_⟩
      rw [zsmul_eq_mul, ZMod.intCast_zmod_cast, hf, AddMonoidHom.coe_mulLeft, mul_comm]
    · rintro ⟨k, rfl⟩
      refine ⟨(k : ZMod N), ?_⟩
      rw [zsmul_eq_mul, hf, AddMonoidHom.coe_mulLeft, mul_comm]
  have hT : transparent N p = (f.ker : Set (ZMod N)) := by
    ext a
    simp only [transparent, SetLike.mem_coe, AddMonoidHom.mem_ker, hf,
      AddMonoidHom.coe_mulLeft]
    constructor
    · intro h
      simpa using h 1
    · intro h b
      rw [h, zero_mul]
  have hB : allowedB N p = (f.ker : Set (ZMod N)) := by
    ext a
    simp [allowedB, hf]
  have hg : Nat.gcd N p ∣ N := Nat.gcd_dvd_left N p
  have hgpos : 0 < Nat.gcd N p := Nat.gcd_pos_of_pos_left p hN
  have hq : 0 < N / Nat.gcd N p := Nat.div_pos (Nat.le_of_dvd hN hg) hgpos
  have hNg : N / Nat.gcd N p * Nat.gcd N p = N := Nat.div_mul_cancel hg
  have hrc : Nat.card f.range = N / Nat.gcd N p := by
    rw [hrange, Nat.card_zmultiples, ZMod.addOrderOf_coe p hN.ne']
  have hkc : Nat.card f.ker = Nat.gcd N p := by
    have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, hrc,
      Nat.card_zmod] at e
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [← e, hNg]
  have hqc : Nat.card (ZMod N ⧸ f.range) = Nat.gcd N p := by
    have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
    rw [hrc, Nat.card_zmod] at e
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [← e, mul_comm, hNg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT]
    exact hkc
  · exact hqc
  · rw [hB]
    exact hkc

end O259W257932

open O259W257932 in
theorem OMA.solution : type_of% @OMA.S_mo_257932.main := by
  intro N p hN
  obtain ⟨c1, c2, c3⟩ := cards N p hN
  have f1 : Nat.card (Fin 3 → ZMod N ⧸ gaugeShift N p) = Nat.gcd N p ^ 3 := by
    rw [Nat.card_fun, c2, Nat.card_eq_fintype_card, Fintype.card_fin]
  have f2 : Nat.card (Fin 3 → transparent N p) = Nat.gcd N p ^ 3 := by
    rw [Nat.card_fun, c1, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨fun hev => theta_wd N p hN hev, theta_add N p, mono_one N p hN, c1, c2, c3,
    by rw [f1, f2], f2, ?_⟩
  have h0 : (0 : ZMod N) ∈ transparent N p := by
    intro b
    simp
  constructor
  · intro h
    rw [← c1, h, Nat.card_unique]
  · intro h
    rw [← c1] at h
    obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.mp h
    ext a
    simp only [Set.mem_singleton_iff]
    constructor
    · intro ha
      have := Subsingleton.elim (⟨a, ha⟩ : transparent N p) ⟨0, h0⟩
      simpa using this
    · rintro rfl
      exact h0
