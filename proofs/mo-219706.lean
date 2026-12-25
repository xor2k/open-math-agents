import OMAStatements.S_mo_219706

open OMA.S_mo_219706

theorem OMA.solution : type_of% @OMA.S_mo_219706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Fin.sum_univ_four] at hx
    refine ⟨?_, ?_, ?_⟩
    · intro a
      fin_cases a <;> simp [frame, Fin.sum_univ_four] <;> ring
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [frame, Fin.sum_univ_four] <;> linarith
    · intro a
      funext i
      fin_cases a <;> fin_cases i <;> simp [frame]
  · intro p hp G _
    refine ⟨fun e => ?_⟩
    have : NeZero p := ⟨by omega⟩
    have : Finite (G × G) := Finite.of_equiv _ e.toEquiv
    have : Finite G := Finite.of_injective (fun a : G => (a, (0 : G)))
      (fun a b h => congrArg Prod.fst h)
    have hc : p = Nat.card G * Nat.card G := by
      rw [← Nat.card_prod, ← Nat.card_congr e.toEquiv, Nat.card_zmod]
    have h0 : Nat.card G • (1 : ZMod p) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      exact Prod.ext card_nsmul_eq_zero' card_nsmul_eq_zero'
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hle := Nat.le_of_dvd hpos h0
    have h1 : Nat.card G = 1 := by
      have : Nat.card G * Nat.card G ≤ Nat.card G * 1 := by omega
      have := Nat.le_of_mul_le_mul_left this hpos
      omega
    rw [h1] at hc
    omega
  · rintro m ⟨⟨a, r, c, s⟩, hr, h⟩ ⟨⟨a', r', c', s'⟩, hr', h'⟩ e
    simp only [Prod.mk.injEq] at e hr hr' h h'
    obtain ⟨e1, e2, e3⟩ := e
    have hrr : r ^ 2 = r' ^ 2 := by
      have : (r * c) ^ 2 + (r * s) ^ 2 = (r' * c') ^ 2 + (r' * s') ^ 2 := by rw [e2, e3]
      linear_combination this - r ^ 2 * h + r' ^ 2 * h'
    have er : r = r' := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 hrr
    subst er
    have ec := mul_left_cancel₀ hr.ne' e2
    have es := mul_left_cancel₀ hr.ne' e3
    subst e1 ec es
    rfl
