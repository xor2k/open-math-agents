import OMAStatements.S_mo_249243

namespace OMA.Mo249243

open OMA.S_mo_249243

private noncomputable def monomial (n : ℤ) : K := HahnSeries.single n 1

private theorem monomial_order (n : ℤ) : (monomial n).order = n :=
  HahnSeries.order_single one_ne_zero

private theorem monomial_pow (n : ℤ) (m : ℕ) :
    monomial n ^ m = monomial (m • n) := by
  simp [monomial, HahnSeries.single_pow]

private theorem monomial_mul (m n : ℤ) :
    monomial m * monomial n = monomial (m + n) := by
  simp [monomial, HahnSeries.single_mul_single]

private theorem identity_two : attainable identityChart cubicMap ![1, 0, 1] 2 := by
  refine ⟨monomial 0, monomial 1, monomial (-2), ?_, ?_⟩
  · intro i
    fin_cases i
    · change reducesTo (monomial 0 ^ 3) 1
      rw [monomial_pow, smul_zero]
      simp [reducesTo, monomial]
    · change reducesTo (monomial 1 ^ 3) 0
      rw [monomial_pow]
      change reducesTo (monomial 3) 0
      simp [reducesTo, monomial]
    · change reducesTo (monomial 1 ^ 2 * monomial (-2)) 1
      rw [monomial_pow, monomial_mul]
      change reducesTo (monomial 0) 1
      simp [reducesTo, monomial]
  · intro s hs
    simp only [identityChart, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num [monomial_order]

private theorem veronese_bound {k : ℕ}
    (h : attainable veroneseChart cubicMap ![1, 0, 1] k) : 4 ≤ k := by
  obtain ⟨a, b, c, hr, hs⟩ := h
  have hb : reducesTo (b ^ 3) 0 := hr 1
  have hbc : reducesTo (b ^ 2 * c) 1 := hr 2
  have hcoeff : (b ^ 2 * c).coeff 0 ≠ 0 := by rw [hbc.2]; exact one_ne_zero
  have hprod : b ^ 2 * c ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hcoeff
  have hb2 : b ^ 2 ≠ 0 := fun h0 => hprod (by rw [h0, zero_mul])
  have hc : c ≠ 0 := fun h0 => hprod (by rw [h0, mul_zero])
  have hb0 : b ≠ 0 := fun h0 => hb2 (by simp [h0])
  have hbpos : 0 < (b ^ 3).order := by
    refine lt_of_le_of_ne hb.1 ?_
    intro he
    have hz : (b ^ 3).coeff (b ^ 3).order = 0 := by rw [← he, hb.2]
    exact (pow_ne_zero 3 hb0) (HahnSeries.coeff_order_eq_zero.mp hz)
  have heq : (b ^ 2 * c).order = 0 :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcoeff) hbc.1
  have hk : -(k : ℤ) ≤ (c ^ 2).order := hs _ (by simp [veroneseChart])
  rw [HahnSeries.order_mul hb2 hc, HahnSeries.order_pow] at heq
  rw [HahnSeries.order_pow] at hbpos hk
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hbpos heq hk
  omega

end OMA.Mo249243

theorem OMA.solution : type_of% @OMA.S_mo_249243.main := by
  open OMA.S_mo_249243 in
  intro ⟨k, hk⟩
  have hi := hk identityChart (by simp)
  have hv := hk veroneseChart (by simp)
  have hle : k ≤ 2 := hi.2 OMA.Mo249243.identity_two
  have hge : 4 ≤ k := OMA.Mo249243.veronese_bound hv.1
  omega
