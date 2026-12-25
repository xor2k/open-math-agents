import OMAStatements.S_mo_245145
import Mathlib

open OMA.S_mo_245145

theorem OMA.solution : type_of% @OMA.S_mo_245145.main := by
  have hzd : ∀ (R : Type _) [CommRing R], (∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) → ¬ IsDomain R := by
    intro R _ ⟨x, y, hx, hy, hxy⟩ hdom
    haveI := hdom
    rcases mul_eq_zero.mp hxy with h | h
    · exact hx h
    · exact hy h
  refine ⟨hzd, ?_, ?_, ?_⟩
  · intro R _ χ A B C hne hC hmul
    refine hzd R ⟨A - B, C, ?_, hC, hmul⟩
    intro h0
    have heq : A = B := sub_eq_zero.mp h0
    exact hne (congrArg χ heq)
  · intro k _ _
    set I : Ideal (MvPolynomial (Fin 2) k) :=
      Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}
    have hx0_ne : Ideal.Quotient.mk I (MvPolynomial.X 0) ≠ 0 := by
      intro h0
      have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have hev := congrArg (MvPolynomial.eval ![1, 0]) hq
      simp at hev
    have hx1_ne : Ideal.Quotient.mk I (MvPolynomial.X 1) ≠ 0 := by
      intro h0
      have hmem : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have hev := congrArg (MvPolynomial.eval ![0, 1]) hq
      simp at hev
    have hprod : Ideal.Quotient.mk I (MvPolynomial.X 0) * Ideal.Quotient.mk I (MvPolynomial.X 1) = 0 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact hzd _ ⟨Ideal.Quotient.mk I (MvPolynomial.X 0),
      Ideal.Quotient.mk I (MvPolynomial.X 1), hx0_ne, hx1_ne, hprod⟩
  · intro R _ χ L hL
    refine ⟨?_, ?_, ?_⟩
    · intro h0; have := congrArg χ h0; simp at this; omega
    · intro h1; have := congrArg χ h1; simp at this; omega
    · intro n hn hpow
      have h := congrArg χ hpow
      rw [map_pow, map_one] at h
      have hge : 2 ≤ (χ L) ^ n := calc
        2 ≤ χ L := hL
        _ = (χ L) ^ 1 := (pow_one _).symm
        _ ≤ (χ L) ^ n := by
          have hpos : 1 ≤ χ L := by omega
          exact pow_le_pow_right₀ hpos hn
      omega
