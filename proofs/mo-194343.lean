import OMAStatements.S_mo_194343

open scoped NumberField
open OMA.S_mo_194343

/-- In characteristic p, every p-th root of unity equals one, so a subset sum
reduces to the cardinality of its indexing set. -/
private theorem prime_not_occurs {p : ℕ} (hp : p.Prime) {K : Type} [Field K]
    {z : 𝓞 K} (hz : IsPrimitiveRoot z p) : ¬ Occurs (p := p) z p := by
  classical
  rintro ⟨I, hI, P, hP, hover, hsum⟩
  let : Fact p.Prime := ⟨hp⟩
  let q := Ideal.Quotient.mk P
  have hp_mem : (p : ℤ) ∈ P.under ℤ := by
    rw [hover]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hp_zero : (p : (𝓞 K ⧸ P)) = 0 := by
    have hm : q (algebraMap ℤ (𝓞 K) (p : ℤ)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem (I := P)).2 hp_mem
    simpa [q] using hm
  let : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).2 hp_zero
  have hzq : q z = 1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [sub_pow_char, one_pow, ← map_pow, hz.pow_eq_one, map_one, sub_self]
  have hcard_zero : (I.card : (𝓞 K ⧸ P)) = 0 := by
    have hm : q (rootSum z I) = 0 := (Ideal.Quotient.eq_zero_iff_mem (I := P)).2 hsum
    simpa [rootSum, map_sum, map_pow, hzq] using hm
  have hdvd : p ∣ I.card := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p I.card).1 hcard_zero
  have hcard_pos : 0 < I.card := by
    apply Finset.card_pos.mpr
    by_contra he
    exact hI (by simp [Finset.not_nonempty_iff_eq_empty.mp he, rootSum])
  have hcard_le : I.card ≤ p - 1 := by
    simpa using Finset.card_le_univ I
  have := Nat.le_of_dvd hcard_pos hdvd
  omega

/-- The absolute norm of a principal ideal detects the rational primes
under its prime divisors. -/
private theorem prime_dvd_element_norm {K : Type} [Field K] [NumberField K]
    (x : 𝓞 K) {l : ℕ} (hl : l.Prime) :
    (∃ P : Ideal (𝓞 K), P.IsPrime ∧
      P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ x ∈ P) ↔
      l ∣ (Algebra.norm ℤ x).natAbs := by
  constructor
  · rintro ⟨P, _, hover, hx⟩
    have hmem : (P.absNorm : ℤ) ∈ P.under ℤ := by
      rw [Ideal.mem_under, map_natCast]
      exact P.absNorm_mem
    rw [hover, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hmem
    exact hmem.trans (Int.natCast_dvd.mp (Ideal.absNorm_dvd_norm_of_mem hx))
  · intro hdvd
    let I : Ideal (𝓞 K) := Ideal.span {x}
    have hI : l ∣ I.absNorm := by
      simpa only [I, Ideal.absNorm_span_singleton] using hdvd
    obtain ⟨P, hP, hover, hPI⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl I hI
    exact ⟨P, hP.isPrime, hover, (Ideal.dvd_iff_le.mp hPI) (Ideal.subset_span (Set.mem_singleton x))⟩

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  classical
  intro p hp _ K _ _ _ z hz
  constructor
  · intro l hl
    rw [normProduct, (Nat.prime_iff.mp hl).dvd_finsetProd_iff]
    simp only [Occurs, Finset.mem_filter, Finset.mem_univ, true_and,
      prime_dvd_element_norm _ hl]
  · exact prime_not_occurs hp hz
