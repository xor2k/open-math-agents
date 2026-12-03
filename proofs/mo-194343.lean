import OMAStatements.S_mo_194343
import Mathlib
open scoped NumberField


namespace H194343
open OMA.S_mo_194343

lemma occ_iff {K : Type} [Field K] [NumberField K] (x : 𝓞 K) (l : ℕ) (hl : l.Prime) :
    (∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ x ∈ P) ↔
      l ∣ (Algebra.norm ℤ x).natAbs := by
  constructor
  · rintro ⟨P, hP, hu, hx⟩
    have hlP : ((l : ℤ) : 𝓞 K) ∈ P := by
      have : (l : ℤ) ∈ P.under ℤ := by rw [hu]; exact Ideal.mem_span_singleton_self _
      simpa using this
    have hne : P ≠ ⊥ := by
      intro h; rw [h] at hlP; simp [hl.ne_zero] at hlP
    have := hP.isMaximal hne
    obtain ⟨q, n, hn, hq, hqp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hq' : (q : ℤ) ∈ P.under ℤ := by simpa using hq
    rw [hu, Ideal.mem_span_singleton] at hq'
    have hlq : l = q := ((Nat.prime_dvd_prime_iff_eq hl hqp).mp (by exact_mod_cast hq'))
    have h1 := Ideal.absNorm_dvd_norm_of_mem hx
    rw [hN, ← hlq] at h1
    have : (l : ℤ) ∣ Algebra.norm ℤ x := (Int.natCast_dvd_natCast.mpr (dvd_pow_self l hn.ne')).trans h1
    exact Int.natCast_dvd.mp this
  · intro h
    rw [← Ideal.absNorm_span_singleton] at h
    obtain ⟨P, hP, hu, hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl _ h
    refine ⟨P, hP.isPrime, hu, ?_⟩
    exact (Ideal.dvd_iff_le.mp hd) (Ideal.mem_span_singleton_self x)


lemma part1 {K : Type} [Field K] [NumberField K] {p : ℕ} (z : 𝓞 K) (l : ℕ) (hl : l.Prime) :
    Occurs (p := p) z l ↔ l ∣ normProduct (p := p) z := by
  classical
  unfold Occurs normProduct
  rw [(Nat.prime_iff.mp hl).dvd_finsetProd_iff]
  constructor
  · rintro ⟨I, hI, h⟩
    exact ⟨I, by simpa using hI, (occ_iff _ l hl).mp h⟩
  · rintro ⟨I, hI, h⟩
    exact ⟨I, by simpa using hI, (occ_iff _ l hl).mpr (by convert h)⟩

lemma part2 {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) (z : 𝓞 K)
    (hz : z ^ p = 1) : ¬ Occurs (p := p) z p := by
  rintro ⟨I, hI, P, hP, hu, hx⟩
  have key : ∀ n : ℕ, ((n : 𝓞 K) ∈ P ↔ p ∣ n) := by
    intro n
    have : ((n : ℤ) ∈ P.under ℤ) ↔ ((n : ℤ) : 𝓞 K) ∈ P := by simp
    rw [← (by simpa using this : ((n : ℤ) ∈ P.under ℤ) ↔ (n : 𝓞 K) ∈ P), hu,
      Ideal.mem_span_singleton]
    exact Int.natCast_dvd_natCast
  haveI : CharP (𝓞 K ⧸ P) p := ⟨fun n => by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact key n⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hz1 : z - 1 ∈ P := by
    have : (Ideal.Quotient.mk P (z - 1)) ^ p = 0 := by
      rw [map_sub, sub_pow_char, ← map_pow, hz]; simp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact pow_eq_zero_iff hp.ne_zero |>.mp this
  have hmod : Ideal.Quotient.mk P (rootSum (p := p) z I) = (I.card : 𝓞 K ⧸ P) := by
    have h1 : Ideal.Quotient.mk P z = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]; exact hz1
    simp [rootSum, map_sum, h1]
  have hne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact hI (by simp [rootSum])
  have hc : (I.card : 𝓞 K) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hmod, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have h3 := (key _).mp hc
  have h4 : I.card ≤ p - 1 := by simpa using I.card_le_univ
  have h5 := Nat.le_of_dvd (Finset.card_pos.mpr hne) h3
  have := hp.two_le
  omega

end H194343

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  intro p hp _ K _ _ _ z hz
  exact ⟨fun l hl => H194343.part1 z l hl, H194343.part2 hp z hz.pow_eq_one⟩
