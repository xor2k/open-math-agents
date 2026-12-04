import OMAStatements.S_mo_281949
open OMA.S_mo_281949
open Polynomial

namespace OMA

noncomputable def reesMap281949 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) : rees I →+* rees (Ideal.map f I) :=
  ((Polynomial.mapRingHom f).comp (rees I).subtype).codRestrict _ (by
    intro p n
    change (p.1.map f).coeff n ∈ (Ideal.map f I) ^ n
    rw [Polynomial.coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f (p.2 n))

noncomputable def reesMonomial281949 {R : Type*} [CommRing R] (I : Ideal R)
    (n : ℕ) (a : R) (ha : a ∈ I ^ n) : rees I :=
  ⟨monomial n a, by
    intro k
    by_cases h : n = k
    · subst k
      simpa using ha
    · simp [Polynomial.coeff_monomial, h]⟩

lemma reesMap_surjective281949 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R) :
    Function.Surjective (reesMap281949 f I) := by
  classical
  intro p
  have h (n : ℕ) : ∃ a : R, a ∈ I ^ n ∧ f a = p.1.coeff n := by
    have hp : p.1.coeff n ∈ (Ideal.map f I) ^ n := p.2 n
    rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective f hf] at hp
    exact hp
  choose a ha hfa using h
  refine ⟨∑ n ∈ p.1.support, reesMonomial281949 I n (a n) (ha n), ?_⟩
  apply Subtype.ext
  change (Polynomial.mapRingHom f) ((rees I).subtype _) = p.1
  simp only [map_sum, reesMonomial281949, Subring.subtype_apply]
  change ∑ n ∈ p.1.support, (monomial n (a n)).map f = p.1
  simp only [Polynomial.map_monomial, hfa]
  simpa only [Polynomial.sum_def] using Polynomial.sum_monomial_eq p.1

lemma fiber_surjection281949 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (I m : Ideal R) :
    ∃ g : Fiber I m →+* Fiber (Ideal.map f I) (Ideal.map f m), Function.Surjective g := by
  let J := Ideal.map (constants I) m
  let K := Ideal.map (constants (Ideal.map f I)) (Ideal.map f m)
  let t := (Ideal.Quotient.mk K).comp (reesMap281949 f I)
  have ht : ∀ a ∈ J, t a = 0 := by
    have h : J ≤ Ideal.comap t ⊥ := by
      change Ideal.map (constants I) m ≤ Ideal.comap t ⊥
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change t (constants I r) ∈ (⊥ : Ideal _)
      rw [Ideal.mem_bot]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hh : reesMap281949 f I (constants I r) = constants (Ideal.map f I) (f r) := by
        apply Subtype.ext
        change (Polynomial.C r).map f = Polynomial.C (f r)
        simp
      rw [hh]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem f hr)
    intro a ha
    exact Ideal.mem_bot.mp (h ha)
  refine ⟨Ideal.Quotient.lift J t ht, ?_⟩
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, rfl⟩ := reesMap_surjective281949 f hf I b
  exact ⟨Ideal.Quotient.mk J a, rfl⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_281949.main := by
  intro R _ _ I x _ q m
  obtain ⟨g, hg⟩ := OMA.fiber_surjection281949 q Ideal.Quotient.mk_surjective I m
  exact ringKrullDim_le_of_surjective g hg
