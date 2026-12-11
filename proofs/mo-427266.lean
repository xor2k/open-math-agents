import OMAStatements.S_mo_427266

open Polynomial

namespace OMA.Mo427266

private theorem quadratic_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (X ^ 2 + 1 : R[X]).Monic := by
  simpa only [map_one] using
    (monic_X_pow_add_C (1 : R) (n := 2) (by decide))

private theorem quadratic_irreducible : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
    simpa only [map_one] using
      (natDegree_X_pow_add_C (R := ℚ) (n := 2) (r := 1))
  apply ((quadratic_monic ℚ).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) (by omega)).2
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have hr := (mem_roots'.mp hx).2
  simp [IsRoot.def] at hr
  nlinarith [sq_nonneg x]

private theorem split_primes (N : ℕ) :
    ∃ p > N, Nat.Prime p ∧ ∃ g h : (ZMod p)[X],
      OMA.S_mo_427266.Component (X ^ 2 + 1) p g ∧
      OMA.S_mo_427266.Component (X ^ 2 + 1) p h ∧ g ≠ h := by
  let m := (N + 2).factorial
  have hm : 0 < m := Nat.factorial_pos _
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd (n := m ^ 2 + 1) (by
    have hm2 : 0 < m ^ 2 := pow_pos hm _
    omega)
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := m
  have ha : a ^ 2 + 1 = 0 := by
    have hz := (CharP.cast_eq_zero_iff (ZMod p) p (m ^ 2 + 1)).2 hdiv
    simpa [a] using hz
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  have hpgt : N + 2 < p := by
    by_contra! hle
    exact ha0 ((CharP.cast_eq_zero_iff (ZMod p) p m).2
      (Nat.dvd_factorial hp.pos hle))
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hpd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hpd
    omega
  have hc : (C a : (ZMod p)[X]) ^ 2 + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using
      congrArg (C : ZMod p →+* (ZMod p)[X]) ha
  have hf : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod p)) =
      (X - C a) * (X - C (-a)) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
      map_neg, sub_neg_eq_add]
    linear_combination hc
  refine ⟨p, by omega, hp, X - C a, X - C (-a), ?_, ?_, ?_⟩
  · exact ⟨monic_X_sub_C _, irreducible_X_sub_C _, by
      rw [hf]
      exact dvd_mul_right _ _⟩
  · exact ⟨monic_X_sub_C _, irreducible_X_sub_C _, by
      rw [hf]
      exact dvd_mul_left _ _⟩
  · intro he
    have hev := congrArg (fun f : (ZMod p)[X] => f.eval a) he
    simp at hev
    exact (mul_ne_zero htwo ha0) (by simpa [two_mul] using hev.symm)

end OMA.Mo427266

theorem OMA.solution : type_of% @OMA.S_mo_427266.main := by
  constructor
  · refine ⟨X ^ 2 + 1, OMA.Mo427266.quadratic_monic ℤ, ?_, OMA.Mo427266.split_primes⟩
    simpa using OMA.Mo427266.quadratic_irreducible
  · refine ⟨X, monic_X, ?_, ?_⟩
    · simpa using (irreducible_X : Irreducible (X : ℚ[X]))
    · intro p hp
      let : Fact p.Prime := ⟨hp⟩
      refine ⟨X, ⟨monic_X, irreducible_X, by simp⟩, ?_⟩
      rintro g ⟨hg, hi, hd⟩
      rw [map_X] at hd
      have hdeg : (X : (ZMod p)[X]).natDegree ≤ g.natDegree := by
        simpa only [natDegree_X] using
          (Nat.succ_le_of_lt (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)))
      exact (eq_of_monic_of_dvd_of_natDegree_le hg monic_X hd hdeg).symm
