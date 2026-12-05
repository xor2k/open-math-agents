import OMAStatements.S_mo_203019

open OMA.S_mo_203019
open scoped BigOperators

private theorem splitSS_iff_subset_slopes (m : ℕ) {n : ℕ} (b : Fin n → ℤ) :
    SplitSS m b ↔
      ∀ (r : ℕ), 0 < r → r < n → ∀ I : {I : Finset (Fin n) // I.card = r},
        (∑ i ∈ I.1, b i) * (n : ℤ) ≤ (∑ i, b i) * (r : ℤ) := by
  classical
  constructor
  · intro h r hr hn I
    let f (J : {J : Finset (Fin n) // J.card = r}) : MvPolynomial (Fin m) ℂ :=
      if J = I then 1 else 0
    apply h r hr hn (∑ i ∈ I.1, b i) f
    · intro J
      by_cases hJI : J = I
      · subst J
        exact Or.inr ⟨0, by simp, by simp [f, MvPolynomial.isHomogeneous_one]⟩
      · exact Or.inl (by simp [f, hJI])
    · exact ⟨I, by simp [f]⟩
  · intro h r hr hn a f hdegrees hnonzero
    obtain ⟨I, hI⟩ := hnonzero
    obtain ⟨degree, hdegree, _⟩ := (hdegrees I).resolve_left hI
    have ha : a ≤ ∑ i ∈ I.1, b i := by
      apply sub_nonneg.mp
      rw [← hdegree]
      exact Int.natCast_nonneg degree
    exact (mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg n)).trans (h r hr hn I)

theorem OMA.solution : type_of% @OMA.S_mo_203019.main := by
  intro d n _ _ b
  exact (splitSS_iff_subset_slopes (d + 2) b).trans (splitSS_iff_subset_slopes (d + 1) b).symm
