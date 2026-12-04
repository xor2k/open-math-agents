import OMAStatements.S_mo_219151
open OMA.S_mo_219151
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_219151.main := by
  intro n m q _
  let I : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range q)
  have hrad : vanishingIdeal ℂ (zeroLocus ℂ I) = I.radical :=
    vanishingIdeal_zeroLocus_eq_radical I
  have hz (x : Fin (n + 1) → ℂ) : x ∈ zeroLocus ℂ I ↔ ∀ j, eval x (q j) = 0 := by
    change (∀ p ∈ I, aeval x p = 0) ↔ _
    rw [show (∀ p ∈ I, aeval x p = 0) ↔ I ≤ RingHom.ker (aeval x).toRingHom from Iff.rfl]
    rw [show I = Ideal.span (Set.range q) from rfl, Ideal.span_le, Set.range_subset_iff]
    simp
  have hv (i : Fin (n + 1)) :
      X i ∈ vanishingIdeal ℂ (zeroLocus ℂ I) ↔ ∀ x ∈ zeroLocus ℂ I, x i = 0 := by
    change (∀ x ∈ zeroLocus ℂ I, aeval x (X i) = 0) ↔ _
    simp
  constructor
  · intro h i
    rw [← hrad, hv]
    intro x hx
    by_contra hi
    have hx0 : x ≠ 0 := by
      intro hx0
      apply hi
      simp [hx0]
    exact h ⟨x, hx0, (hz x).1 hx⟩
  · rintro h ⟨x, hx0, hq0⟩
    apply hx0
    funext i
    have hi := h i
    rw [← hrad, hv] at hi
    exact hi x ((hz x).2 hq0)
