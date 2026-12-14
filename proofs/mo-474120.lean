import OMAStatements.S_mo_474120

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_474120.main := by
  intro F _ _ _ f hf
  let P : F[X] := X ^ Fintype.card F - X
  let g := EuclideanDomain.gcd f P
  have hgf : g ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hf hgf
  have hs : P.Splits := by
    rw [splits_iff_card_roots]
    unfold P
    rw [FiniteField.roots_X_pow_card_sub_X F, ← Finset.card_def, Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  have hgs : g.Splits := hs.of_dvd
    (FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card)
    (EuclideanDomain.gcd_dvd_right _ _)
  have hunit : 1 ≤ g.natDegree ↔ ¬ IsUnit g := by
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hg]
    simp [Nat.one_le_iff_ne_zero]
  have hroot : (∃ a : F, f.eval a = 0) ↔ 1 ≤ g.natDegree := by
    constructor
    · rintro ⟨a, ha⟩
      have hd : X - C a ∣ g := by
        apply EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr ha)
        rw [dvd_iff_isRoot]
        simp [IsRoot, P, FiniteField.pow_card]
      simpa using natDegree_le_of_dvd hd hg
    · intro h
      obtain ⟨a, ha⟩ := hgs.exists_eval_eq_zero
        (mt isUnit_iff_degree_eq_zero.mpr (hunit.mp h))
      exact ⟨a, dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans hgf)⟩
  exact ⟨hroot, hroot.trans hunit⟩
