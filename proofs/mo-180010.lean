import OMAStatements.S_mo_180010

open MvPolynomial OMA.S_mo_180010

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180010.main) := by
  intro h
  let g : MvPolynomial (Fin 1) ℂ := X 0 - 1
  let f : Fin 1 → MvPolynomial (Fin 1) ℂ := fun _ => g ^ 2
  let I := Ideal.span (Set.range f)
  let q : Fin 1 → ℂ := fun _ => 1
  have zeroLocus_eq : zeroLocus ℂ I = {q} := by
    ext p
    change p ∈ zeroLocus ℂ (Ideal.span (Set.range f)) ↔ p ∈ ({q} : Set (Fin 1 → ℂ))
    rw [zeroLocus_span, Set.mem_singleton_iff]
    constructor
    · intro hp
      have hsq : (p 0 - 1) ^ 2 = 0 := by
        simpa [f, g] using hp (f 0) (Set.mem_range_self 0)
      have hcoord : p 0 = 1 := by
        apply sub_eq_zero.mp
        simpa [pow_two] using hsq
      funext j
      fin_cases j
      exact hcoord
    · rintro rfl
      rintro s ⟨i, rfl⟩
      simp [f, g, q]
  have torusPart_eq : torusPart I = {q} := by
    ext p
    change (p ∈ zeroLocus ℂ I ∧ ∀ j, p j ≠ 0) ↔ p ∈ ({q} : Set (Fin 1 → ℂ))
    rw [zeroLocus_eq, Set.mem_singleton_iff]
    refine ⟨And.left, ?_⟩
    rintro rfl
    exact ⟨rfl, fun _ => one_ne_zero⟩
  have radical_eq : I.radical = vanishingIdeal ℂ {q} := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_eq]
  have prime : I.radical.IsPrime := by
    rw [radical_eq]
    infer_instance
  have hq : q ∈ torusPart I := torusPart_eq ▸ Set.mem_singleton q
  obtain ⟨p, hp, hdim⟩ := h 1 1 f I rfl prime ⟨q, hq⟩
  rw [torusPart_eq, Set.mem_singleton_iff] at hp
  subst p
  have hroot : aeval q g = 0 := by simp [q, g]
  have hJac : jacobian f q = 0 := by
    apply Matrix.ext
    intro i j
    change aeval q (pderiv j (g ^ 2)) = 0
    simp only [pow_two, pderiv_mul, map_add, map_mul, hroot, mul_zero, zero_mul, add_zero]
  have dim_zero : ringKrullDim (MvPolynomial (Fin 1) ℂ ⧸ vanishingIdeal ℂ {q}) = 0 := by
    let _ := Ideal.Quotient.field (vanishingIdeal ℂ {q})
    exact ringKrullDim_eq_zero_of_field _
  rw [torusPart_eq, dim_zero, hJac, Matrix.rank_zero] at hdim
  norm_num at hdim
