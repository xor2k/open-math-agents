import OMAStatements.S_mo_245700

open OMA.S_mo_245700

theorem OMA.solution : type_of% @OMA.S_mo_245700.main := by
  intro n hn m M hm hsym hnonneg hrow
  have hcol : ∀ j, ∑ i : Fin n, M i j * m i = 0 := by
    intro j
    simpa [hsym] using hrow j
  have hquad : ∀ x : Fin n → ℚ,
      quadForm M x = -(1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n,
        M i j * m i * m j * (x i / m i - x j / m j) ^ 2 := by
    intro x
    have hexpand :
        ∑ i : Fin n, ∑ j : Fin n, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (M i j * m j * (x i ^ 2 / m i) + M i j * m i * (x j ^ 2 / m j) - 2 * (x i * M i j * x j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi : m i ≠ 0 := (hm i).ne'
      have hj : m j ≠ 0 := (hm j).ne'
      field_simp [hi, hj]
      ring
    rw [hexpand]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n, M i j * m j * (x i ^ 2 / m i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_mul, hrow i, zero_mul]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, M i j * m i * (x j ^ 2 / m j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, hcol j, zero_mul]
    rw [h1, h2, zero_add, zero_sub]
    simp_rw [← Finset.mul_sum]
    dsimp [quadForm]
    ring
  refine ⟨hquad, ?_, ?_⟩
  · intro x
    rw [hquad x]
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        M i j * m i * m j * (x i / m i - x j / m j) ^ 2 := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hM : 0 ≤ M i j := hnonneg i j hij
        have hmi : 0 ≤ m i := (hm i).le
        have hmj : 0 ≤ m j := (hm j).le
        have hsq : 0 ≤ (x i / m i - x j / m j) ^ 2 := sq_nonneg _
        positivity
    linarith
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    refine ⟨i0, ?_⟩
    intro hzero
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hzero
    obtain ⟨c, hc⟩ := hzero
    have h0 := congrFun hc i0
    have h1 := congrFun hc i1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h0
    have hne : i1 ≠ i0 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne] at h1
    have hcm : c = 0 := by
      have hm1 : m i1 ≠ 0 := (hm i1).ne'
      exact (mul_eq_zero.mp h1).resolve_right hm1
    rw [hcm, zero_mul] at h0
    norm_num at h0
