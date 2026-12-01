import OMAStatements.S_mo_64793

open OMA.S_mo_64793

private theorem mem_unitBox {p : Ambient} (hp : p ∈ X) :
    p ∈ Set.Icc ((-1, -1, -1, -1) : Ambient) (1, 1, 1, 1) := by
  have hs : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1 := hp.2
  have bound {t : ℝ} (ht : t ^ 2 ≤ 1) : t ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one t).mp ht)
  have hx : p.1 ∈ Set.Icc (-1 : ℝ) 1 :=
    bound (by linarith [sq_nonneg p.2.1, sq_nonneg p.2.2.1, sq_nonneg p.2.2.2])
  have hy : p.2.1 ∈ Set.Icc (-1 : ℝ) 1 :=
    bound (by linarith [sq_nonneg p.1, sq_nonneg p.2.2.1, sq_nonneg p.2.2.2])
  have hw : p.2.2.1 ∈ Set.Icc (-1 : ℝ) 1 :=
    bound (by linarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2.2])
  have hz : p.2.2.2 ∈ Set.Icc (-1 : ℝ) 1 :=
    bound (by linarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2.1])
  exact ⟨⟨hx.1, hy.1, hw.1, hz.1⟩, ⟨hx.2, hy.2, hw.2, hz.2⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_64793.main := by
  have hclosed : IsClosed X := by
    change IsClosed
      ({p : Ambient | p.1 * p.2.1 = 0} ∩
        {p : Ambient | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1})
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine ⟨isCompact_Icc.of_isClosed_subset hclosed (fun _ hp => mem_unitBox hp), ?_⟩
  have hcritical : CriticalValues = Set.Icc (-1 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl, -⟩
      have h := mem_unitBox hp
      exact ⟨h.1.2.2.2, h.2.2.2.2⟩
    · intro hr
      have hs : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr
        ((sq_le_one_iff_abs_le_one r).mpr (abs_le.mpr hr))
      refine ⟨(0, 0, Real.sqrt (1 - r ^ 2), r), ?_, rfl, ?_⟩
      · simp [X, Real.sq_sqrt hs]
      · simp
  exact ⟨hcritical, hcritical ▸ Set.Icc_infinite (by norm_num)⟩
