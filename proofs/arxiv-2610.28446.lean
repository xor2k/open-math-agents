import OMAStatements.S_arxiv_2610_28446

open OMA.S_arxiv_2610_28446

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_28446.main := by
  classical
  intro ι reverse T involutive excludesFixed choosesOne
  let S := orientationRelations reverse
  let q (i : ι) : (ι →₀ ℚ) ⧸ S := S.mkQ (Finsupp.single i 1)
  have relation (i : ι) : q i + q (reverse i) = 0 := by
    rw [show q i + q (reverse i) = S.mkQ
      (Finsupp.single i 1 + Finsupp.single (reverse i) 1) from (map_add _ _ _).symm,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i, rfl⟩
  have fixed_zero (i : ι) (hi : reverse i = i) : q i = 0 := by
    have h := relation i
    rw [hi, ← two_smul ℚ] at h
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℚ) ≠ 0)).mp h
  have reverse_not_mem (i : ι) (hi : i ∈ T) : reverse i ∉ T :=
    (choosesOne i (fun h => excludesFixed i h hi)).mp hi
  let coord (i : ι) : T →₀ ℚ := if hi : i ∈ T then Finsupp.single ⟨i, hi⟩ 1 else 0
  let signed (i : ι) : T →₀ ℚ := coord i - coord (reverse i)
  let forward := Finsupp.linearCombination ℚ signed
  have vanishes : S ≤ LinearMap.ker forward := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change forward (Finsupp.single i 1 + Finsupp.single (reverse i) 1) = 0
    rw [map_add]
    simp only [forward, Finsupp.linearCombination_single, one_smul, signed, involutive i]
    abel
  let descend := S.liftQ forward vanishes
  let includeRep := Finsupp.linearCombination ℚ (fun i : T => q i.val)
  have descend_single (i : ι) (c : ℚ) :
      descend (S.mkQ (Finsupp.single i c)) = c • signed i := by
    change forward (Finsupp.single i c) = _
    simp [forward]
  have signed_rep (i : T) : signed i.val = Finsupp.single i 1 := by
    simp [signed, coord, i.property, reverse_not_mem i.val i.property]
  have include_signed (i : ι) : includeRep (signed i) = q i := by
    by_cases hi : i ∈ T
    · simp [signed, coord, hi, reverse_not_mem i hi, includeRep]
    by_cases hr : reverse i ∈ T
    · have h := relation i
      simp [signed, coord, hi, hr, includeRep, eq_neg_of_add_eq_zero_left h]
    · have hf : reverse i = i := by
        by_contra hn
        exact hi ((choosesOne i hn).mpr hr)
      simp [signed, coord, hi, hr, fixed_zero i hf]
  have right_inv : descend.comp includeRep = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i c
    change descend (includeRep (Finsupp.single i c)) = Finsupp.single i c
    simp only [includeRep, Finsupp.linearCombination_single, map_smul, q,
      descend_single, one_smul, signed_rep, Finsupp.smul_single, smul_eq_mul, mul_one]
  have left_inv : includeRep.comp descend = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext
    intro i c
    change includeRep (descend (S.mkQ (Finsupp.single i c))) = S.mkQ (Finsupp.single i c)
    rw [descend_single, map_smul, include_signed]
    change c • S.mkQ (Finsupp.single i 1) = S.mkQ (Finsupp.single i c)
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨LinearEquiv.ofLinearMap descend includeRep right_inv left_inv, ?_, fixed_zero⟩
  intro i
  change descend (S.mkQ (Finsupp.single i.val 1)) = Finsupp.single i 1
  rw [descend_single, one_smul, signed_rep]
