import OMAStatements.S_mo_487238

/-- Dualizing the quotient by the nonpositive root spaces negates the weights
of the surviving basis vectors. -/
theorem OMA.solution : type_of% @OMA.S_mo_487238.main := by
  classical
  intro n k I V _ _ b a D hD p hp μ
  constructor
  · rintro ⟨f, hf, heig⟩
    obtain ⟨i, hi⟩ : ∃ i, f (p.mkQ (b i)) ≠ 0 := by
      by_contra! h
      have hzero : f.comp p.mkQ = 0 := b.ext (fun j => by simpa using h j)
      apply hf
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := p.mkQ_surjective y
      exact LinearMap.congr_fun hzero x
    have hpos : 0 < a i k := by
      by_contra! hle
      have hmem : b i ∈ p := by
        rw [hp]
        exact Submodule.subset_span ⟨i, hle, rfl⟩
      have hq : p.mkQ (b i) = 0 :=
        LinearMap.mem_ker.mp (p.ker_mkQ.symm ▸ hmem)
      exact hi (by simp [hq])
    refine ⟨i, hpos, fun H => (mul_left_inj' hi).mp ?_⟩
    simpa only [hD, map_smul, smul_eq_mul, neg_mul] using (heig H (b i)).symm
  · rintro ⟨i, hi, hμ⟩
    have hcoord_zero (j : I) (hji : j ≠ i) : b.coord i (b j) = 0 := by
      rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne' hji]
    have hker : p ≤ LinearMap.ker (b.coord i) := by
      rw [hp, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      apply LinearMap.mem_ker.mpr
      refine hcoord_zero j (fun hji => ?_)
      exact (not_le_of_gt hi) (hji ▸ hj)
    let f := p.liftQ (b.coord i) hker
    have hf (x : V) : f (p.mkQ x) = b.coord i x := Submodule.liftQ_apply p _ x
    refine ⟨f, ?_, ?_⟩
    · intro hzero
      have h := LinearMap.congr_fun hzero (p.mkQ (b i))
      rw [hf, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same,
        LinearMap.zero_apply] at h
      exact one_ne_zero h
    · intro H x
      simp only [hf]
      have hmaps : -(b.coord i).comp (D H) = μ H • b.coord i := by
        apply b.ext
        intro j
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          hD, map_smul, smul_eq_mul, hμ, neg_mul]
        by_cases hji : j = i
        · rw [hji]
        · rw [hcoord_zero j hji, mul_zero, mul_zero]
      exact LinearMap.congr_fun hmaps x
