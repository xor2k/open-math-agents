import OMAStatements.S_mo_450807

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  constructor
  · intro f hf x
    have hRat (q : ℚ) : f (q : ℝ) = (q : ℝ) * f 1 := by
      calc
        f (q : ℝ) = f (q • (1 : ℝ)) := by rw [Rat.smul_def, mul_one]
        _ = q • f 1 := f.map_smul q 1
        _ = (q : ℝ) * f 1 := Rat.smul_def _ _
    have hNonneg : 0 ≤ f 1 := by
      simpa using hf (show (0 : ℝ) ≤ 1 from zero_le_one)
    -- Monotonicity bounds the value at a real input using rational inputs on both sides.
    rcases hNonneg.eq_or_lt with hZero | hPos
    · obtain ⟨q, hq⟩ := exists_rat_lt x
      obtain ⟨r, hr⟩ := exists_rat_gt x
      have hl : 0 ≤ f x := by simpa [hRat, ← hZero] using hf hq.le
      have hu : f x ≤ 0 := by simpa [hRat, ← hZero] using hf hr.le
      simpa [← hZero] using le_antisymm hu hl
    · have hDiv : f x / f 1 = x := by
        apply le_antisymm
        · apply le_of_forall_lt_rat_imp_le
          intro q hq
          apply (div_le_iff₀ hPos).2
          simpa only [hRat] using hf hq.le
        · apply le_of_forall_rat_lt_imp_le
          intro q hq
          apply (le_div_iff₀ hPos).2
          simpa only [hRat] using hf hq.le
      exact (div_eq_iff hPos.ne').mp hDiv
  · -- The rational span of 1 excludes √2, so a linear functional can separate them.
    -- adapted from `exists_ell` in proofs/mo-486978.lean
    have hSqrt : Real.sqrt 2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
      intro h
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
      apply irrational_sqrt_two.ne_rat q
      simpa [Rat.smul_def] using hq.symm
    obtain ⟨ℓ, hℓ, hKer⟩ := Submodule.exists_le_ker_of_notMem hSqrt
    refine ⟨(Algebra.linearMap ℚ ℝ).comp ℓ, 0, ?_, ?_⟩
    · intro q
      have hq : (q : ℝ) ∈ Submodule.span ℚ {(1 : ℝ)} :=
        Submodule.mem_span_singleton.mpr ⟨q, by simp [Rat.smul_def]⟩
      have hZero := LinearMap.mem_ker.mp (hKer hq)
      simp [hZero]
    · simpa using hℓ
