import OMAStatements.S_mo_386183

theorem OMA.solution : type_of% @OMA.S_mo_386183.main := by
  intro R K _ _ _ _ _ _ π hπ
  let S := (Algebra.linearMap R K).range
  have mkQ_eq_zero (z : K) : S.mkQ z = 0 ↔ ∃ r : R, algebraMap R K r = z :=
    (Submodule.Quotient.mk_eq_zero S).trans LinearMap.mem_range
  have map_ne_zero {a : R} (ha : a ≠ 0) : algebraMap R K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ha
  have smul_mkQ (a : R) (z : K) : a • S.mkQ z = S.mkQ (z * algebraMap R K a) := by
    rw [← map_smul, Algebra.smul_def, mul_comm]
  have smul_mkQ_div (a : R) (ha : a ≠ 0) (z : K) :
      a • S.mkQ (z / algebraMap R K a) = S.mkQ z := by
    rw [smul_mkQ, div_mul_cancel₀ _ (map_ne_zero ha)]
  constructor
  · apply Module.Baer.injective
    intro I g
    obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
    obtain rfl | ha := eq_or_ne a 0
    · refine ⟨0, ?_⟩
      intro r hr
      have hr₀ : r = 0 := by
        simpa only [Submodule.span_zero_singleton, Submodule.mem_bot] using hr
      subst r
      exact (map_zero g).symm
    · have ha_mem : a ∈ Ideal.span ({a} : Set R) := Ideal.mem_span_singleton_self a
      obtain ⟨z, hz⟩ := S.mkQ_surjective (g ⟨a, ha_mem⟩)
      refine ⟨LinearMap.toSpanSingleton R (K ⧸ S) (S.mkQ (z / algebraMap R K a)), ?_⟩
      intro r hr
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hr
      rw [LinearMap.toSpanSingleton_apply, smul_assoc b a, smul_mkQ_div a ha, hz, ← map_smul g,
        SetLike.mk_smul_mk]
  let f := S.mkQ.comp (LinearMap.toSpanSingleton R K (algebraMap R K π)⁻¹)
  have hf (r : R) : f r = S.mkQ (algebraMap R K r / algebraMap R K π) := by
    simp [f, Algebra.smul_def, div_eq_mul_inv]
  have hπK := map_ne_zero hπ.ne_zero
  have range_iff (x : K ⧸ S) : x ∈ f.range ↔ π • x = 0 := by
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨r, rfl⟩
      rw [hf, smul_mkQ_div π hπ.ne_zero, mkQ_eq_zero]
      exact ⟨r, rfl⟩
    · obtain ⟨z, rfl⟩ := S.mkQ_surjective x
      rw [smul_mkQ, mkQ_eq_zero]
      rintro ⟨r, hr⟩
      have heq := (eq_div_iff_mul_eq hπK).mpr hr.symm
      exact ⟨r, by rw [hf, ← heq]⟩
  refine ⟨f, ?_, range_iff, ?_⟩
  · ext r
    rw [LinearMap.mem_ker, hf, mkQ_eq_zero, Ideal.mem_span_singleton']
    refine exists_congr fun b => ?_
    rw [eq_div_iff_mul_eq hπK, ← map_mul, (IsFractionRing.injective R K).eq_iff]
  · intro x hx
    have hpower : ∃ n : ℕ, (π ^ n) • x = 0 := by
      obtain ⟨z, rfl⟩ := S.mkQ_surjective x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have hb₀ := nonZeroDivisors.ne_zero hb
      have hb_kills : b • S.mkQ (algebraMap R K a / algebraMap R K b) = 0 := by
        rw [smul_mkQ_div b hb₀, mkQ_eq_zero]
        exact ⟨a, rfl⟩
      obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb₀ hπ
      obtain ⟨c, hc⟩ := hn.dvd
      exact ⟨n, by rw [hc, mul_comm b c, mul_smul, hb_kills, smul_zero]⟩
    classical
    cases hn : Nat.find hpower with
    | zero => exact (hx (by simpa [hn] using Nat.find_spec hpower)).elim
    | succ n =>
      have hnonzero : (π ^ n) • x ≠ 0 :=
        Nat.find_min hpower (by simpa only [hn] using Nat.lt_succ_self n)
      refine ⟨π ^ n, hnonzero, (range_iff _).mpr ?_⟩
      rw [← mul_smul, ← pow_succ', ← hn]
      exact Nat.find_spec hpower
