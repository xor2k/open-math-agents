import OMAStatements.S_mo_386183

open OMA.S_mo_386183

theorem OMA.solution : type_of% @OMA.S_mo_386183.main := by
  intro R K _ _ _ _ _ _ π hπ S
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπK : (algebraMap R K π) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hπ0
  have mk_zero : ∀ k : K, (Submodule.Quotient.mk k : K ⧸ S) = 0 ↔
      ∃ r : R, algebraMap R K r = k := fun k => by
    rw [Submodule.Quotient.mk_eq_zero]; simp [S, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · apply Module.Baer.injective
    intro I g
    obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, fun x mem => ?_⟩
      have hx : x = 0 := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
        rw [← hc, smul_zero]
      subst hx
      have : (⟨0, mem⟩ : Submodule.span R ({0} : Set R)) = 0 := rfl
      rw [this, map_zero]; simp
    · have ha' : a ∈ Submodule.span R ({a} : Set R) := Submodule.mem_span_singleton_self a
      obtain ⟨k, hk⟩ := Submodule.Quotient.mk_surjective S (g ⟨a, ha'⟩)
      refine ⟨LinearMap.toSpanSingleton R _
        (Submodule.Quotient.mk (k / algebraMap R K a)), fun x mem => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp mem
      have hc : (⟨c • a, mem⟩ : Submodule.span R ({a} : Set R)) =
          c • ⟨a, ha'⟩ := Subtype.ext (by simp)
      have haK : algebraMap R K a ≠ 0 := by
        rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact ha
      rw [hc, g.map_smul, ← hk, LinearMap.toSpanSingleton_apply, smul_assoc]
      congr 1
      rw [← Submodule.Quotient.mk_smul, Algebra.smul_def a, mul_div_cancel₀ _ haK]
  · let f : R →ₗ[R] (K ⧸ S) :=
      S.mkQ ∘ₗ LinearMap.toSpanSingleton R K (algebraMap R K π)⁻¹
    have hf : ∀ r, f r = Submodule.Quotient.mk (algebraMap R K r * (algebraMap R K π)⁻¹) := by
      intro r; simp [f, Algebra.smul_def]
    have hrange : ∀ x : K ⧸ S, x ∈ f.range ↔ π • x = 0 := by
      intro x
      obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective S x
      constructor
      · rintro ⟨r, hr⟩
        rw [← hr, ← map_smul, hf, mk_zero]
        refine ⟨r, ?_⟩
        rw [smul_eq_mul, map_mul]; field_simp
      · intro h
        rw [← Submodule.Quotient.mk_smul, mk_zero] at h
        obtain ⟨s, hs⟩ := h
        refine ⟨s, ?_⟩
        rw [hf, hs, Algebra.smul_def]; congr 1; field_simp
    refine ⟨f, ?_, hrange, ?_⟩
    · ext r
      rw [LinearMap.mem_ker, hf, mk_zero, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨s, hs⟩
        refine ⟨s, IsFractionRing.injective R K ?_⟩
        rw [map_mul, hs]; field_simp
      · rintro ⟨s, rfl⟩
        refine ⟨s, ?_⟩
        rw [map_mul]; field_simp
    · intro x hx
      obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective S x
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) k
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hbK : algebraMap R K b ≠ 0 := by
        rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hb0
      obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
      have hbx : b • (Submodule.Quotient.mk k : K ⧸ S) = 0 := by
        rw [← Submodule.Quotient.mk_smul, mk_zero]
        refine ⟨a, ?_⟩
        rw [← hab, Algebra.smul_def]; field_simp
      have hex : ∃ m : ℕ, π ^ m • (Submodule.Quotient.mk k : K ⧸ S) = 0 := by
        refine ⟨N, ?_⟩
        have : π ^ N = (↑u⁻¹ : R) * b := by rw [hu, ← mul_assoc]; simp
        rw [this, mul_smul, hbx, smul_zero]
      classical
      have hm0 : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0, pow_zero, one_smul] at this
        exact hx this
      refine ⟨π ^ (Nat.find hex - 1), Nat.find_min hex (by omega), ?_⟩
      rw [hrange, ← mul_smul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact Nat.find_spec hex
