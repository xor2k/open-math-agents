import OMAStatements.S_mo_117472

open CategoryTheory CategoryTheory.Limits OMA.S_mo_117472

private theorem row_d (start : Bool) (n : ℕ) :
    (rowComplex start).d (n + 1) n = alternatingDifferential start n := by
  simp [rowComplex]

private theorem exact_of_id (f g : RationalLine ⟶ RationalLine) (w : f ≫ g = 0)
    (h : f = 𝟙 _ ∨ g = 𝟙 _) : (ShortComplex.mk f g w).Exact := by
  rcases h with rfl | rfl
  · have hg : g = 0 := by simpa only [Category.id_comp] using w
    exact (ShortComplex.exact_iff_epi _ hg).mpr (inferInstance : Epi (𝟙 RationalLine))
  · have hf : f = 0 := by simpa only [Category.comp_id] using w
    exact (ShortComplex.exact_iff_mono _ hf).mpr (inferInstance : Mono (𝟙 RationalLine))

private theorem row_homology_isZero (start : Bool) (n : ℕ)
    (h : n ≠ 0 ∨ start = true) : IsZero ((rowComplex start).homology n) := by
  let S := (rowComplex start).sc n
  change IsZero S.homology
  apply S.exact_iff_isZero_homology.mp
  apply exact_of_id S.f S.g S.zero
  by_cases he : (n % 2 = 0) = (start = true)
  · left
    change (rowComplex start).d ((ComplexShape.down ℕ).prev n) n = _
    rw [ChainComplex.prev, row_d, alternatingDifferential, if_pos he]
  · have hn : n ≠ 0 := by
      intro hn
      subst n
      rcases h with hn | rfl
      · exact hn rfl
      · exact he (by simp)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hp : (k + 1) % 2 = 0 ↔ ¬ k % 2 = 0 := by omega
    right
    change (rowComplex start).d (k + 1) ((ComplexShape.down ℕ).next (k + 1)) = _
    rw [ChainComplex.next_nat_succ, row_d, alternatingDifferential]
    apply if_pos
    cases start <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_117472.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨rfl, ?_⟩
    change IsIso ((2 : ℚ) • 𝟙 RationalLine)
    refine ⟨⟨(1 / 2 : ℚ) • 𝟙 RationalLine, ?_, ?_⟩⟩ <;>
      simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, smul_smul] <;>
      norm_num
  · exact fun n => row_homology_isZero true n (Or.inr rfl)
  · exact fun n => row_homology_isZero false (n + 1) (Or.inl (Nat.succ_ne_zero n))
  · have hzero : (rowComplex false).d 1 0 = 0 := by
      calc
        _ = alternatingDifferential false 0 := row_d false 0
        _ = (0 : RationalLine ⟶ RationalLine) := by simp [alternatingDifferential]
    let e : (rowComplex false).homology 0 ≅ RationalLine :=
      ((rowComplex false).isoHomologyπ 1 0 (by simp) hzero).symm ≪≫
        (rowComplex false).cycles₀Iso
    refine ⟨e, ?_⟩
    have hdouble : doubleMap false = (2 : ℚ) • 𝟙 (rowComplex false) := rfl
    simp only [hdouble, two_smul, HomologicalComplex.homologyMap_add,
      HomologicalComplex.homologyMap_id, Preadditive.add_comp, Preadditive.comp_add,
      Category.id_comp, Category.comp_id]
