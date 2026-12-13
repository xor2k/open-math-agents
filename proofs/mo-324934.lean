import OMAStatements.S_mo_324934

namespace OMA.S_mo_324934.Solution

lemma countable_imp_universalQSet {X : Set ℝ} (hX : X.Countable) : UniversalQSet X := by
  intro P _ _ f _ hf_inj A hA
  have hAc : A.Countable := (hX.preimage hf_inj).mono hA
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine ⟨∅, ⟨fun _ => ∅, fun _ => isCompact_empty, ?_⟩, ?_⟩ <;> simp
  · obtain ⟨g, hg⟩ := hAc.exists_eq_range hAne
    refine ⟨A, ⟨fun n => {g n}, fun _ => isCompact_singleton, ?_⟩, Set.inter_eq_left.mpr hA⟩
    ext x
    simp [hg]

lemma universalQSet_imp_strongQSet {X : Set ℝ} (hU : UniversalQSet X) : StrongQSet X := by
  intro P hP A hA
  letI := hP
  exact hU P Subtype.val continuous_subtype_val Subtype.val_injective A hA

lemma strongQSet_imp_qSet {X : Set ℝ} (hS : StrongQSet X) : QSet X := by
  intro A hA
  have hP : PolishSpace (Set.univ : Set ℝ) := isClosed_univ.polishSpace
  obtain ⟨C', ⟨K, hK_comp, hC'_eq⟩, hC'_inter⟩ :=
    hS Set.univ hP (Subtype.val ⁻¹' A) (Set.preimage_mono hA)
  refine ⟨Subtype.val '' C', ⟨fun n => Subtype.val '' K n, fun n => (hK_comp n).image continuous_subtype_val, ?_⟩, ?_⟩
  · rw [hC'_eq, Set.image_iUnion]
  · ext x
    constructor
    · rintro ⟨⟨y, hyC, rfl⟩, hyX⟩
      have hyA : y ∈ C' ∩ Subtype.val ⁻¹' X := ⟨hyC, hyX⟩
      rw [hC'_inter] at hyA
      exact hyA
    · intro hxA
      have hxA' : (⟨x, Set.mem_univ x⟩ : (Set.univ : Set ℝ)) ∈ C' ∩ Subtype.val ⁻¹' X := by
        rw [hC'_inter]
        exact hxA
      exact ⟨⟨⟨x, Set.mem_univ x⟩, hxA'.1, rfl⟩, hA hxA⟩

end OMA.S_mo_324934.Solution

theorem OMA.solution : type_of% @OMA.S_mo_324934.main := by
  intro X
  exact ⟨OMA.S_mo_324934.Solution.countable_imp_universalQSet,
         OMA.S_mo_324934.Solution.universalQSet_imp_strongQSet,
         OMA.S_mo_324934.Solution.strongQSet_imp_qSet⟩
