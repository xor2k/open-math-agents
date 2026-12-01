import OMAStatements.S_arxiv_2307_00416

open OMA.S_arxiv_2307_00416

private theorem thickness_le_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (n : ℕ) : thickness I ≤ n ↔ I.radical ^ n ≤ I := by
  classical
  let hex := I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing
  change Nat.find hex ≤ n ↔ I.radical ^ n ≤ I
  exact ⟨fun h ↦ (Ideal.pow_le_pow_right h).trans (Nat.find_spec hex),
    fun h ↦ Nat.find_min' hex h⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  intro R _ _ I
  have local_bound (P : {P : Ideal R // P.IsMaximal}) (n : ℕ) :
      letI : P.val.IsPrime := P.property.isPrime
      localThickness I P ≤ n ↔
        (I.radical ^ n).map (algebraMap R (Localization.AtPrime P.val)) ≤
          I.map (algebraMap R (Localization.AtPrime P.val)) := by
    let hprime : P.val.IsPrime := P.property.isPrime
    rw [localThickness, thickness_le_iff, Ideal.map_pow,
      IsLocalization.map_radical P.val.primeCompl]
  have hbound (P : {P : Ideal R // P.IsMaximal}) : localThickness I P ≤ thickness I :=
    (local_bound P _).2 (Ideal.map_mono ((thickness_le_iff I _).1 le_rfl))
  have hbdd : BddAbove (Set.range (localThickness I)) :=
    ⟨thickness I, Set.forall_mem_range.2 hbound⟩
  refine le_antisymm ((thickness_le_iff I _).2 ?_) (ciSup_le' hbound)
  exact Ideal.le_of_localization_maximal fun P hP ↦ (local_bound ⟨P, hP⟩ _).1
    (le_ciSup hbdd ⟨P, hP⟩)
