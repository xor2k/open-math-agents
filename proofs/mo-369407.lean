import OMAStatements.S_mo_369407

open Set

theorem OMA.solution : type_of% @OMA.S_mo_369407.main := by
  intro R _ p q _ _
  constructor
  · rintro ⟨γ⟩
    let Z (r : R) : Set unitInterval := {t | r ∈ (γ t).asIdeal}
    refine ⟨Z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      have hZ : Z r = γ ⁻¹' PrimeSpectrum.zeroLocus {r} := by
        ext t
        change r ∈ (γ t).asIdeal ↔ {r} ⊆ ((γ t).asIdeal : Set R)
        exact Set.singleton_subset_iff.symm
      rw [hZ]
      exact (PrimeSpectrum.isClosed_zeroLocus {r}).preimage γ.continuous
    · exact Set.eq_univ_of_forall (fun t => (γ t).asIdeal.zero_mem)
    · exact Set.eq_empty_iff_forall_notMem.mpr (fun t => (γ t).isPrime.one_notMem)
    · intro r s
      exact Set.ext (fun t => (γ t).isPrime.mul_mem_iff_mem_or_mem)
    · intro r s t ht
      exact (γ t).asIdeal.add_mem ht.1 ht.2
    · intro r
      change r ∈ (γ 0).asIdeal ↔ r ∈ p.asIdeal
      rw [γ.source]
    · intro r
      change r ∈ (γ 1).asIdeal ↔ r ∈ q.asIdeal
      rw [γ.target]
  · rintro ⟨Z, hclosed, hzero, hone, hmul, hadd, hp, hq⟩
    let J (t : unitInterval) : Ideal R :=
      { carrier := {r | t ∈ Z r}
        zero_mem' := by
          change t ∈ Z 0
          rw [hzero]
          exact Set.mem_univ t
        add_mem' := fun {r s} hr hs => hadd r s ⟨hr, hs⟩
        smul_mem' := fun r s hs => by
          change t ∈ Z (r * s)
          rw [hmul]
          exact Or.inr hs }
    let f (t : unitInterval) : PrimeSpectrum R :=
      ⟨J t, ⟨by
        intro ht
        have h : t ∈ Z 1 := (Ideal.eq_top_iff_one (J t)).mp ht
        rw [hone] at h
        exact h, by
        intro r s hrs
        change t ∈ Z (r * s) at hrs
        rwa [hmul] at hrs⟩⟩
    have hf : Continuous f := by
      apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
      rintro _ ⟨r, rfl⟩
      change IsOpen (Z r)ᶜ
      exact (hclosed r).isOpen_compl
    refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩⟩
    · exact PrimeSpectrum.ext (SetLike.ext hp)
    · exact PrimeSpectrum.ext (SetLike.ext hq)
