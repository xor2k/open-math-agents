import OMAStatements.S_mo_501512

open OMA.S_mo_501512 (NullSection)
open Set Filter
open scoped BigOperators OnePoint Topology

-- adapted from `cofinite_of_continuous_at_infty` in proofs/mo-430097.lean
private theorem tendsto_nat_infty :
    Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) := by
  simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    using (OnePoint.tendsto_coe_infty (X := ℕ))

/-- A null section with discrete values has a uniform zero tail over a compact space. -/
private theorem nullSection_iff {S M : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace M] [DiscreteTopology M] [Zero M] (f : ℕ → S → M) :
    NullSection f ↔ (∀ n, Continuous (f n)) ∧ ∃ N, ∀ n ≥ N, ∀ s, f n s = 0 := by
  let g : S × OnePoint ℕ → M := fun p => p.2.elim 0 (fun n => f n p.1)
  change Continuous g ↔ _
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · intro n
      have hslice : Continuous (fun s : S => (s, (n : OnePoint ℕ))) :=
        continuous_id.prodMk continuous_const
      exact hg.comp hslice
    let bad : Set (OnePoint ℕ) := Prod.snd '' (g ⁻¹' ({0} : Set M)ᶜ)
    have hbad : IsClosed bad :=
      isClosedMap_snd_of_compactSpace _ ((isOpen_discrete _).isClosed_compl.preimage hg)
    have hinfty : ∞ ∈ badᶜ := by
      rintro ⟨⟨s, z⟩, hz, rfl⟩
      exact hz (mem_singleton 0)
    have htail : ∀ᶠ n : ℕ in atTop, (n : OnePoint ℕ) ∈ badᶜ :=
      tendsto_nat_infty (hbad.isOpen_compl.mem_nhds hinfty)
    obtain ⟨N, hN⟩ := eventually_atTop.1 htail
    refine ⟨N, fun n hn s => ?_⟩
    by_contra hne
    exact hN n hn ⟨(s, (n : OnePoint ℕ)), hne, rfl⟩
  · rintro ⟨hf, N, hN⟩
    rw [continuous_iff_continuousAt]
    rintro ⟨s, z⟩
    cases z using OnePoint.rec with
    | infty =>
      have htail := OnePoint.hasBasis_nhds_infty (X := ℕ) |>.mem_of_mem
        ⟨isClosed_discrete _, (Set.finite_lt_nat N).isCompact⟩
      apply (continuousAt_const (y := (0 : M))).congr
      filter_upwards [prod_mem_nhds (univ_mem : (univ : Set S) ∈ 𝓝 s) htail] with p hp
      obtain ⟨t, z⟩ := p
      rcases hp.2 with ⟨n, hn, rfl⟩ | hz
      · exact (hN n (Nat.le_of_not_gt hn) t).symm
      · rw [mem_singleton_iff] at hz
        change z = ∞ at hz
        subst z
        rfl
    | coe n =>
      have hopen : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
        simpa only [image_singleton] using OnePoint.isOpenMap_coe {n} (isOpen_discrete _)
      apply ((hf n).comp continuous_fst).continuousAt.congr
      filter_upwards [prod_mem_nhds (univ_mem : (univ : Set S) ∈ 𝓝 s)
        (hopen.mem_nhds (mem_singleton _))] with p hp
      have hp' : p.2 = (n : OnePoint ℕ) := hp.2
      simp [g, hp']

theorem OMA.solution : type_of% @OMA.S_mo_501512.main := by
  intro R M S _ _ _ _ _ _ _ a x hx
  obtain ⟨hxCont, N, hxTail⟩ := (nullSection_iff x).mp hx
  -- The finite geometric sum preserves the zero tail.
  let y (n : ℕ) (s : S) : M := ∑ i ∈ Finset.range N, (a ^ i) • x (n + i) s
  have hyTail (n : ℕ) (hn : N ≤ n) (s : S) : y n s = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hxTail (n + i) (by omega) s, smul_zero]
  have hyCont (n : ℕ) : Continuous (y n) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_of_discreteTopology : Continuous (fun m : M => (a ^ i) • m)).comp
      (hxCont (n + i))
  have hrec (n : ℕ) (s : S) : y n s - a • y (n + 1) s = x n s := by
    apply sub_eq_iff_eq_add'.2
    calc
      y n s = ∑ i ∈ Finset.range (N + 1), (a ^ i) • x (n + i) s := by
        rw [Finset.sum_range_succ, hxTail (n + N) (by omega) s, smul_zero, add_zero]
      _ = a • y (n + 1) s + x n s := by
        rw [Finset.sum_range_succ']
        simp only [y, Finset.smul_sum, pow_succ', mul_smul, pow_zero, one_smul,
          Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
  refine ⟨y, ⟨(nullSection_iff y).mpr ⟨hyCont, N, hyTail⟩, hrec⟩, ?_⟩
  intro z hz
  obtain ⟨_, K, hzTail⟩ := (nullSection_iff z).mp hz.1
  funext n s
  refine Nat.strong_decreasing_induction (P := fun m => z m s = y m s) ?_ ?_ n
  · refine ⟨max N K, fun m hm => ?_⟩
    rw [hzTail m (by omega) s, hyTail m (by omega) s]
  · intro m hm
    rw [sub_eq_iff_eq_add.1 (hz.2 m s), sub_eq_iff_eq_add.1 (hrec m s),
      hm (m + 1) (Nat.lt_succ_self m)]
