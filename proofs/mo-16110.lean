import OMAStatements.S_mo_16110
open OMA.S_mo_16110
open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_16110.main := by
  classical
  intro α _ μ _ T k C cell P hT hC hcell hP hMarkov time regular
  have hrec (i : Fin k) :
      ∀ᵐ x ∂μ, x ∈ C i → ∃ᶠ n in atTop, T^[n] x ∈ C i := by
    let U : Set α := ⋃ j : ℕ, (T^[j]) ⁻¹' C i
    have hU : MeasurableSet U :=
      MeasurableSet.iUnion fun j => (hT.iterate j).measurable (hC i)
    have hlate (n : ℕ) :
        ∀ᵐ x ∂μ, x ∈ C i → ∃ j : ℕ, n ≤ j ∧ T^[j] x ∈ C i := by
      have hsub : (T^[n]) ⁻¹' U ⊆ U := by
        intro x hx
        have hxU : T^[n] x ∈ U := hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
        apply mem_iUnion.mpr
        exact ⟨j + n, by simpa only [mem_preimage, Function.iterate_add_apply] using hj⟩
      have heq : μ ((T^[n]) ⁻¹' U) = μ U :=
        (hT.iterate n).measure_preimage hU.nullMeasurableSet
      have hnull : μ (U \ (T^[n]) ⁻¹' U) = 0 := by
        rw [measure_sdiff hsub ((hT.iterate n).measurable hU).nullMeasurableSet (measure_ne_top μ _),
          heq, tsub_self]
      apply ae_iff.mpr
      refine measure_mono_null ?_ hnull
      intro x hx
      simp only [mem_ofPred_eq, Classical.not_imp] at hx
      refine ⟨mem_iUnion.mpr ⟨0, by simpa using hx.1⟩, ?_⟩
      intro hn
      have hxU : T^[n] x ∈ U := hn
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
      exact hx.2 ⟨j + n, Nat.le_add_left n j, by
        simpa only [mem_preimage, Function.iterate_add_apply] using hj⟩
    filter_upwards [ae_all_iff.2 hlate] with x hx hxi
    exact Filter.frequently_atTop.2 fun n => hx n hxi
  constructor
  · have hall : ∀ᵐ x ∂μ, ∀ i : Fin k,
        x ∈ C i → ∃ᶠ n in atTop, T^[n] x ∈ C i :=
      ae_all_iff.2 hrec
    filter_upwards [hall] with x hx
    dsimp only [time]
    constructor
    · intro h
      by_contra he
      have hempty :
          {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧ T^[m] x ∉ C (cell x) ∧
            T^[n] x ∈ C (cell x)} = ∅ := by
        ext n
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨m, hm, _, hex, _⟩
        exact he ⟨m, hm, hex⟩
      simp [hempty] at h
    · rintro ⟨m, hm, hex⟩
      obtain ⟨n, hn, hret⟩ :=
        Filter.frequently_atTop.1 (hx (cell x) (hcell x)) (m + 1)
      refine lt_of_le_of_lt (sInf_le ?_) (ENat.natCast_lt_top n)
      exact ⟨n, ⟨m, hm, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hn, hex, hret⟩, rfl⟩
  · intro x y hx hy hxy
    have hplaque (n : ℕ) : T^[n] y ∈ P (T^[n] x) := by
      induction n with
      | zero => simpa using hxy
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        apply hMarkov (T^[n] x) (hx n) _ ih
        simpa only [Function.iterate_succ_apply'] using hx (n + 1)
    have hcode (n : ℕ) : cell (T^[n] x) = cell (T^[n] y) :=
      hy n _ (hP _ (hplaque n))
    have hzero : cell x = cell y := by simpa using hcode 0
    have hmem (n : ℕ) : T^[n] y ∈ C (cell y) ↔ T^[n] x ∈ C (cell x) := by
      constructor
      · intro h
        rw [hzero, hy n _ h, ← hcode n]
        exact hcell _
      · intro h
        rw [← hzero, hx n _ h, hcode n]
        exact hcell _
    have hset :
        {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧ T^[m] y ∉ C (cell y) ∧
          T^[n] y ∈ C (cell y)} =
        {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧ T^[m] x ∉ C (cell x) ∧
          T^[n] x ∈ C (cell x)} := by
      ext n
      simp only [mem_ofPred_eq, hmem]
    dsimp only [time]
    rw [hset]
