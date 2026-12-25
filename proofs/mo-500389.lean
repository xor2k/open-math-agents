import OMAStatements.S_mo_500389
import Mathlib

open MeasureTheory OMA.S_mo_500389 Filter Topology

namespace OMA_Helpers

theorem linked (e : ENNReal) (n : ℕ) : ∃ c : Amoeba e → ℕ, ∀ x : Fin n → Amoeba e,
    0 < e → (∀ i j, c (x i) = c (x j)) → ∃ V : Amoeba e, ∀ i, (x i).1 ⊆ V.1 := by
  classical
  have hb := TopologicalSpace.isBasis_countableBasis ℝ
  have hne : (TopologicalSpace.countableBasis ℝ).Nonempty := by
    obtain ⟨V, hV, -⟩ := hb.exists_subset_of_mem_open (Set.mem_univ (0 : ℝ)) isOpen_univ
    exact ⟨V, hV⟩
  obtain ⟨F, hF⟩ := (TopologicalSpace.countable_countableBasis ℝ).exists_eq_range hne
  have hFo : ∀ k, IsOpen (F k) := fun k => hb.isOpen (hF ▸ Set.mem_range_self k)
  have key : ∀ U : Amoeba e, ∃ p : Finset ℕ × ℕ,
      volume (U.1 \ ⋃ k ∈ p.1, F k) ≤ (p.2 : ENNReal)⁻¹ ∧
      volume (⋃ k ∈ p.1, F k) + n * (p.2 : ENNReal)⁻¹ < e := by
    rintro ⟨U, hU, hUe⟩
    have hfin : volume U ≠ ⊤ := hUe.ne_top
    have h1 : Tendsto (fun j : ℕ => volume U + n * (j : ENNReal)⁻¹) atTop (𝓝 (volume U + n * 0)) :=
      (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
        (Or.inr (ENNReal.natCast_ne_top n))).const_add _
    rw [mul_zero, add_zero] at h1
    obtain ⟨j, hj⟩ := (h1.eventually_lt_const hUe).exists
    let C : ℕ → Set ℝ := fun m => ⋃ k ∈ (Finset.range m).filter (fun k => F k ⊆ U), F k
    have hCU : ∀ m, C m ⊆ U := fun m => Set.iUnion₂_subset fun k hk => (Finset.mem_filter.mp hk).2
    have hCm : Monotone C := by
      intro a b hab x hx
      obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hk1).trans_le hab), hk2⟩, hxk⟩
    have hCe : ⋃ m, C m = U := by
      apply subset_antisymm (Set.iUnion_subset hCU)
      intro x hx
      obtain ⟨V, hV, hxV, hVU⟩ := hb.exists_subset_of_mem_open hx hU
      rw [hF] at hV
      obtain ⟨k, rfl⟩ := hV
      exact Set.mem_iUnion.mpr ⟨k + 1, Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr k.lt_succ_self, hVU⟩, hxV⟩⟩
    have h2 := (tendsto_measure_iUnion_atTop (μ := volume) hCm).add_const ((j : ENNReal)⁻¹)
    rw [hCe] at h2
    have h3 : volume U < volume U + (j : ENNReal)⁻¹ :=
      ENNReal.lt_add_right hfin (by simp)
    obtain ⟨m, hm⟩ := (h2.eventually_const_lt h3).exists
    refine ⟨((Finset.range m).filter (fun k => F k ⊆ U), j), ?_, ?_⟩
    · change volume (U \ C m) ≤ _
      have ho : IsOpen (C m) := isOpen_biUnion fun k _ => hFo k
      rw [measure_diff (hCU m) ho.measurableSet.nullMeasurableSet
        (measure_ne_top_of_subset (hCU m) hfin)]
      exact tsub_le_iff_left.mpr hm.le
    · exact (add_le_add (measure_mono (hCU m)) le_rfl).trans_lt hj
  choose p h1 h2 using key
  refine ⟨fun U => Encodable.encode (p U), fun x he hx => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨∅, isOpen_empty, by simpa using he⟩, fun i => i.elim0⟩
  let i0 : Fin n := ⟨0, hn⟩
  have hp : ∀ i, p (x i) = p (x i0) := fun i => Encodable.encode_injective (hx i i0)
  refine ⟨⟨⋃ i, (x i).1, isOpen_iUnion fun i => (x i).2.1, ?_⟩,
    fun i => Set.subset_iUnion (fun i => (x i).1) i⟩
  refine lt_of_le_of_lt ?_ (h2 (x i0))
  set C := ⋃ k ∈ (p (x i0)).1, F k
  have hs : (⋃ i, (x i).1) ⊆ C ∪ ⋃ i, ((x i).1 \ C) := by
    rw [← Set.iUnion_diff, Set.union_diff_self]
    exact Set.subset_union_right
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc _ ≤ ∑ i : Fin n, ((p (x i0)).2 : ENNReal)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := h1 (x i)
        rwa [hp i] at this
    _ = _ := by simp

theorem dense_null (e : ENNReal) (N : Set ℝ) (hN : volume N = 0) :
    IsDense {V : Amoeba e | N ⊆ V.1} := by
  rintro ⟨U, hU, hUe⟩
  have h : volume (U ∪ N) < e :=
    ((measure_union_le _ _).trans (by rw [hN, add_zero])).trans_lt hUe
  obtain ⟨V, hV, hVo, hVe⟩ := Set.exists_isOpen_lt_of_lt _ _ h
  exact ⟨⟨V, hVo, hVe⟩, Set.subset_union_right.trans hV, Set.subset_union_left.trans hV⟩

theorem null_union {I : Type} (h : AmoebaAxiom I) (N : I → Set ℝ)
    (hN : ∀ i, volume (N i) = 0) : volume (⋃ i, N i) = 0 := by
  by_contra hne
  obtain ⟨e, he, hel⟩ := exists_between (pos_iff_ne_zero.mpr hne)
  obtain ⟨G, ⟨U0, hU0⟩, hd, hm⟩ := h e he (fun i => {V | N i ⊆ V.1}) fun i => dense_null e _ (hN i)
  apply hel.not_ge
  have hs : (⋃ i, N i) ⊆ ⋃ U : G, U.1.1 := by
    refine Set.iUnion_subset fun i => ?_
    obtain ⟨U, hU, hi⟩ := hm i
    exact Set.Subset.trans hi (Set.subset_iUnion (fun U : G => U.1.1) ⟨U, hU⟩)
  refine (measure_mono hs).trans ?_
  have ho : IsOpen (⋃ U : G, U.1.1) := isOpen_iUnion fun U => U.1.2.1
  rw [ho.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hK => iSup_le fun hc => ?_
  haveI : Nonempty G := ⟨⟨U0, hU0⟩⟩
  obtain ⟨U, hU⟩ := hc.elim_directed_cover (fun U : G => U.1.1) (fun U => U.1.2.1) hK (by
    intro U V
    obtain ⟨W, hW, h1, h2⟩ := hd U.1 U.2 V.1 V.2
    exact ⟨⟨W, hW⟩, h1, h2⟩)
  exact (measure_mono hU).trans U.1.2.2.le

theorem meas_union {I : Type} (h : AmoebaAxiom I) (A : I → Set ℝ)
    (hA : ∀ i, NullMeasurableSet (A i) volume) : NullMeasurableSet (⋃ i, A i) volume := by
  let μ := (volume : Measure ℝ).toFinite
  have hA' : ∀ i, NullMeasurableSet (A i) μ := fun i =>
    (hA i).mono_ac (toFinite_absolutelyContinuous _)
  let T : Set ENNReal := {r | ∃ J : Set I, J.Countable ∧ μ (⋃ i ∈ J, A i) = r}
  have hT : T.Nonempty := ⟨_, ∅, Set.countable_empty, rfl⟩
  obtain ⟨u, -, hu, huT⟩ := exists_seq_tendsto_sSup hT (OrderTop.bddAbove T)
  choose J hJ hJu using huT
  let K := ⋃ n, J n
  have hK : K.Countable := Set.countable_iUnion hJ
  let B := ⋃ i ∈ K, A i
  have hB : NullMeasurableSet B volume := NullMeasurableSet.biUnion hK fun i _ => hA i
  have hB' : NullMeasurableSet B μ := NullMeasurableSet.biUnion hK fun i _ => hA' i
  have hsup : sSup T ≤ μ B := by
    refine le_of_tendsto' hu fun n => ?_
    rw [← hJu n]
    exact measure_mono (Set.biUnion_subset_biUnion_left (Set.subset_iUnion J n))
  have hnull : ∀ i, volume (A i \ B) = 0 := by
    intro i
    apply absolutelyContinuous_toFinite (volume : Measure ℝ)
    change μ (A i \ B) = 0
    have h1 : μ (B ∪ A i) ≤ μ B := by
      have hmem : μ (B ∪ A i) ∈ T := by
        refine ⟨insert i K, hK.insert i, ?_⟩
        rw [Set.biUnion_insert, Set.union_comm]
      exact (le_sSup hmem).trans hsup
    rw [← Set.union_diff_self, measure_union₀ ((hA' i).diff hB')
      Set.disjoint_sdiff_right.aedisjoint] at h1
    have h2 : μ B + μ (A i \ B) ≤ μ B + 0 := by simpa using h1
    exact le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top μ B)).mp h2) bot_le
  have he : (⋃ i, A i) = B ∪ ⋃ i, (A i \ B) := by
    rw [← Set.iUnion_diff, Set.union_diff_self]
    exact (Set.union_eq_self_of_subset_left
      (Set.iUnion₂_subset fun i _ => Set.subset_iUnion A i)).symm
  rw [he]
  exact hB.union (NullMeasurableSet.of_null (null_union h _ hnull))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_500389.main := by
  refine ⟨fun e he n => ?_, fun e he X R hR hf => ?_, OMA_Helpers.dense_null,
    fun I h A hA => OMA_Helpers.meas_union h A hA⟩
  · obtain ⟨c, hc⟩ := OMA_Helpers.linked e n
    exact ⟨c, fun x => hc x he⟩
  · obtain ⟨c, hc⟩ := OMA_Helpers.linked e 2
    have hch : ∀ v : {v | ∃ U n, R U n v}, ∃ q : Amoeba e × ℕ, R q.1 q.2 v.1 := by
      rintro ⟨v, U, n, h⟩
      exact ⟨(U, n), h⟩
    choose q hq using hch
    rw [← Set.countable_coe_iff]
    refine Function.Injective.countable (f := fun v => (c (q v).1, (q v).2)) ?_
    intro v w hvw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
    obtain ⟨V, hV⟩ := hc ![(q v).1, (q w).1] he (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h1])
    have hv := hR _ V _ _ (hV 0) (hq v)
    have hw := hR _ V _ _ (hV 1) (hq w)
    rw [← h2] at hw
    exact Subtype.ext (hf _ _ _ _ hv hw)
