import OMAStatements.S_mo_409981
import Mathlib
open OMA.S_mo_409981 Set MeasureTheory Filter Topology
namespace OMA_Helpers

variable {K L : Set Plane} {q : ℕ → Plane}

lemma regular (h : Body L) : L ⊆ closure (interior L) := by
  rw [h.2.1.closure_interior_eq_closure_of_nonempty_interior h.2.2]
  exact subset_closure

lemma embed (hq : DenseRange q) (hk : Body K) (hl : Body L)
    (h : ∀ S, Fits q S L → Fits q S K) : ∃ m, move m '' L ⊆ K := by
  classical
  obtain ⟨i, hi⟩ := hq.exists_mem_open isOpen_interior hl.2.2
  let A := Plane →L[ℝ] Plane
  let C : Set A := {f | ∀ x, ‖f x‖ = ‖x‖}
  have hc : IsCompact C := by
    refine (isCompact_closedBall (0 : A) 1).of_isClosed_subset ?_ ?_
    · simp only [C, ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
    · intro f hf
      rw [Metric.mem_closedBall, dist_zero_right]
      exact f.opNorm_le_bound zero_le_one fun x => by rw [hf x, one_mul]
  let T (j : ℕ) : Set (A × Plane) :=
    {p | q j ∈ L → p.1 (q j - q i) + p.2 ∈ K}
  have ht (j) : IsClosed (T j) := by
    by_cases hj : q j ∈ L
    · simp only [T, hj, true_implies]
      exact hk.1.isClosed.preimage (f := fun p : A × Plane => p.1 (q j - q i) + p.2)
        (by fun_prop)
    · simp [T, hj]
  have hf (u : Finset ℕ) : ((C ×ˢ K) ∩ ⋂ j ∈ u, T j).Nonempty := by
    obtain ⟨m, hm⟩ := h (insert i (u.filter fun j => q j ∈ L)) (by
      refine ⟨(LinearIsometryEquiv.refl ℝ Plane, 0), ?_⟩
      intro j hj
      simp only [move, add_zero]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact interior_subset hi
      · exact (Finset.mem_filter.mp hj).2)
    refine ⟨(m.1.toContinuousLinearEquiv.toContinuousLinearMap, move m (q i)),
      ⟨fun x => m.1.norm_map x, hm i (Finset.mem_insert_self ..)⟩, ?_⟩
    refine mem_iInter₂.mpr fun j hj hjL => ?_
    change m.1 (q j - q i) + (m.1 (q i) + m.2) ∈ K
    rw [map_sub, ← add_assoc, sub_add_cancel]
    exact hm j (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hjL⟩))
  obtain ⟨⟨f,y⟩, ⟨hfn, hy⟩, hall⟩ := (hc.prod hk.1).inter_iInter_nonempty T ht hf
  let e : Plane →ₗᵢ[ℝ] Plane := ⟨f.toLinearMap, hfn⟩
  let m : Motion := (e.toLinearIsometryEquiv rfl, y - f (q i))
  refine ⟨m, image_subset_iff.mpr ((regular hl).trans (closure_minimal ?_
    (hk.1.isClosed.preimage (show Continuous (move m) from m.1.continuous.add continuous_const))))⟩
  intro x hx
  by_contra hn
  obtain ⟨j, hj, hj'⟩ := hq.exists_mem_open
    (isOpen_interior.inter (hk.1.isClosed.preimage
      (show Continuous (move m) from m.1.continuous.add continuous_const)).isOpen_compl)
    ⟨x, hx, hn⟩
  apply hj'
  change f (q j) + (y - f (q i)) ∈ K
  rw [← add_sub_assoc, add_comm, add_sub_assoc, ← map_sub, add_comm]
  exact mem_iInter.mp hall j (interior_subset hj)

noncomputable def home (m : Motion) : Plane ≃ₜ Plane :=
  m.1.toHomeomorph.trans (Homeomorph.addRight m.2)

lemma vol (m : Motion) (hl : Body L) : volume (move m '' L) = volume L := by
  have hp : MeasurePreserving (move m) volume volume :=
    (measurePreserving_add_right volume m.2).comp m.1.measurePreserving
  have hc : IsCompact (move m '' L) := hl.1.image (home m).continuous
  have he := hp.measure_preimage hc.measurableSet.nullMeasurableSet
  rw [preimage_image_eq _ (show Function.Injective (move m) from (home m).injective)] at he
  exact he.symm

lemma full {S T : Set Plane} (hs : IsCompact S) (ht : IsCompact T)
    (hr : S ⊆ closure (interior S)) (hv : volume S ≤ volume (S ∩ T)) : S ⊆ T := by
  refine hr.trans (closure_minimal ?_ ht.isClosed)
  intro x hx
  by_contra hn
  have hp := (isOpen_interior.sdiff ht.isClosed).measure_pos volume
    (show (interior S \ T).Nonempty from ⟨x,hx,hn⟩)
  have hz : volume (S \ (S ∩ T)) = 0 := by
    rw [measure_sdiff inter_subset_left (hs.inter ht).measurableSet.nullMeasurableSet
      (hs.inter ht).measure_lt_top.ne, tsub_eq_zero_of_le hv]
  exact hp.not_ge ((measure_mono (show interior S \ T ⊆ S \ (S ∩ T) from
    fun _ h => ⟨interior_subset h.1, fun a => h.2 a.2⟩)).trans hz.le)

lemma agree (hk : Body K) (hl : Body L) (hv : volume K = volume L)
    (m : Motion) (hm : volume K ≤ overlap K L m) : move m '' L = K := by
  have hc : IsCompact (move m '' L) := hl.1.image (home m).continuous
  refine Subset.antisymm (full hc hk.1 ?_ ?_) (full hk.1 hc (regular hk) hm)
  · change home m '' L ⊆ closure (interior (home m '' L))
    rw [← (home m).image_interior, ← (home m).image_closure]
    exact image_mono (regular hl)
  · rw [vol m hl, ← hv, inter_comm]
    exact hm

lemma fit_move (S : Finset ℕ) (m : Motion) :
    Fits q S (move m '' K) ↔ Fits q S K := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(n.1.trans m.1.symm, m.1.symm (n.2 - m.2)), fun i hi => ?_⟩
    obtain ⟨x, hx, he⟩ := hn i hi
    change m.1.symm (n.1 (q i)) + m.1.symm (n.2 - m.2) ∈ K
    rw [← map_add, ← add_sub_assoc, ← show move m x = n.1 (q i) + n.2 from he]
    simpa [move]
  · rintro ⟨n, hn⟩
    refine ⟨(n.1.trans m.1, m.1 n.2 + m.2), fun i hi => ⟨_, hn i hi, ?_⟩⟩
    simp [move, map_add, add_assoc]

lemma incl (hq : DenseRange q) {t : ℕ → Finset ℕ} (ht : Function.Surjective t)
    (hk : Body K) (hl : Body L) (he : score q t K = score q t L) :
    ∃ m, move m '' L ⊆ K := by
  classical
  unfold score at he
  have he' := Cardinal.cantorFunction_injective (by norm_num : (0:ℝ) < 1/3)
    (by norm_num) (mul_left_cancel₀ (by norm_num : (2:ℝ)/3 ≠ 0) he)
  apply embed hq hk hl
  intro S
  obtain ⟨n,rfl⟩ := ht S
  have h := congrFun he' n
  simp only [decide_eq_decide] at h
  exact h.mpr

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_409981.main := by
  classical
  let q := TopologicalSpace.denseSeq Plane
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq Plane
  obtain ⟨t, ht⟩ := exists_surjective_nat (Finset ℕ)
  refine ⟨score q t, ?_, ?_, ⟨q,t,hq,ht,rfl⟩, ?_⟩
  · intro K L h
    unfold score
    refine mul_le_mul_of_nonneg_left (Cardinal.cantorFunction_le (by norm_num)
      (by norm_num) ?_) (by norm_num)
    intro n
    simp only [decide_eq_true_eq]
    rintro ⟨m, hm⟩
    exact ⟨m, fun i hi => h (hm i hi)⟩
  · intro K m
    simp only [score, fit_move]
  intro K L hk hl he
  obtain ⟨a, ha⟩ := incl hq ht hk hl he
  obtain ⟨b, hb⟩ := incl hq ht hl hk he.symm
  have hv : volume K = volume L := le_antisymm
    ((vol b hk).symm.le.trans (measure_mono hb))
    ((vol a hl).symm.le.trans (measure_mono ha))
  have ha' : volume K ≤ overlap K L a := by
    rw [overlap, inter_eq_self_of_subset_right ha, vol a hl, hv]
  refine ⟨⟨a, fun n => (measure_mono inter_subset_left).trans ha'⟩, ?_⟩
  intro m hm
  have eq := agree hk hl hv m (ha'.trans (hm a))
  refine ⟨eq, fun n => ?_⟩
  rw [hullArea, eq, union_self, hk.2.1.convexHull_eq]
  exact measure_mono (subset_union_left.trans (subset_convexHull ℝ _))
