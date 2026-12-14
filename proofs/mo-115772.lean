import OMAStatements.S_mo_115772

open MeasureTheory TopologicalSpace Set OMA.S_mo_115772
open scoped NNReal ENNReal

namespace HitAux

noncomputable def d := denseSeq ℝ≥0

lemma between {x y : ℝ≥0} (h : x < y) : ∃ i, x < d i ∧ d i < y := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Dense.exists_between (denseRange_denseSeq ℝ≥0) h
  exact ⟨i, hi⟩

abbrev J := {p : ℕ × ℕ // d p.1 < d p.2}
noncomputable def time (j : J) := d j.val.2
noncomputable def obs (j : J) := d j.val.1
abbrev L (a : ℝ) := {r : ℚ // (r : ℝ) < a}

variable {Ω : Type} {a : ℝ} (B : J → L a → Set Ω)

def seen (t : ℝ≥0) (l : L a) : Set Ω :=
  ⋃ j, ⋃ (_ : time j ≤ t), B j l

def doneBy (t : ℝ≥0) : Set Ω :=
  ⋂ l, ⋃ j, ⋃ (_ : time j ≤ t), B j l ∩ (⋃ k, (seen B (time j) k)ᶜ)

lemma done_iff (w : Ω) (t : ℝ≥0) :
    w ∈ doneBy B t ↔ ∀ l, ∃ j, time j ≤ t ∧ w ∈ B j l ∧
      ∃ k, w ∉ seen B (time j) k := by
  simp only [doneBy, mem_iInter, mem_iUnion, mem_inter_iff, mem_compl_iff, exists_prop]

lemma measurable_done {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)
    (hb : ∀ j l, MeasurableSet[F (time j)] (B j l)) (t : ℝ≥0) :
    MeasurableSet[F t] (doneBy B t) := by
  refine MeasurableSet.iInter fun l => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun hj => (F.mono hj _ (hb j l)).inter
      (MeasurableSet.iUnion fun k => MeasurableSet.compl ?_)
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    F.mono (hi.trans hj) _ (hb i k)

noncomputable def stop (w : Ω) : ℝ≥0∞ := by
  classical
  exact if ({t | w ∈ doneBy B t} : Set ℝ≥0).Nonempty then
    ↑(sInf {t | w ∈ doneBy B t}) else ⊤

lemma stop_le (w : Ω) (t : ℝ≥0) : stop B w ≤ ↑t ↔ w ∈ doneBy B t := by
  classical
  unfold stop
  split_ifs with h
  · rw [ENNReal.coe_le_coe]
    refine ⟨fun ht => ?_, fun hw => csInf_le (OrderBot.bddBelow _) hw⟩
    obtain ⟨u, hu⟩ := h
    rw [done_iff]
    intro l
    obtain ⟨j, -, hj, k, hk⟩ := (done_iff B w u).mp hu l
    refine ⟨j, le_trans ?_ ht, hj, k, hk⟩
    apply le_csInf ⟨u, hu⟩
    intro v hv
    obtain ⟨i, hi, hbi, -⟩ := (done_iff B w v).mp hv k
    exact le_of_not_gt fun hlt => hk (mem_iUnion.mpr ⟨i,
      mem_iUnion.mpr ⟨hi.trans hlt.le, hbi⟩⟩)
  · exact iff_of_false (not_le.mpr ENNReal.coe_lt_top) (fun hw => h ⟨t, hw⟩)

variable (w : Ω) (x : ℝ≥0 → ℝ)
    (hx : Continuous x) (hb : ∀ j l, w ∈ B j l ↔ (l.val : ℝ) < x (obs j))

include hx hb in
lemma missing (t : ℝ≥0) (ht : ∀ s ≤ t, x s < a) :
    ∃ k, w ∉ seen B t k := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ≥0) ≤ t from bot_le)) hx.continuousOn
  obtain ⟨r, hr, hra⟩ := exists_rat_btwn (ht s hs.2)
  refine ⟨⟨r, hra⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp h
  obtain ⟨hj, hbj⟩ := mem_iUnion.mp hj
  have ho : obs j < time j := j.property
  exact (not_lt_of_ge (hmax (show obs j ∈ Icc 0 t from ⟨bot_le, ho.le.trans hj⟩)))
    (hr.trans ((hb j ⟨r, hra⟩).mp hbj))

include hx hb in
lemma agree (h0 : x 0 = 0) (ha : 0 < a) :
    stop B w = firstHit x a := by
  classical
  have lower : ∀ t, w ∈ doneBy B t → ∃ s ≤ t, a ≤ x s := by
    intro t ht
    by_contra! h
    obtain ⟨k, hk⟩ := missing B w x hx hb t h
    obtain ⟨j, hj, hbj, -⟩ := (done_iff B w t).mp ht k
    exact hk (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hbj⟩⟩)
  unfold firstHit
  split_ifs with h
  · let T := sInf {t | a ≤ x t}
    have hT : a ≤ x T :=
      (isClosed_le continuous_const hx).csInf_mem h (OrderBot.bddBelow _)
    have hpos : 0 < T := lt_of_le_of_ne bot_le (by
      intro he
      change (0 : ℝ≥0) = T at he
      rw [← he, h0] at hT
      exact ha.not_ge hT)
    apply le_antisymm
    · rw [stop_le, done_iff]
      intro l
      have hl := lt_of_lt_of_le l.property hT
      obtain ⟨b, hbT, hsub⟩ := exists_Ioc_subset_of_mem_nhds
        (hx.continuousAt (isOpen_Ioi.mem_nhds hl)) ⟨0, hpos⟩
      obtain ⟨i, hi, hiT⟩ := between hbT
      obtain ⟨k, hik, hkT⟩ := between hiT
      let j : J := ⟨(i,k), hik⟩
      refine ⟨j, hkT.le, (hb j l).mpr (hsub ⟨hi, hiT.le⟩), missing B w x hx hb _ ?_⟩
      intro s hs
      exact lt_of_not_ge fun hxs =>
        (hs.trans_lt hkT).not_ge (csInf_le (OrderBot.bddBelow _) (show s ∈ {t | a ≤ x t} from hxs))
    · by_contra! hlt
      let t := (stop B w).toNNReal
      have ht : (↑t : ℝ≥0∞) = stop B w := ENNReal.coe_toNNReal (ne_top_of_lt (hlt.trans ENNReal.coe_lt_top))
      have hd := (stop_le B w t).mp (le_of_eq ht.symm)
      obtain ⟨s, hs, hxs⟩ := lower t hd
      rw [← ht, ENNReal.coe_lt_coe] at hlt
      exact (hs.trans_lt hlt).not_ge (csInf_le (OrderBot.bddBelow _) hxs)
  · unfold stop
    split_ifs with hd
    · obtain ⟨t, ht⟩ := hd
      obtain ⟨s, -, hs⟩ := lower t ht
      exact (h ⟨s, hs⟩).elim
    · rfl

end HitAux

open HitAux

theorem OMA.solution : type_of% @OMA.S_mo_115772.main := by
  intro Ω m P _ F A hA hpaths a ha
  have raw (j : J) (l : L a) := hA (obs j) (time j) j.property
    (Ioi (l.val : ℝ)) measurableSet_Ioi
  choose B hm he using raw
  refine ⟨stop B, fun t => ?_, ?_⟩
  · have eq : {w | stop B w ≤ ↑t} = doneBy B t := Set.ext fun w => stop_le B w t
    change MeasurableSet[F t] {w | stop B w ≤ (↑t : ℝ≥0∞)}
    rw [eq]
    exact measurable_done B F hm t
  · have hall : ∀ᵐ w ∂P, ∀ j l, w ∈ B j l ↔ (l.val : ℝ) < A (obs j) w := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun l => ?_
      filter_upwards [he j l] with w hw
      exact iff_of_eq hw
    filter_upwards [hpaths, hall] with w hw hb
    exact agree B w (fun t => A t w) hw.2 hb hw.1 ha
