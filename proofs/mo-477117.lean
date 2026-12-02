import OMAStatements.S_mo_477117

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_477117

-- The Cantor set measure calculation is adapted from mo-402690.
private lemma cantor_null : volume cantorSet = 0 := by
  have hL : (· / (3 : ℝ)) '' cantorSet = (fun x : ℝ => 3 * x) ⁻¹' cantorSet := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [mem_preimage, show 3 * (a / 3) = a by ring] using ha
    · intro hx
      exact ⟨3 * x, hx, by ring⟩
  have hR : (fun x : ℝ => (2 + x) / 3) '' cantorSet =
      (fun x : ℝ => 3 * x) ⁻¹' ((fun x : ℝ => x - 2) ⁻¹' cantorSet) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [mem_preimage, show 3 * ((2 + a) / 3) - 2 = a by ring] using ha
    · intro hx
      exact ⟨3 * x - 2, hx, by ring⟩
  have hmeasure : volume cantorSet ≤ ENNReal.ofReal (1 / 3) * volume cantorSet +
      ENNReal.ofReal (1 / 3) * volume cantorSet := by
    calc
      volume cantorSet ≤ volume ((· / (3 : ℝ)) '' cantorSet) +
          volume ((fun x : ℝ => (2 + x) / 3) '' cantorSet) := by
            conv_lhs => rw [cantorSet_eq_union_halves]
            exact measure_union_le _ _
      _ = _ := by
        rw [hL, hR, Real.volume_preimage_mul_left (by norm_num),
          Real.volume_preimage_mul_left (by norm_num),
          (measurePreserving_sub_right (volume : Measure ℝ) (2 : ℝ)).measure_preimage
            isClosed_cantorSet.measurableSet.nullMeasurableSet]
        norm_num
  have hfinite : volume cantorSet ≠ ∞ := ne_top_of_le_ne_top
    (by simp [Real.volume_Icc]) (measure_mono cantorSet_subset_unitInterval)
  have hscaled : ENNReal.ofReal (1 / 3) * volume cantorSet ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hscaled, hscaled⟩) hmeasure
  rw [ENNReal.toReal_add hscaled hscaled, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hreal
  have hzero : (volume cantorSet).toReal = 0 :=
    le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hfinite

private lemma strictMonoOn_of_dense_discont {a b : ℝ} {D : Set ℝ} {f : ℝ → ℝ}
    (hinner : Ioo a b ⊆ D) (houter : D ⊆ Icc a b) (hmono : MonotoneOn f D)
    (hdense : D ⊆ closure (discontSet f D)) : StrictMonoOn f D := by
  intro x hx y hy hxy
  by_contra! hle
  have heq : f x = f y := le_antisymm (hmono hx hy hxy.le) hle
  have hsub : Ioo x y ⊆ D := fun _ hz =>
    hinner ⟨(houter hx).1.trans_lt hz.1, hz.2.trans_le (houter hy).2⟩
  obtain ⟨z, hz⟩ := exists_between hxy
  obtain ⟨w, hw, hwd⟩ :=
    mem_closure_iff_nhds.mp (hdense (hsub hz)) _ (Ioo_mem_nhds hz.1 hz.2)
  have hc : ContinuousAt f w := by
    refine (continuousAt_const (y := f x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht
    exact le_antisymm ((hmono (hsub ht) hy ht.2.le).trans_eq heq.symm)
      (hmono hx (hsub ht) ht.1.le)
  exact hwd.2 hc.continuousWithinAt

end OMA.S_mo_477117

open OMA.S_mo_477117 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477117.main) := by
  intro h
  let S : Set ℝ := insert (-1) cantorSet
  have hnull : volume S = 0 := by
    rw [show S = {-1} ∪ cantorSet from rfl, measure_union_null_iff]
    exact ⟨measure_singleton _, cantor_null⟩
  have huncountable : ¬ S.Countable := by
    have hbits : Uncountable (ℕ → Bool) := by
      rw [uncountable_iff_forall_not_surjective]
      intro g hg
      obtain ⟨n, hn⟩ := hg (fun i => !(g i i))
      have he := congrFun hn n
      cases hbit : g n n <;> simp [hbit] at he
    have hc : Uncountable cantorSet := cantorSetEquivNatToBool.uncountable_iff.mpr hbits
    exact fun hs => hc.not_countable (hs.mono (subset_insert _ _))
  obtain ⟨a, b, _, D, hinner, houter, f, hmono, _, hdense, _, himage⟩ :=
    h S hnull huncountable
  have hstrict := strictMonoOn_of_dense_discont hinner houter hmono hdense
  have hxS : (-1 : ℝ) ∈ S := mem_insert _ _
  have hyS : (0 : ℝ) ∈ S := mem_insert_of_mem _ zero_mem_cantorSet
  rw [← himage] at hxS hyS
  obtain ⟨x, hx, hfx⟩ := hxS
  obtain ⟨y, hy, hfy⟩ := hyS
  have hxy : x < y := by
    by_contra! hyx
    have hle := hmono hy hx hyx
    rw [hfx, hfy] at hle
    norm_num at hle
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  have hz : z ∈ D := hinner ⟨(houter hx).1.trans_lt hxz, hzy.trans_le (houter hy).2⟩
  have hlo := hstrict hx hz hxz
  have hhi := hstrict hz hy hzy
  rw [hfx] at hlo
  rw [hfy] at hhi
  have hzS : f z ∈ S := himage ▸ mem_image_of_mem f hz
  rcases mem_insert_iff.mp hzS with heq | hcantor
  · exact (ne_of_gt hlo) heq
  · exact (not_lt_of_ge (cantorSet_subset_unitInterval hcantor).1) hhi
