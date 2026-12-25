import OMAStatements.S_mo_132847
open OMA.S_mo_132847 Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Front132847
noncomputable section

def shear (K : Knot) (b : ℝ) : Knot where
  x t := K.x t + b * K.y t
  y := K.y
  z t := K.z t + (b / 2) * K.y t ^ 2
  u t := K.u t + b * K.v t
  v := K.v
  sx := K.sx.add (contDiff_const.mul K.sy)
  sy := K.sy
  sz := K.sz.add (contDiff_const.mul (K.sy.pow 2))
  su := K.su.add (contDiff_const.mul K.sv)
  sv := K.sv
  px t := by simp only [K.px t, K.py t]
  py := K.py
  pz t := by simp only [K.pz t, K.py t]
  pu t := by simp only [K.pu t, K.pv t]
  pv := K.pv
  dx t := (K.dx t).add ((K.dy t).const_mul b)
  dy := K.dy
  contact t := by
    have e : K.y t * (K.u t + b * K.v t) =
        K.y t * K.u t + b / 2 * ((↑(2 : ℕ) : ℝ) * K.y t ^ (2 - 1 : ℕ) * K.v t) := by
      norm_num
      ring
    exact e.symm ▸ (K.contact t).add (((K.dy t).pow 2).const_mul (b / 2))
  regular t ht hv := K.regular t (by simpa [hv] using ht) hv
  embedded a c hx hy hz := by
    rw [hy] at hx hz
    exact K.embedded a c (add_right_cancel hx) hy (add_right_cancel hz)

lemma deform (K : Knot) (b : ℝ) : Isotopic K (shear K b) := by
  apply Relation.EqvGen.rel
  refine ⟨fun s => shear K (s*b), ?_, by simp, ?_⟩
  · cases K
    simp [shear]
  · intro f hf
    simp only [mem_insert_iff, mem_singleton_iff] at hf
    have hx := K.sx.comp (contDiff_snd (E := ℝ))
    have hy := K.sy.comp (contDiff_snd (E := ℝ))
    have hz := K.sz.comp (contDiff_snd (E := ℝ))
    rcases hf with rfl | rfl | rfl
    · exact (hx.add ((contDiff_fst.mul contDiff_const).mul hy)).contDiffOn
    · exact hy.contDiffOn
    · exact (hz.add (((contDiff_fst.mul contDiff_const).div_const 2).mul
        (hy.pow 2))).contDiffOn

lemma chooseSlope (K : Knot) {a d : ℝ} (had : a < d) :
    ∃ b ∈ Ioo a d, Ordinary (shear K b) := by
  let f : ℝ → ℝ := fun t => -K.u t / K.v t
  let S := {t | HasDerivAt f 0 t}
  have null : volume (f '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    · intro t ht
      apply HasFDerivAt.hasFDerivWithinAt
      rw [hasFDerivAt_iff_hasDerivAt]
      exact ht
    · intro t _
      simp [ContinuousLinearMap.det]
  obtain ⟨b, hb, hout⟩ := Set.not_subset.mp (show ¬ Ioo a d ⊆ f '' S from by
    intro h
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr had)).ne'
      (measure_mono_null h null))
  refine ⟨b, hb, ?_⟩
  intro t ht hbad
  change K.u t + b * K.v t = 0 at ht
  have hv : K.v t ≠ 0 := fun h => K.regular t (by simpa [h] using ht) h
  have U := (K.su.differentiable (by simp) t).hasDerivAt
  have V := (K.sv.differentiable (by simp) t).hasDerivAt
  have hzero : deriv K.u t + b * deriv K.v t = 0 :=
    (U.add (V.const_mul b)).deriv.symm.trans hbad
  apply hout
  refine ⟨t, ?_, (div_eq_iff hv).mpr (by linarith)⟩
  change HasDerivAt f 0 t
  have e : (-deriv K.u t * K.v t - -K.u t * deriv K.v t) / K.v t ^ 2 = 0 := by
    rw [show -deriv K.u t = b * deriv K.v t by linarith,
      show -K.u t = b * K.v t by linarith]
    ring
  rw [← e]
  exact U.neg.div V hv

def Uniform (K : Knot) (s : ℝ) : Prop :=
  ∀ t, K.u t = 0 → 0 < s * K.v t

lemma widen (K : Knot) (s : ℝ) (hs : s ≠ 0) (h : Uniform K s) : Gap K := by
  let T := Icc (0 : ℝ) 1
  let B : Set (T × ℝ) := {p | K.u p.1 + p.2 * K.v p.1 = 0 ∧ s * K.v p.1 ≤ 0}
  have hu : Continuous (fun p : T × ℝ => K.u p.1) :=
    K.su.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hv : Continuous (fun p : T × ℝ => K.v p.1) :=
    K.sv.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have closed : IsClosed B := (isClosed_eq (hu.add (continuous_snd.mul hv)) continuous_const).inter
    (isClosed_le (continuous_const.mul hv) continuous_const)
  have : CompactSpace T := by unfold T; infer_instance
  have ho := (isClosedMap_snd_of_compactSpace B closed).isOpen_compl
  have good : (0 : ℝ) ∈ (Prod.snd '' B)ᶜ := by
    rintro ⟨⟨t,b⟩, ⟨ht,hle⟩, (rfl : b = 0)⟩
    exact (h t (by simpa using ht)).not_ge hle
  obtain ⟨a,d,had,sub⟩ := ho.exists_Ioo_subset ⟨0,good⟩
  refine ⟨s,a,d,hs,had,?_⟩
  intro b hb t ht
  by_contra! hn
  let r : T := ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have eu : K.u r = K.u t := by
    simpa only [r, Int.fract, zsmul_eq_mul, mul_one] using K.pu.sub_zsmul_eq (x := t) ⌊t⌋
  have ev : K.v r = K.v t := by
    simpa only [r, Int.fract, zsmul_eq_mul, mul_one] using K.pv.sub_zsmul_eq (x := t) ⌊t⌋
  apply sub hb
  refine ⟨(r,b), ?_, rfl⟩
  change K.u r + b * K.v r = 0 ∧ s * K.v r ≤ 0
  rw [eu, ev]
  exact ⟨ht, hn⟩

lemma stable {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : g t ≠ 0) :
    ∀ᶠ r in 𝓝 t, g r ≠ 0 ∧ (0 < g r ↔ 0 < g t) := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · filter_upwards [hg.continuousAt.eventually (eventually_lt_nhds hn)] with r hr
    exact ⟨hr.ne, iff_of_false hr.not_gt hn.not_gt⟩
  · filter_upwards [hg.continuousAt.eventually (eventually_gt_nhds hp)] with r hr
    exact ⟨hr.ne', iff_of_true hr hp⟩

lemma signs {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < x * y ↔ (0 < x ↔ 0 < y) := by
  rw [mul_pos_iff]
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k <;>
    simp [h, k, h.not_gt, k.not_gt]

lemma fromLabels (K : Knot) (h : Binary K) : Gap K := by
  obtain ⟨p, ⟨_,arc,cusp⟩, _, low⟩ := h
  let f := fun t => if K.u t = 0 then 0 < K.v t else (p t = 1 ↔ 0 < K.u t)
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    by_cases ht : K.u t = 0
    · have hv := K.regular t ht
      filter_upwards [stable K.sv.continuous hv, cusp t ht] with r hr hp
      apply propext
      by_cases hu : K.u r = 0
      · simpa [f, ht, hu] using hr.2
      simp only [f, if_neg hu, if_pos ht, hp hu, low t ht, zero_add]
      have hsg := signs hu hv
      split <;> simp only [zero_ne_one, false_iff, true_iff] <;> tauto
    · filter_upwards [stable K.su.continuous ht, arc t ht] with r hr hp
      simp only [f, if_neg hr.1, if_neg ht, hp, hr.2]
  have allC : ∀ t, K.u t = 0 → (0 < K.v t ↔ f 0) := by
    intro t ht
    have e := lc.apply_eq_of_preconnectedSpace t 0
    exact Iff.of_eq ((show (0 < K.v t) = f t by simp [f, ht]).trans e)
  by_cases h0 : f 0
  · apply widen K 1 one_ne_zero
    intro t ht
    simpa using (allC t ht).mpr h0
  · apply widen K (-1) (by norm_num)
    intro t ht
    have hn := lt_of_le_of_ne (le_of_not_gt (mt (allC t ht).mp h0)) (K.regular t ht)
    simpa using hn

lemma makeLabels (K : Knot) {s : ℝ} (hs : s ≠ 0) (h : Uniform K s) : Binary K := by
  let p : ℝ → ℤ := fun t => if 0 < K.u t * s then 1 else 0
  have low : ∀ t, K.u t = 0 → p t = 0 := by
    intro t ht
    simp [p, ht]
  refine ⟨p, ⟨?_, ?_, ?_⟩, ?_, low⟩
  · intro t
    simp only [p, K.pu t]
  · intro t ht
    filter_upwards [stable (K.su.continuous.mul continuous_const) (mul_ne_zero ht hs)]
      with r hr
    change K.u r * s ≠ 0 ∧ (0 < K.u r * s ↔ 0 < K.u t * s) at hr
    simp only [p, hr.2]
  · intro t ht
    apply Eventually.of_forall
    intro r hr
    have hv := K.regular t ht
    have e : 0 < K.u r * s ↔ 0 < K.u r * K.v t := by
      rw [signs hr hs, signs hr hv, (signs hs hv).mp (h t ht)]
    rw [low t ht, zero_add]
    simp only [p, e]
  · intro t
    unfold p
    split <;> simp

end
end Front132847

open Front132847

theorem OMA.solution : type_of% @OMA.S_mo_132847.main := by
  intro K
  constructor
  · rintro ⟨_, L, iso, _, h⟩
    exact ⟨L, iso, fromLabels L h⟩
  · rintro ⟨M, iso, s, a, d, hs, had, gap⟩
    obtain ⟨b,hb,ord⟩ := chooseSlope M had
    have path : Isotopic K (shear M b) := Relation.EqvGen.trans _ _ _ iso (deform M b)
    have h := makeLabels (shear M b) hs (gap b hb)
    refine ⟨⟨_, path, ord, ?_⟩, _, path, ord, h⟩
    obtain ⟨p,hp,_⟩ := h
    exact ⟨p,hp⟩
