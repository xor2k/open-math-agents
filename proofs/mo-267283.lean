import OMAStatements.S_mo_267283

open Real Set MeasureTheory OMA.S_mo_267283
namespace SofaProof
noncomputable section

lemma piece {p : Params} {l u : ℝ} (h : l ≤ u)
    {g G : ℝ → ℝ} (cg : Continuous g)
    (dg : ∀ t, HasDerivAt g (-G t) t) (dG : ∀ t, HasDerivAt G (g t) t)
    (r d : ℝ → ℝ) (e : ℝ)
    (hr : ∀ t ∈ Ioc l u, radius p t = r t)
    (dr : ∀ t, HasDerivAt r (d t) t) (dd : ∀ t, HasDerivAt d e t) :
    IntervalIntegrable (fun t => radius p t * g t) volume l u ∧
    (∫ t in l..u, radius p t * g t) =
      ((r u - e) * G u + d u * g u) - ((r l - e) * G l + d l * g l) := by
  have he : EqOn (fun t => radius p t * g t) (fun t => r t * g t) (uIoc l u) := by
    rw [uIoc_of_le h]
    intro t ht
    dsimp
    rw [hr t ht]
  have hi := ((show Continuous r from continuous_iff_continuousAt.mpr
    fun t => (dr t).continuousAt).mul cg).intervalIntegrable l u (μ := volume)
  refine ⟨(intervalIntegrable_congr he).mpr hi, ?_⟩
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => he ht)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (r t - e) * G t + d t * g t) _ hi
  intro t _
  convert (((dr t).sub_const e).mul (dG t)).add ((dd t).mul (dg t)) using 1
  <;> first | rfl | (simp only [Pi.mul_apply]; ring)

set_option maxHeartbeats 1500000 in
lemma total (p : Params) (hp : IsGerver p)
    {g G : ℝ → ℝ} (cg : Continuous g)
    (dg : ∀ t, HasDerivAt g (-G t) t) (dG : ∀ t, HasDerivAt G (g t) t) :
    IntervalIntegrable (fun t => radius p t * g t) volume 0 T ∧
    (∫ t in (0:ℝ)..T, radius p t * g t) =
      -G 0 / 2 - p.a / 2 * G p.φ - g p.φ / 2 +
      ((1 - p.a - p.θ + p.φ) * G p.θ - g p.θ) / 2 +
      (-G (T - p.θ) + (1 - p.a - p.θ + p.φ) * g (T - p.θ)) / 2 +
      (p.b + 1/2) * G (T - p.φ) + (1+p.a)/2 * g (T - p.φ) := by
  obtain ⟨hf, hh, ht, _, _, _, _, _, eq⟩ := hp
  have hm : p.θ ≤ T - p.θ := by unfold T; linarith
  obtain ⟨i₁, e₁⟩ := piece (p := p) hf.le cg dg dG (fun _ => 1/2) (fun _ => 0) 0
    (fun t h => by simp [radius, h.2]) (fun t => hasDerivAt_const _ _)
    (fun t => hasDerivAt_const _ _)
  obtain ⟨i₂, e₂⟩ := piece (p := p) hh cg dg dG
    (fun t => (1+p.a+t-p.φ)/2) (fun _ => 1/2) 0
    (fun t h => by simp [radius, not_le.mpr h.1, h.2])
    (fun t => by simpa using (((hasDerivAt_id' t).const_add (1+p.a)).sub_const p.φ).div_const 2)
    (fun t => hasDerivAt_const _ _)
  obtain ⟨i₃, e₃⟩ := piece (p := p) hm cg dg dG (fun t => p.a+t-p.φ) (fun _ => 1) 0
    (fun t h => by simp [radius, not_le.mpr h.1, not_le.mpr (hh.trans_lt h.1), h.2])
    (fun t => ((hasDerivAt_id' t).const_add p.a).sub_const p.φ)
    (fun t => hasDerivAt_const _ _)
  obtain ⟨i₄, e₄⟩ := piece (p := p) (sub_le_sub_left hh T) cg dg dG
    (fun t => p.b - (T-t-p.φ)*(1+p.a)/2 - (T-t-p.φ)^2/4)
    (fun t => (1+p.a+ (T-t-p.φ))/2) (-1/2)
    (fun t h => by simp [radius, not_le.mpr h.1, not_le.mpr (hm.trans_lt h.1),
      not_le.mpr (hh.trans_lt (hm.trans_lt h.1)), h.2])
    (fun t => by
      have D := ((hasDerivAt_id' t).const_sub T).sub_const p.φ
      convert (((D.mul_const (1+p.a)).div_const 2).const_sub p.b).sub
        ((D.pow 2).div_const 4) using 1 <;> first | rfl | ring)
    (fun t => by
      exact ((((hasDerivAt_id' t).const_sub T).sub_const p.φ).const_add (1+p.a)).div_const 2)
  obtain ⟨i₅, e₅⟩ := piece (p := p) (sub_le_self T hf.le) cg dg dG
    (fun _ => 0) (fun _ => 0) 0
    (fun t h => by
      have hl := (sub_le_sub_left hh T).trans_lt h.1
      simp [radius, not_le.mpr h.1, not_le.mpr hl, not_le.mpr (hm.trans_lt hl),
        not_le.mpr (hh.trans_lt (hm.trans_lt hl))])
    (fun t => hasDerivAt_const _ _) (fun t => hasDerivAt_const _ _)
  refine ⟨i₁.trans (i₂.trans (i₃.trans (i₄.trans i₅))), ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ (i₂.trans (i₃.trans (i₄.trans i₅))),
    ← intervalIntegral.integral_add_adjacent_intervals i₂ (i₃.trans (i₄.trans i₅)),
    ← intervalIntegral.integral_add_adjacent_intervals i₃ (i₄.trans i₅),
    ← intervalIntegral.integral_add_adjacent_intervals i₄ i₅, e₁, e₂, e₃, e₄, e₅]
  linear_combination G (T - p.θ) * eq

lemma pos {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < sin t ∧ 0 < cos t := by
  unfold T at ht
  exact ⟨sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩⟩

lemma rad (p : Params) (hp : IsGerver p) (t : ℝ) : 0 ≤ radius p t := by
  obtain ⟨hf, hh, ht, ha, _, _, _, _, eq⟩ := hp
  have hm : p.θ ≤ T - p.θ := by unfold T; linarith
  unfold radius
  split_ifs with h₁ h₂ h₃ h₄
  · norm_num
  · linarith
  · linarith
  · have h : 0 ≤ T-t-p.φ := by linarith
    have hu : T-t-p.φ ≤ p.θ-p.φ := by linarith
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+p.a by linarith),
      pow_le_pow_left₀ h hu 2]
  · exact le_rfl

set_option maxHeartbeats 800000 in
lemma bounds (p : Params) (hp : IsGerver p) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 ≤ y p t * cos t + (x p t - 1) * sin t ∧
    y p t * cos t + (x p t - 1) * sin t ≤ 1 := by
  obtain ⟨ic, _⟩ := total p hp (G := sin) continuous_cos hasDerivAt_cos hasDerivAt_sin
  obtain ⟨is, es⟩ := total p hp (G := fun t => -cos t) continuous_sin
    (fun t => by simpa using hasDerivAt_sin t)
    (fun t => by simpa using (hasDerivAt_cos t).fun_neg)
  have one : (∫ u in (0:ℝ)..T, radius p u * sin u) = 1 := by
    rw [es]
    simp only [T, cos_zero, sin_pi_div_two_sub, cos_pi_div_two_sub]
    linear_combination hp.2.2.2.2.2.2.2.1
  have sub : uIcc t T ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.2.le, uIcc_of_le (ht.1.trans ht.2).le]
    exact Icc_subset_Icc ht.1.le le_rfl
  have ic' := ic.mono_set sub
  have is' := is.mono_set sub
  have sy : ∀ u ∈ Icc 0 T, 0 ≤ radius p u * sin u := by
    intro u hu
    exact mul_nonneg (rad p hp u) (sin_nonneg_of_nonneg_of_le_pi hu.1
      (hu.2.trans (by unfold T; linarith [pi_pos])))
  have yl : 0 ≤ y p t := intervalIntegral.integral_nonneg ht.2.le
    (fun u hu => sy u ⟨ht.1.le.trans hu.1, hu.2⟩)
  have yu : y p t ≤ 1 := by
    rw [← one]
    exact intervalIntegral.integral_mono_interval ht.1.le ht.2.le le_rfl
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => sy u ⟨hu.1.le, hu.2⟩) is
  constructor
  · unfold y x
    rw [sub_sub_cancel_left, neg_mul, ← sub_eq_add_neg,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (is'.mul_const _) (ic'.mul_const _)]
    apply intervalIntegral.integral_nonneg ht.2.le
    intro u hu
    rw [mul_assoc, mul_assoc, ← mul_sub, ← sin_sub]
    exact mul_nonneg (rad p hp u) (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.1)
      (by unfold T at *; linarith [hu.2, ht.1, pi_pos]))
  · have xc : x p t ≤ 1 := by
      apply sub_le_self
      apply intervalIntegral.integral_nonneg ht.2.le
      intro u hu
      exact mul_nonneg (rad p hp u) (cos_nonneg_of_mem_Icc
        ⟨by linarith [ht.1, hu.1, pi_pos], hu.2⟩)
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr xc) (pos ht).1.le)).trans
        ((mul_le_of_le_one_right yl (cos_le_one t)).trans yu)

lemma span (p : Params) (hp : IsGerver p) (hl : leftEnd p ≤ 1) :
    horizontalLength (sofa p) = 1 - leftEnd p := by
  have walls : ∀ t ∈ Ioo 0 T, cos t ≤ firstWall p t ∧ firstWall p t ≤ 1 + cos t ∧
      -leftEnd p * sin t ≤ secondWall p t ∧ secondWall p t ≤ 1 - leftEnd p * sin t := by
    intro t ht
    have h := bounds p hp ht
    have k := bounds p hp (t := T-t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    rw [show cos (T-t) = sin t from cos_pi_div_two_sub t,
        show sin (T-t) = cos t from sin_pi_div_two_sub t] at k
    unfold firstWall secondWall
    constructor
    · linarith [k.1]
    constructor
    · linarith [k.2]
    constructor
    · linarith [h.1]
    · linarith [h.2]
  have r : (1:ℝ) ∈ Prod.fst '' sofa p := by
    refine ⟨(1,0), ⟨⟨hl, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩, rfl⟩
    intro t ht
    obtain ⟨a,b,c,_⟩ := walls t ht
    dsimp
    refine ⟨by linarith, ?_, Or.inl (by linarith)⟩
    linarith [mul_le_mul_of_nonneg_right hl (pos ht).1.le]
  have l : leftEnd p ∈ Prod.fst '' sofa p := by
    refine ⟨(leftEnd p,0), ⟨⟨le_rfl, hl⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩, rfl⟩
    intro t ht
    obtain ⟨a,_,c,d⟩ := walls t ht
    dsimp
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hl (pos ht).2.le],
      by linarith, Or.inr (by linarith)⟩
  have mx : IsGreatest (Prod.fst '' sofa p) 1 :=
    ⟨r, by rintro _ ⟨q,hq,rfl⟩; exact hq.1.2⟩
  have mn : IsLeast (Prod.fst '' sofa p) (leftEnd p) :=
    ⟨l, by rintro _ ⟨q,hq,rfl⟩; exact hq.1.1⟩
  exact congrArg₂ (· - ·) mx.csSup_eq mn.csInf_eq

lemma length_eq (p : Params) (hp : IsGerver p) :
    1 - leftEnd p = (2 / 3 : ℝ) * ((2 * p.a + 1) * sin p.φ + 2 * (p.b + 1) * cos p.φ) := by
  obtain ⟨_, e⟩ := total p hp (G := sin) continuous_cos hasDerivAt_cos hasDerivAt_sin
  unfold leftEnd x
  rw [e]
  simp only [T, sin_zero, sin_pi_div_two_sub, cos_pi_div_two_sub]
  linear_combination -4 / 3 * hp.2.2.2.2.2.2.1

def cap (p : Params) (u k t : ℝ) :=
  min ((firstWall p t - k - u * cos t) / sin t)
    ((secondWall p t - k + u * sin t) / cos t)

lemma faces (p : Params) (u v t : ℝ) (ht : t ∈ Ioo 0 T) :
    (v ≤ cap p u 0 t ∧ cap p u 1 t ≤ v) ↔
      u * cos t + v * sin t ≤ firstWall p t ∧
      -u * sin t + v * cos t ≤ secondWall p t ∧
      (firstWall p t - 1 ≤ u * cos t + v * sin t ∨
        secondWall p t - 1 ≤ -u * sin t + v * cos t) := by
  obtain ⟨s,c⟩ := pos ht
  simp only [cap, le_min_iff, min_le_iff, le_div_iff₀ s, le_div_iff₀ c,
    div_le_iff₀ s, div_le_iff₀ c, and_assoc]
  rw [neg_mul]
  exact and_congr (by constructor <;> intro <;> linarith)
    (and_congr (by constructor <;> intro <;> linarith)
      (or_congr (by constructor <;> intro <;> linarith)
        (by constructor <;> intro <;> linarith)))

lemma section_volume (p : Params) (u : ℝ) (hu : u ∈ Icc (leftEnd p) 1) :
    (volume (slice (sofa p) u)).toReal = max 0 (upper p u - lower p u) := by
  let A := fun k : ℝ => (fun t => clip (cap p u k t)) '' Ioo 0 T
  have U : upper p u = sInf (A 0) := by simp [upper, A, cap]
  have D : lower p u = sSup (A 1) := rfl
  have M (k : ℝ) (t : ℝ) (ht : t ∈ Ioo 0 T) : clip (cap p u k t) ∈ A k :=
    mem_image_of_mem _ ht
  have N (k : ℝ) : (A k).Nonempty :=
    (nonempty_Ioo.mpr (show 0 < T by unfold T; positivity)).image _
  have B (k : ℝ) : BddBelow (A k) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact le_max_left _ _
  have C (k : ℝ) : BddAbove (A k) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact max_le zero_le_one (min_le_left _ _)
  have inner : Ioo (lower p u) (upper p u) ⊆ slice (sofa p) u := by
    intro v hv
    obtain ⟨a,b⟩ := hv
    rw [D] at a
    rw [U] at b
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr (show 0 < T by unfold T; positivity)
    have h₀ : 0 < v := lt_of_le_of_lt (le_max_left _ _)
      ((le_csSup (C 1) (M 1 t ht)).trans_lt a)
    have h₁ : v < 1 := (b.trans_le (csInf_le (B 0) (M 0 t ht))).trans_le
      (max_le zero_le_one (min_le_left _ _))
    refine ⟨hu, ⟨h₀.le,h₁.le⟩, ?_⟩
    intro w hw
    apply (faces p u v w hw).mp
    have r := b.trans_le (csInf_le (B 0) (M 0 w hw))
    have s := (le_csSup (C 1) (M 1 w hw)).trans_lt a
    unfold clip at r s
    exact ⟨((lt_max_iff.mp r).resolve_left h₀.not_gt).le.trans (min_le_right _ _),
      ((min_lt_iff.mp (lt_of_le_of_lt (le_max_right _ _) s)).resolve_left h₁.not_gt).le⟩
  have outer : slice (sofa p) u ⊆ Icc (lower p u) (upper p u) := by
    intro v hv
    obtain ⟨_,⟨a,b⟩,w⟩ := hv
    rw [D,U]
    constructor
    · apply csSup_le (N 1)
      rintro _ ⟨t,ht,rfl⟩
      exact max_le a ((min_le_right _ _).trans ((faces p u v t ht).mpr (w t ht)).2)
    · apply le_csInf (N 0)
      rintro _ ⟨t,ht,rfl⟩
      exact (le_min b ((faces p u v t ht).mpr (w t ht)).1).trans (le_max_right _ _)
  have eq := le_antisymm (measure_mono outer)
    (show volume (Icc (lower p u) (upper p u)) ≤ volume (slice (sofa p) u) by
      simpa only [Real.volume_Icc, Real.volume_Ioo] using measure_mono (μ := volume) inner)
  rw [eq, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]

lemma area (p : Params) :
    (∫ u, (volume (slice (sofa p) u)).toReal) =
    ∫ u in Icc (leftEnd p) 1, max 0 (upper p u - lower p u) := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ Icc (leftEnd p) 1
  · rw [indicator_of_mem hu]
    exact section_volume p u hu
  · have empty : slice (sofa p) u = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun v h => hu h.1
    rw [indicator_of_notMem hu, empty, measure_empty, ENNReal.toReal_zero]

end
end SofaProof

open SofaProof

theorem OMA.solution : type_of% @OMA.S_mo_267283.main := by
  intro p hp
  dsimp only
  have hf : p.φ ∈ Ioo 0 T := ⟨hp.1, hp.2.1.trans_lt
    (hp.2.2.1.trans_lt (by unfold T; linarith [pi_pos]))⟩
  obtain ⟨s,c⟩ := pos hf
  have ha := hp.2.2.2.1
  have hb := hp.2.2.2.2.1
  have h : 0 < 1 - leftEnd p := by
    rw [length_eq p hp]
    positivity
  rw [← length_eq p hp]
  have e := span p hp (sub_nonneg.mp h.le)
  exact ⟨h, e, by unfold averageHeight; rw [area, e]⟩
