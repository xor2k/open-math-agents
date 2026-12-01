import OMAStatements.S_mo_362736
import Mathlib

open Set Filter Topology

namespace OMA.Mo362736

-- The subgraph has peaks at the reciprocals of positive integers and arbitrarily deep troughs.
private noncomputable def roof (x : ℝ) : ℝ :=
  -(Real.sin (Real.pi / x)) ^ 2 / x

private def region : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2 ≤ 0 ∧ (0 < p.1 → p.2 ≤ roof p.1)}

private lemma roof_nonpos {x : ℝ} (hx : 0 ≤ x) : roof x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hx

private lemma roof_continuousOn : ContinuousOn roof (Ioi 0) := by
  have hdiv : ContinuousOn (fun x : ℝ => Real.pi / x) (Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hx => (mem_Ioi.mp hx).ne')
  exact ((Real.continuous_sin.comp_continuousOn hdiv).pow 2).neg.div
    continuousOn_id (fun _ hx => (mem_Ioi.mp hx).ne')

private lemma roof_peak (n : ℕ) : roof (1 / (n : ℝ)) = 0 := by
  have he : Real.pi / (1 / (n : ℝ)) = (n : ℝ) * Real.pi := by
    rw [div_div_eq_mul_div, div_one, mul_comm]
  rw [roof, he, Real.sin_nat_mul_pi]
  simp

private lemma exists_trough (B : ℝ) : ∃ x ∈ Ioc (0 : ℝ) 1, roof x < B := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-B + 1)
  let d : ℝ := 1 / 2 + (n + 1 : ℝ) * 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have he : Real.pi / (1 / d) = Real.pi / 2 + (n + 1 : ℝ) * (2 * Real.pi) := by
    rw [div_div_eq_mul_div, div_one]
    dsimp [d]
    ring
  refine ⟨1 / d, ⟨by positivity, (div_le_iff₀ hd).2 (by simpa using hd1)⟩, ?_⟩
  have hs : Real.sin (Real.pi / (1 / d)) = 1 := by
    rw [he, ← Nat.cast_succ, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  rw [roof, hs, one_pow, div_div_eq_mul_div, div_one]
  dsimp [d]
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private lemma region_closed : IsClosed region := by
  have h : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ roof p.1 < p.2} := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => (roof p.1, p.2)) (Prod.fst ⁻¹' Ioi 0) :=
      (roof_continuousOn.comp continuous_fst.continuousOn (fun _ h => h)).prodMk
        continuous_snd.continuousOn
    exact hc.isOpen_inter_preimage (isOpen_Ioi.preimage continuous_fst) isOpen_lt_prod
  have he : region = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.2 ≤ 0} ∩
      {p : ℝ × ℝ | 0 < p.1 ∧ roof p.1 < p.2}ᶜ := by
    ext p
    simp only [region, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_and, not_lt]
    tauto
  rw [he]
  exact ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_snd continuous_const)).inter h.isClosed_compl

private lemma region_inf {p q : ℝ × ℝ} (hp : p ∈ region) (hq : q ∈ region) :
    p ⊓ q ∈ region := by
  change 0 ≤ min p.1 q.1 ∧ min p.2 q.2 ≤ 0 ∧
    (0 < min p.1 q.1 → min p.2 q.2 ≤ roof (min p.1 q.1))
  refine ⟨le_min hp.1 hq.1, (min_le_left _ _).trans hp.2.1, ?_⟩
  intro hx
  rcases le_total p.1 q.1 with h | h
  · rw [min_eq_left h] at hx ⊢
    exact (min_le_left _ _).trans (hp.2.2 hx)
  · rw [min_eq_right h] at hx ⊢
    exact (min_le_right _ _).trans (hq.2.2 hx)

private lemma region_connected : IsConnected region := by
  let domain := Ioi (0 : ℝ) ×ˢ Iic (0 : ℝ)
  let lift (p : ℝ × ℝ) := (p.1, roof p.1 + p.2)
  have hc : ContinuousOn lift domain :=
    continuous_fst.continuousOn.prodMk
      ((roof_continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)).add
        continuous_snd.continuousOn)
  have hins : lift '' domain ⊆ region := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨hx.le, add_nonpos (roof_nonpos hx.le) hy, fun _ => add_le_of_nonpos_right hy⟩
  have heq : closure (lift '' domain) = region := by
    refine le_antisymm (closure_minimal hins region_closed) ?_
    rintro ⟨x, y⟩ ⟨hx, hy, hroof⟩
    by_cases h : 0 < x
    · exact subset_closure ⟨(x, y - roof x), ⟨h, sub_nonpos.mpr (hroof h)⟩,
        by simp [lift]⟩
    · have hzero : x = 0 := le_antisymm (le_of_not_gt h) hx
      subst x
      have hlim : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1), y)) atTop (𝓝 (0, y)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      have hp : roof (1 / ((n : ℝ) + 1)) = 0 := by simpa using roof_peak (n + 1)
      exact ⟨(1 / ((n : ℝ) + 1), y), ⟨by change 0 < 1 / ((n : ℝ) + 1); positivity, hy⟩,
        by simp only [lift, hp, zero_add]⟩
  rw [← heq]
  exact ((isConnected_Ioi.prod isConnected_Iic).image lift hc).closure

private lemma region_not_pathConnected : ¬ IsPathConnected region := by
  intro h
  have hzero : ((0, 0) : ℝ × ℝ) ∈ region := ⟨le_rfl, le_rfl, fun hn => (lt_irrefl _ hn).elim⟩
  have hone : ((1, 0) : ℝ × ℝ) ∈ region := by
    refine ⟨zero_le_one, le_rfl, fun _ => ?_⟩
    simpa using (roof_peak 1).ge
  obtain ⟨p, hp⟩ := h.joinedIn _ hzero _ hone
  obtain ⟨B, hB⟩ := isCompact_range (continuous_snd.comp p.continuous) |>.bddBelow
  obtain ⟨x, hx, hroof⟩ := exists_trough B
  have hxs : x ∈ Icc ((p 0).1) ((p 1).1) := by
    simpa only [Path.source, Path.target] using (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 (continuous_fst.comp p.continuous) hxs
  change (p t).1 = x at ht
  have hb : B ≤ (p t).2 := hB ⟨t, rfl⟩
  have hu := (hp t).2.2 (ht ▸ hx.1)
  rw [ht] at hu
  exact (not_lt_of_ge (hb.trans hu)) hroof

-- The two nonnegative bumps have disjoint positive sets and recover the coordinates at the endpoints.
private noncomputable def leftBump : C(unitInterval, ℝ) :=
  ⟨fun t => max 0 (1 - 2 * (t : ℝ)), by fun_prop⟩

private noncomputable def rightBump : C(unitInterval, ℝ) :=
  ⟨fun t => max 0 (2 * (t : ℝ) - 1), by fun_prop⟩

private noncomputable def encode (p : ℝ × ℝ) : C(unitInterval, ℝ) :=
  p.1 • leftBump + p.2 • rightBump

private def decode (f : C(unitInterval, ℝ)) : ℝ × ℝ :=
  (f 0, f 1)

private lemma encode_continuous : Continuous encode := by
  unfold encode
  fun_prop

private lemma decode_continuous : Continuous decode :=
  (continuous_id.eval_const _).prodMk (continuous_id.eval_const _)

private lemma encode_apply (p : ℝ × ℝ) (t : unitInterval) :
    encode p t = p.1 * leftBump t + p.2 * rightBump t := rfl

private lemma decode_encode : Function.LeftInverse decode encode := by
  intro p
  apply Prod.ext
  · change encode p 0 = p.1
    rw [encode_apply]
    change p.1 * max 0 (1 - 2 * 0) + p.2 * max 0 (2 * 0 - 1) = p.1
    norm_num
  · change encode p 1 = p.2
    rw [encode_apply]
    change p.1 * max 0 (1 - 2 * 1) + p.2 * max 0 (2 * 1 - 1) = p.2
    norm_num

private lemma encode_closedEmbedding : IsClosedEmbedding encode := by
  refine ⟨decode_encode.isEmbedding decode_continuous encode_continuous, ?_⟩
  have he : range encode = {f | encode (decode f) = f} := by
    ext f
    constructor
    · rintro ⟨p, rfl⟩
      exact congrArg encode (decode_encode p)
    · intro hf
      exact ⟨decode f, hf⟩
  rw [he]
  exact isClosed_eq (encode_continuous.comp decode_continuous) continuous_id

private lemma encode_inf (p q : ℝ × ℝ) : encode (p ⊓ q) = encode p ⊓ encode q := by
  ext t
  simp only [ContinuousMap.inf_apply, encode_apply]
  change min p.1 q.1 * leftBump t + min p.2 q.2 * rightBump t =
    min (p.1 * leftBump t + p.2 * rightBump t) (q.1 * leftBump t + q.2 * rightBump t)
  rcases le_total (2 * (t : ℝ)) 1 with h | h
  · have hz : rightBump t = 0 := max_eq_left (sub_nonpos.mpr h)
    have hn : 0 ≤ leftBump t := le_max_left _ _
    simpa only [hz, mul_zero, add_zero] using min_mul_of_nonneg p.1 q.1 hn
  · have hz : leftBump t = 0 := max_eq_left (sub_nonpos.mpr h)
    have hn : 0 ≤ rightBump t := le_max_left _ _
    simpa only [hz, mul_zero, zero_add] using min_mul_of_nonneg p.2 q.2 hn

end OMA.Mo362736

open OMA.Mo362736 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362736.main) := by
  intro h
  have hclosed : IsClosed (encode '' region) := encode_closedEmbedding.isClosedMap _ region_closed
  have hconnected : IsConnected (encode '' region) :=
    region_connected.image encode encode_continuous.continuousOn
  have hinf : OMA.S_mo_362736.IsInfSemilattice (encode '' region) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨p ⊓ q, region_inf hp hq, encode_inf p q⟩
  have hp := (h _ hclosed hconnected hinf).image decode_continuous
  rw [← image_comp, decode_encode.comp_eq_id, image_id] at hp
  exact region_not_pathConnected hp
