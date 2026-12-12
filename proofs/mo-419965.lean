import OMAStatements.S_mo_419965

open Filter Topology Set OMA.S_mo_419965

noncomputable section
namespace QSeries

def c (t : ℝ) (k : ℕ) := (-1 : ℝ) ^ k * t ^ (k.choose 2) / qPochhammer t k

def u (t a x : ℝ) (k : ℕ) := c t k * a ^ k * Real.exp (-x / t ^ k)

def S (t a x : ℝ) := ∑' k, u t a x k

variable {t : ℝ} (ht : 0 < t) (h : t < 1)

lemma poch (t : ℝ) (n : ℕ) :
    qPochhammer t (n+1) = qPochhammer t n * (1 - t ^ (n+1)) :=
  Finset.prod_Icc_succ_top (by omega : 1 ≤ n+1) _

@[simp] lemma c_zero (t : ℝ) : c t 0 = 1 := by
  simp [c, qPochhammer]

include ht h

lemma rec_c (k : ℕ) :
    c t (k+1) * (1 - t ^ (k+1)) = -(c t k * t ^ k) := by
  have hp := sub_pos.mpr (pow_lt_one₀ ht.le h (Nat.succ_ne_zero k))
  unfold c
  rw [poch, Nat.choose_succ_succ, Nat.choose_one_right, pow_add t, pow_succ (-1 : ℝ) k]
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ hp.ne']
  ring

lemma summ_c : Summable (c t) := by
  refine summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num) ?_
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one ht.le h).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with k hk
  have hp := sub_pos.mpr (pow_lt_one₀ ht.le h (Nat.succ_ne_zero k))
  have he := congrArg (fun z : ℝ => ‖z‖) (rec_c ht h k)
  simp only [norm_mul, norm_neg, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (pow_nonneg ht.le k)] at he
  rw [← mul_le_mul_iff_left₀ hp, he, mul_comm (1/2 : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [pow_succ]
  nlinarith [mul_le_of_le_one_right (pow_nonneg ht.le k) h.le]

omit h in
lemma bound {a x : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (k : ℕ) :
    ‖u t a x k‖ ≤ ‖c t k‖ := by
  have he : Real.exp (-x / t ^ k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (by positivity))
  rw [u, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (pow_nonneg ha.1 k)]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg ha.1 k)) he).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ha.1 ha.2))

lemma summ {a x : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    Summable (u t a x) :=
  (summ_c ht h).norm.of_norm_bounded (bound ht ha hx)

lemma shift {a x : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    S t a x - S t (a*t) x = -a * S t (a*t) (x/t) := by
  have hat : a*t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 ht.le, mul_le_one₀ ha.2 ht.le h.le⟩
  have hs := (summ ht h ha hx).sub (summ ht h hat hx)
  unfold S
  rw [← (summ ht h ha hx).tsum_sub (summ ht h hat hx), hs.tsum_eq_zero_add,
    ← tsum_mul_left]
  have hz : u t a x 0 - u t (a*t) x 0 = 0 := by simp [u]
  rw [hz, zero_add]
  apply tsum_congr
  intro k
  unfold u
  have hd : -(x / t) / t ^ k = -x / t ^ (k+1) := by
    rw [pow_succ]
    field_simp
  rw [hd, mul_pow, mul_pow, pow_succ a]
  linear_combination a ^ k * a * Real.exp (-x / t ^ (k+1)) * rec_c ht h k

lemma derivS {x : ℝ} (hx : 0 < x) :
    HasDerivAt (S t t) (-S t 1 x) x := by
  have he : -S t 1 x = ∑' k, -u t 1 x k := by rw [S, tsum_neg]
  rw [he]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y => u t t y n)
    (g' := fun n y => -u t 1 y n) (summ_c ht h).norm isOpen_Ioi isPreconnected_Ioi
    ?_ ?_ (show x ∈ Ioi (0:ℝ) from hx) (summ ht h ⟨ht.le,h.le⟩ hx.le) hx
  · intro n y _
    have hn : t ^ n ≠ 0 := by positivity
    unfold u
    convert (((hasDerivAt_id' y).neg.div_const (t ^ n)).exp.const_mul
      (c t n * t ^ n)) using 1
    all_goals first | rfl | (simp only [one_pow, Pi.neg_apply]; field_simp)
  · intro n y hy
    rw [norm_neg]
    exact bound ht ⟨zero_le_one, le_rfl⟩ (le_of_lt hy) n

lemma diff {x : ℝ} (hx : 0 ≤ x) :
    S t 1 x = S t t x - S t t (x/t) := by
  have hh := shift ht h (a := 1) ⟨zero_le_one, le_rfl⟩ hx
  rw [one_mul, neg_one_mul] at hh
  linarith

lemma large {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    Tendsto (fun x => S t a x * Real.exp x) atTop (𝓝 1) := by
  let v (x : ℝ) (k : ℕ) := c t k * a ^ k * Real.exp ((1 - 1 / t ^ k) * x)
  have he (x : ℝ) : S t a x * Real.exp x = ∑' k, v x k := by
    rw [S, ← tsum_mul_right]
    apply tsum_congr
    intro k
    unfold u v
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  let g (k : ℕ) : ℝ := if k = 0 then 1 else 0
  have hg : (∑' k, g k) = 1 := by simp [g]
  rw [← hg]
  apply tendsto_tsum_of_dominated_convergence (summ_c ht h).norm
  · intro k
    by_cases hk : k = 0
    · simp [v, g, hk]
    have hn : 1 - 1 / t ^ k < 0 :=
      sub_neg.mpr ((one_lt_div (by positivity : 0 < t ^ k)).mpr (pow_lt_one₀ ht.le h hk))
    have hh := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)
    simpa [v, g, hk, Function.comp_def] using hh.const_mul (c t k * a ^ k)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx k
    have hn : 1 - 1 / t ^ k ≤ 0 := sub_nonpos.mpr
      ((le_div_iff₀ (by positivity : 0 < t ^ k)).mpr (by
        rw [one_mul]
        exact pow_le_one₀ ht.le h.le))
    have he' := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn hx)
    unfold v
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (pow_nonneg ha.1 k)]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg ha.1 k)) he').trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ha.1 ha.2))

lemma atInfinity : Tendsto (S t t) atTop (𝓝 0) := by
  have hh := (large ht h ⟨ht.le, h.le⟩).mul
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  simpa [Function.comp_def, mul_assoc, ← Real.exp_add] using hh

lemma posS {x : ℝ} (hx : 0 < x) : 0 < S t 1 x := by
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((large ht h (a := 1) ⟨zero_le_one, le_rfl⟩).eventually (lt_mem_nhds zero_lt_one))
  have hpos (y : ℝ) (hy : S t 1 y ≤ 0) : y ≤ b := by
    by_contra! hby
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hy (Real.exp_pos y).le)) (hb y hby.le)
  by_contra! hx'
  let F (y : ℝ) := S t t (max x y) - S t t (max x y / t)
  have hf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hp := hx.trans_le (le_max_left x y)
    have hm : ContinuousAt (fun z => max x z) y := by fun_prop
    exact ((derivS ht h hp).continuousAt.comp hm).sub
      ((derivS ht h (div_pos hp ht)).continuousAt.comp (f := fun z => max x z / t) (hm.div_const t))
  have hF (y : ℝ) (hy : x ≤ y) : F y = S t 1 y := by
    simp only [F, max_eq_right hy, diff ht h (hx.le.trans hy)]
  have hc : IsCompact (Icc x b ∩ {y | F y ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn
    ⟨x, ⟨le_rfl, hpos x hx'⟩, (hF x le_rfl).le.trans hx'⟩ continuous_id.continuousOn
  have hz0 := hx.trans_le hz.1.1
  have hzt : z < z/t := (lt_div_iff₀ ht).mpr (mul_lt_of_lt_one_right hz0 h)
  have hd (w : ℝ) (hw : z ≤ w) := derivS ht h (hz0.trans_le hw)
  obtain ⟨w, hw, hw'⟩ := exists_hasDerivAt_eq_slope (S t t) (fun y => -S t 1 y) hzt
    (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt) (fun y hy => hd y hy.1.le)
  have hzz : S t t z ≤ S t t (z/t) := by
    apply sub_nonpos.mp
    rw [← diff ht h hz0.le, ← hF z hz.1.1]
    exact hz.2
  have hw0 : S t 1 w ≤ 0 := neg_nonneg.mp
    (hw'.symm ▸ (div_nonneg (sub_nonneg.mpr hzz) (sub_nonneg.mpr hzt.le)) :
      0 ≤ -S t 1 w)
  have hxw := hz.1.1.trans hw.1.le
  exact hw.1.not_ge (hm (show w ∈ Icc x b ∩ {y | F y ≤ 0} from
    ⟨⟨hxw, hpos w hw0⟩, (hF w hxw).le.trans hw0⟩))

lemma limitS {a x : ℕ → ℝ} {a₀ x₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (ha' : ∀ n, a n ∈ Icc (0:ℝ) 1) (hx' : ∀ n, 0 ≤ x n) :
    Tendsto (fun n => S t (a n) (x n)) atTop (𝓝 (S t a₀ x₀)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun n k => u t (a n) (x n) k)
    (g := u t a₀ x₀) (summ_c ht h).norm ?_
    (Eventually.of_forall fun n => bound ht (ha' n) (hx' n))
  intro k
  exact ((ha.pow k).const_mul _).mul ((hx.neg.div_const _).rexp)

lemma poch_limit :
    Tendsto (qPochhammer t) atTop (𝓝 (qPochhammerInf t)) ∧ 0 < qPochhammerInf t := by
  have hs : Summable (fun n : ℕ => -(t ^ (n+1))) := by
    simpa only [pow_succ] using ((summable_geometric_of_lt_one ht.le h).mul_right t).neg
  have hp (n : ℕ) : 0 < 1 + -(t ^ (n+1)) := by
    rw [← sub_eq_add_neg]
    exact sub_pos.mpr (pow_lt_one₀ ht.le h n.succ_ne_zero)
  have he (n : ℕ) : qPochhammer t n = ∏ i ∈ Finset.range n, (1 + -(t ^ (i+1))) := by
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih => rw [poch, ih, Finset.prod_range_succ, sub_eq_add_neg]
  have hl : Tendsto (qPochhammer t) atTop (𝓝 (qPochhammerInf t)) := by
    rw [funext he, qPochhammerInf]
    simpa only [sub_eq_add_neg] using
      (multipliable_one_add_of_summable (f := fun n : ℕ => -(t ^ (n+1))) hs.norm).hasProd.tendsto_prod_nat
  refine ⟨hl, lt_of_le_of_ne (ge_of_tendsto' hl ?_) ?_⟩
  · intro n
    rw [he]
    exact (Finset.prod_pos fun i _ => hp i).le
  · symm
    simpa only [qPochhammerInf, sub_eq_add_neg] using
      tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(t ^ (n+1)))
        (fun n => (hp n).ne') hs.norm

lemma initial : S t t 0 = qPochhammerInf t := by
  have hi (n : ℕ) : qPochhammer t n * S t (t ^ (n+1)) 0 = S t t 0 := by
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      have hh := shift ht h (a := t ^ (n+1)) (x := 0)
        ⟨by positivity, pow_le_one₀ ht.le h.le⟩ le_rfl
      rw [zero_div, ← pow_succ] at hh
      rw [poch, ← ih]
      linear_combination -qPochhammer t n * hh
  have hz : S t 0 0 = 1 := by
    rw [S, tsum_eq_single 0]
    · simp [u]
    · intro k hk
      simp [u, zero_pow hk]
  have hl := limitS ht h ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le h).comp
    (tendsto_add_atTop_nat 1)) (tendsto_const_nhds (x := (0:ℝ)))
    (fun n => ⟨pow_nonneg ht.le _, pow_le_one₀ ht.le h.le⟩) (fun n => le_rfl)
  rw [hz] at hl
  have hh := (poch_limit ht h).1.mul hl
  simp only [Function.comp_apply, hi, mul_one] at hh
  exact tendsto_nhds_unique tendsto_const_nhds hh

lemma total : HasSum (fun d : ℤ => S t 1 (t ^ d)) (qPochhammerInf t) := by
  let H (d : ℤ) := S t t (t ^ d)
  have he (d : ℤ) : S t 1 (t ^ d) = H d - H (d-1) := by
    unfold H
    rw [diff ht h (by positivity), zpow_sub₀ ht.ne', zpow_one]
  have hp (d : ℤ) : 0 ≤ S t 1 (t ^ d) := (posS ht h (by positivity)).le
  have ha : HasSum (fun n : ℕ => S t 1 (t ^ (n : ℤ))) (qPochhammerInf t - H (-1)) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => hp n) _).mpr
    have hl : Tendsto (fun n : ℕ => t ^ ((n : ℤ)-1)) atTop (𝓝 0) := by
      simpa only [zpow_sub₀ ht.ne', zpow_one, zpow_natCast, zero_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le h).div_const t
    have hu := limitS ht h (tendsto_const_nhds (x := t)) hl (fun _ => ⟨ht.le,h.le⟩)
      (fun _ => by positivity)
    rw [initial ht h] at hu
    refine (hu.sub_const (H (-1))).congr' (Eventually.of_forall fun n => ?_)
    change H ((n : ℤ)-1) - H (-1) = _
    simpa only [he, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_sub, add_sub_cancel_right] using
      (Finset.sum_range_sub (fun k : ℕ => H ((k : ℤ)-1)) n).symm
  have hb : HasSum (fun n : ℕ => S t 1 (t ^ (-((n : ℤ)+1)))) (H (-1) - 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => hp _) _).mpr
    have hl : Tendsto (fun n : ℕ => t ^ (-((n : ℤ)+1))) atTop atTop := by
      have hi := tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ ht |>.mpr h)
      simpa [Function.comp_def, zpow_neg, zpow_add₀ ht.ne', pow_succ] using
        hi.comp (tendsto_add_atTop_nat 1)
    refine (tendsto_const_nhds.sub ((atInfinity ht h).comp hl)).congr'
      (Eventually.of_forall fun n => ?_)
    change H (-1) - H (-((n : ℤ)+1)) = _
    have hi (k : ℕ) : S t 1 (t ^ (-((k : ℤ)+1))) =
        H (-((k : ℤ)+1)) - H (-(((k+1 : ℕ) : ℤ)+1)) := by
      rw [he]
      congr 2
    simpa only [hi, Nat.cast_zero, zero_add] using
      (Finset.sum_range_sub' (fun k : ℕ => H (-((k : ℤ)+1))) n).symm
  have hs := HasSum.of_nat_of_neg_add_one (f := fun d : ℤ => S t 1 (t ^ d)) ha hb
  simpa using hs

omit h in
lemma terms (d : ℤ) : term t d = u t 1 (t ^ d) := by
  funext k
  simp [term, u, c, zpow_sub₀ ht.ne', neg_div]

end QSeries

open QSeries

theorem OMA.solution : type_of% @OMA.S_mo_419965.main := by
  intro t ht h
  have hp := (poch_limit ht h).2
  have hf (d : ℤ) : f t d = 1 / qPochhammerInf t * S t 1 (t ^ d) := by
    rw [f, terms ht, S]
  refine ⟨fun d => ?_, fun d => ?_, ?_⟩
  · rw [terms ht]
    exact summ ht h ⟨zero_le_one, le_rfl⟩ (by positivity)
  · rw [hf]
    exact mul_pos (by positivity) (posS ht h (by positivity))
  · rw [funext hf]
    simpa only [div_mul_cancel₀ _ hp.ne'] using (total ht h).mul_left (1 / qPochhammerInf t)
