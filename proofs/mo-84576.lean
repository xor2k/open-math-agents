import OMAStatements.S_mo_84576
import Mathlib

open OMA.S_mo_84576 Filter Topology

namespace OMA_Helpers

lemma den_ne (x : Discs) (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 - (starRingEnd ℂ) x.1.2 * z ≠ 0 := by
  intro h
  have h1 : (starRingEnd ℂ) x.1.2 * z = 1 := (sub_eq_zero.mp h).symm
  have h2 := congrArg norm h1
  rw [norm_mul, RCLike.norm_conj, norm_one] at h2
  nlinarith [x.2.2, norm_nonneg x.1.2, norm_nonneg z]

lemma disc_norm (x : Discs) (z : ℂ) (hz : ‖z‖ = 1) : ‖disc x z‖ = 1 := by
  have hd := den_ne x z hz.le
  have h1 : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj', hz]; norm_num
  have h2 : 1 - (starRingEnd ℂ) x.1.2 * z = z * (starRingEnd ℂ) (z - x.1.2) := by
    rw [map_sub, mul_sub, h1]; ring
  have h3 : ‖1 - (starRingEnd ℂ) x.1.2 * z‖ = ‖z - x.1.2‖ := by
    rw [h2, norm_mul, RCLike.norm_conj, hz, one_mul]
  have h4 := norm_ne_zero_iff.mpr hd
  unfold disc
  rw [norm_div, norm_mul, x.2.1, one_mul, ← h3, div_self h4]

lemma disc_zero (x : Discs) : disc x 0 = -(x.1.1 * x.1.2) := by
  simp [disc]

lemma key (x : Discs) :
    ‖(disc x 1 - disc x 0) * (disc x (-1) - disc x 0)‖ ≤ 1 - ‖x.1.2‖ ^ 2 := by
  have h1 := den_ne x 1 (by simp)
  have h2 := den_ne x (-1) (by simp)
  have ha := x.2.2
  have hl := x.2.1
  rw [disc_zero]
  unfold disc
  generalize x.1.1 = l at *
  generalize x.1.2 = a at *
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have e : (l * (1 - a) / (1 - (starRingEnd ℂ) a * 1) - -(l * a)) *
      (l * (-1 - a) / (1 - (starRingEnd ℂ) a * (-1)) - -(l * a)) =
      -(l ^ 2 * (1 - a * (starRingEnd ℂ) a) ^ 2 /
        ((1 - (starRingEnd ℂ) a * 1) * (1 - (starRingEnd ℂ) a * (-1)))) := by
    generalize (starRingEnd ℂ) a = b at *
    have e1 : 1 - b * 1 = 1 - b := by ring
    have e2 : 1 - b * (-1) = 1 + b := by ring
    rw [e1] at h1 ⊢
    rw [e2] at h2 ⊢
    field_simp
    ring
  have hn : ‖1 - a * (starRingEnd ℂ) a‖ = 1 - ‖a‖ ^ 2 := by
    rw [Complex.mul_conj']
    have : (1 - (‖a‖ : ℂ) ^ 2) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hd : 1 - ‖a‖ ^ 2 ≤ ‖(1 - (starRingEnd ℂ) a * 1) * (1 - (starRingEnd ℂ) a * (-1))‖ := by
    have : (1 - (starRingEnd ℂ) a * 1) * (1 - (starRingEnd ℂ) a * (-1))
        = 1 - ((starRingEnd ℂ) a) ^ 2 := by ring
    rw [this]
    have h := norm_sub_norm_le (1 : ℂ) (((starRingEnd ℂ) a) ^ 2)
    rwa [norm_one, norm_pow, RCLike.norm_conj] at h
  rw [e, norm_neg, norm_div, norm_mul, norm_pow, norm_pow, hn, hl,
    div_le_iff₀ (hpos.trans_le hd)]
  nlinarith

lemma compK (r : ℝ) (hr : r < 1) : IsCompact {x : Discs | ‖x.1.2‖ ≤ r} := by
  rw [Subtype.isCompact_iff]
  have : (Subtype.val '' {x : Discs | ‖x.1.2‖ ≤ r}) =
      Metric.sphere (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) r := by
    ext p
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_prod, mem_sphere_zero_iff_norm,
      mem_closedBall_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2.1, hx⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨p, h1, h2.trans_lt hr⟩, h2, rfl⟩
  rw [this]
  exact (isCompact_sphere _ _).prod (isCompact_closedBall _ _)

lemma mem_of_closed {Y : Type} [TopologicalSpace Y] {f : Discs → Y} {w : Y}
    (hw : w ∈ limitSet f) (r : ℝ) (hr : r < 1) (S : Set Y) (hS : IsClosed S)
    (h : ∀ x : Discs, r < ‖x.1.2‖ → f x ∈ S) : w ∈ S := by
  have h1 := Set.mem_iInter₂.mp hw _ (compK r hr)
  refine closure_minimal ?_ hS h1
  rintro _ ⟨x, hx, rfl⟩
  exact h x (not_le.mp hx)

lemma mem_limit {Y : Type} [TopologicalSpace Y] {f : Discs → Y} {w : Y} (x : ℕ → Discs)
    (h1 : Tendsto (fun n => ‖(x n).1.2‖) atTop (𝓝 1))
    (h2 : Tendsto (fun n => f (x n)) atTop (𝓝 w)) : w ∈ limitSet f := by
  refine Set.mem_iInter₂.mpr fun K hK => ?_
  have hc : Continuous fun y : Discs => ‖y.1.2‖ := by fun_prop
  have hev : ∀ᶠ n in atTop, x n ∉ K := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨m, _, hm⟩ := hK.exists_isMaxOn hne hc.continuousOn
      filter_upwards [h1.eventually (lt_mem_nhds m.2.2)] with n hn hk
      exact absurd (hm hk) (not_le.mpr hn)
  exact mem_closure_of_tendsto h2 (hev.mono fun n hn => ⟨x n, hn, rfl⟩)

lemma seq : ∃ t : ℕ → ℝ, (∀ n, 0 < t n ∧ t n < 1) ∧ Tendsto t atTop (𝓝 0) := by
  refine ⟨fun n => 1 / ((n + 1 : ℕ) + 1 : ℝ), fun n => ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_one (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

lemma lim_disc (l a0 z : ℂ) (a : ℕ → ℂ) (ha : Tendsto a atTop (𝓝 a0))
    (h : 1 - (starRingEnd ℂ) a0 * z ≠ 0) :
    Tendsto (fun n => l * (z - a n) / (1 - (starRingEnd ℂ) (a n) * z)) atTop
      (𝓝 (l * (z - a0) / (1 - (starRingEnd ℂ) a0 * z))) := by
  have hc : Tendsto (fun n => (starRingEnd ℂ) (a n)) atTop (𝓝 ((starRingEnd ℂ) a0)) :=
    (Complex.continuous_conj.tendsto a0).comp ha
  exact ((ha.const_sub z).const_mul l).div ((hc.mul_const z).const_sub 1) h

lemma path_norm (v : ℂ) (hv : ‖v‖ = 1) (hv1 : v ≠ -1) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ‖1 - (t : ℂ) * (1 + v)‖ < 1 := by
  have e : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv]; norm_num
  have hre : 0 < 1 + v.re := by
    by_contra hcon
    have h2 : v.re = -1 := by nlinarith [mul_self_nonneg v.im]
    have h3 : v.im = 0 := by
      rw [h2] at e
      exact mul_self_eq_zero.mp (by linarith)
    exact hv1 (Complex.ext (by simp [h2]) (by simp [h3]))
  have h2 : ‖1 - (t : ℂ) * (1 + v)‖ ^ 2 = 1 - 2 * (t * (1 - t) * (1 + v.re)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    linear_combination t ^ 2 * e
  have h3 : 0 < t * (1 - t) * (1 + v.re) := mul_pos (mul_pos h0 (by linarith)) hre
  nlinarith [norm_nonneg (1 - (t : ℂ) * (1 + v))]

lemma quot (v : ℂ) (hv : ‖v‖ = 1) (hv1 : v ≠ -1) (t : ℝ) (h0 : 0 < t) :
    ((t : ℂ) * (1 + v)) / ((t : ℂ) * (1 + (starRingEnd ℂ) v)) = v := by
  have h1 : v * (starRingEnd ℂ) v = 1 := by
    rw [Complex.mul_conj', hv]; norm_num
  have h2 : 1 + (starRingEnd ℂ) v ≠ 0 := by
    intro h
    apply hv1
    have := congrArg (starRingEnd ℂ) h
    simp at this
    linear_combination this
  have h3 : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [div_eq_iff (mul_ne_zero h3 h2)]
  linear_combination (-(t : ℂ)) * h1

lemma diag (c : ℂ) (hc : ‖c‖ = 1) : (c, c, c) ∈ limitSet ev := by
  obtain ⟨t, ht, ht0⟩ := seq
  have hn : ∀ n, ‖((1 - t n : ℝ) : ℂ) * Complex.I‖ = 1 - t n := fun n => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(ht n).2])]
  have hl : Tendsto (fun n => ((1 - t n : ℝ) : ℂ) * Complex.I) atTop (𝓝 Complex.I) := by
    have h1 : Tendsto (fun n => 1 - t n) atTop (𝓝 1) := by simpa using ht0.const_sub 1
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const Complex.I
  have d1 : (1 : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have d2 : (1 : ℂ) - Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  refine mem_limit (fun n => ⟨(c * Complex.I, ((1 - t n : ℝ) : ℂ) * Complex.I),
    by simp [hc], by rw [hn]; linarith [(ht n).1]⟩) ?_ ?_
  · simpa using hl.norm
  · have a1 := lim_disc (c * Complex.I) Complex.I 1 _ hl (by simpa using d1)
    have a2 := lim_disc (c * Complex.I) Complex.I (-1) _ hl
      (by simpa [sub_eq_add_neg] using d2)
    have a3 := lim_disc (c * Complex.I) Complex.I 0 _ hl (by simp)
    have e1 : c * Complex.I * (1 - Complex.I) / (1 - (starRingEnd ℂ) Complex.I * 1) = c := by
      rw [Complex.conj_I, div_eq_iff (by simpa using d1)]
      linear_combination (-c) * Complex.I_mul_I
    have e2 : c * Complex.I * (-1 - Complex.I) / (1 - (starRingEnd ℂ) Complex.I * (-1)) = c := by
      rw [Complex.conj_I, div_eq_iff (by simpa [sub_eq_add_neg] using d2)]
      linear_combination (-c) * Complex.I_mul_I
    have e3 : c * Complex.I * (0 - Complex.I) / (1 - (starRingEnd ℂ) Complex.I * 0) = c := by
      rw [mul_zero, sub_zero, div_one]
      linear_combination (-c) * Complex.I_mul_I
    rw [e1] at a1
    rw [e2] at a2
    rw [e3] at a3
    exact a1.prodMk_nhds (a2.prodMk_nhds a3)

lemma torus (b c : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    (b, c, c) ∈ limitSet ev ∧ (c, b, c) ∈ limitSet ev := by
  by_cases hbc : b = c
  · subst hbc
    exact ⟨diag b hb, diag b hb⟩
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  obtain ⟨v, hv⟩ : ∃ v, v = -b / c := ⟨_, rfl⟩
  have hvn : ‖v‖ = 1 := by rw [hv, norm_div, norm_neg, hb, hc, div_one]
  have hcv : -c * v = b := by rw [hv]; field_simp
  have hv1 : v ≠ -1 := by
    intro h
    rw [h] at hcv
    exact hbc (by rw [← hcv]; ring)
  obtain ⟨t, ht, ht0⟩ := seq
  have hl : Tendsto (fun n => 1 - (t n : ℂ) * (1 + v)) atTop (𝓝 1) := by
    have := (((Complex.continuous_ofReal.tendsto 0).comp ht0).mul_const (1 + v)).const_sub 1
    simpa using this
  constructor
  · refine mem_limit (fun n => ⟨(-c, 1 - (t n : ℂ) * (1 + v)), by simp [hc],
      path_norm v hvn hv1 _ (ht n).1 (ht n).2⟩) ?_ ?_
    · simpa using hl.norm
    · have a2 := lim_disc (-c) 1 (-1) _ hl (by norm_num)
      have a3 := lim_disc (-c) 1 0 _ hl (by simp)
      have e2 : -c * (-1 - 1) / (1 - (starRingEnd ℂ) 1 * (-1)) = c := by
        rw [map_one]; ring
      have e3 : -c * (0 - 1) / (1 - (starRingEnd ℂ) 1 * 0) = c := by
        rw [map_one]; ring
      rw [e2] at a2
      rw [e3] at a3
      refine Tendsto.prodMk_nhds ?_ (a2.prodMk_nhds a3)
      refine tendsto_const_nhds.congr fun n => ?_
      have q := quot v hvn hv1 _ (ht n).1
      simp only [disc, map_sub, map_mul, map_add, map_one, Complex.conj_ofReal, mul_one,
        sub_sub_cancel]
      rw [mul_div_assoc, q, hcv]
  · have hl' := hl.neg
    refine mem_limit (fun n => ⟨(c, -(1 - (t n : ℂ) * (1 + v))), by simp [hc],
      by rw [norm_neg]; exact path_norm v hvn hv1 _ (ht n).1 (ht n).2⟩) ?_ ?_
    · simpa using hl'.norm
    · have a2 := lim_disc c (-1) 1 _ hl' (by norm_num)
      have a3 := lim_disc c (-1) 0 _ hl' (by simp)
      have e2 : c * (1 - -1) / (1 - (starRingEnd ℂ) (-1) * 1) = c := by
        rw [map_neg, map_one]; ring
      have e3 : c * (0 - -1) / (1 - (starRingEnd ℂ) (-1) * 0) = c := by
        rw [map_neg, map_one]; ring
      rw [e2] at a2
      rw [e3] at a3
      refine a2.prodMk_nhds (Tendsto.prodMk_nhds ?_ a3)
      refine tendsto_const_nhds.congr fun n => ?_
      have q := quot v hvn hv1 _ (ht n).1
      simp only [disc, map_neg, map_sub, map_mul, map_add, map_one, Complex.conj_ofReal]
      have e4 : (-1 - -(1 - (t n : ℂ) * (1 + v))) = -((t n : ℂ) * (1 + v)) := by ring
      have e5 : (1 - -(1 - (t n : ℂ) * (1 + (starRingEnd ℂ) v)) * -1)
        = (t n : ℂ) * (1 + (starRingEnd ℂ) v) := by ring
      rw [e4, e5, mul_neg, neg_div, mul_div_assoc, q, ← hcv]
      ring

lemma ev_closed (e : ℝ) :
    IsClosed {w : ℂ × ℂ × ℂ | ‖w.1‖ = 1 ∧ ‖w.2.1‖ = 1 ∧
      ‖(w.1 - w.2.2) * (w.2.1 - w.2.2)‖ ≤ e} := by
  simp only [Set.setOf_and]
  refine IsClosed.inter (isClosed_eq ?_ ?_)
    (IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_le ?_ ?_)) <;> fun_prop

lemma ann_closed (r : ℝ) : IsClosed {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ 1} := by
  simp only [Set.setOf_and]
  refine IsClosed.inter (isClosed_le ?_ ?_) (isClosed_le ?_ ?_) <;> fun_prop

lemma limit_ev :
    limitSet ev = {w | ‖w.1‖ = 1 ∧ ‖w.2.1‖ = 1 ∧ (w.2.2 = w.1 ∨ w.2.2 = w.2.1)} := by
  ext w
  constructor
  · intro hw
    have H : ∀ r : ℝ, 0 ≤ r → r < 1 → ‖w.1‖ = 1 ∧ ‖w.2.1‖ = 1 ∧
        ‖(w.1 - w.2.2) * (w.2.1 - w.2.2)‖ ≤ 1 - r ^ 2 := fun r h0 hr =>
      mem_of_closed hw r hr _ (ev_closed (1 - r ^ 2)) fun x hx =>
        ⟨disc_norm x 1 (by simp), disc_norm x (-1) (by simp),
          (key x).trans (by nlinarith)⟩
    refine ⟨(H 0 le_rfl one_pos).1, (H 0 le_rfl one_pos).2.1, ?_⟩
    have hz : ‖(w.1 - w.2.2) * (w.2.1 - w.2.2)‖ ≤ 0 := by
      obtain ⟨t, ht, ht0⟩ := seq
      have h1 : Tendsto (fun n => 1 - (1 - t n) ^ 2) atTop (𝓝 0) := by
        simpa using ((ht0.const_sub 1).pow 2).const_sub 1
      exact ge_of_tendsto' h1 fun n =>
        (H (1 - t n) (by linarith [(ht n).2]) (by linarith [(ht n).1])).2.2
    rcases mul_eq_zero.mp (norm_le_zero_iff.mp hz) with h | h
    · exact Or.inl (sub_eq_zero.mp h).symm
    · exact Or.inr (sub_eq_zero.mp h).symm
  · obtain ⟨p, q, r⟩ := w
    rintro ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    rcases h3 with rfl | rfl
    · exact (torus q r h2 h1).2
    · exact (torus p r h1 h2).1

lemma limit_zero : limitSet (fun x : Discs => disc x 0) = Metric.sphere (0 : ℂ) 1 := by
  have hn : ∀ x : Discs, ‖disc x 0‖ = ‖x.1.2‖ := fun x => by
    rw [disc_zero, norm_neg, norm_mul, x.2.1, one_mul]
  obtain ⟨t, ht, ht0⟩ := seq
  have h1 : Tendsto (fun n => 1 - t n) atTop (𝓝 1) := by simpa using ht0.const_sub 1
  ext w
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro hw
    have H : ∀ r : ℝ, r < 1 → r ≤ ‖w‖ ∧ ‖w‖ ≤ 1 := fun r hr =>
      mem_of_closed hw r hr _ (ann_closed r)
        fun x hx => ⟨by rw [hn]; exact hx.le, by rw [hn]; exact x.2.2.le⟩
    exact le_antisymm (H 0 one_pos).2 (le_of_forall_lt fun r hr => by
      obtain ⟨s, hs, hs1⟩ := exists_between hr
      exact hs.trans_le (H s hs1).1)
  · intro hw
    have hnn : ∀ n, ‖((1 - t n : ℝ) : ℂ)‖ = 1 - t n := fun n => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht n).2])]
    refine mem_limit (fun n => ⟨(-w, ((1 - t n : ℝ) : ℂ)), by simp [hw],
      by rw [hnn]; linarith [(ht n).1]⟩) ?_ ?_
    · exact h1.congr fun n => (hnn n).symm
    · simp only [disc_zero]
      have := ((Complex.continuous_ofReal.tendsto 1).comp h1).const_mul w
      simpa using this

lemma not_cover (g : ℕ → ℝ → ℂ × ℂ × ℂ) (hg : ∀ i, ContDiff ℝ 1 (g i)) :
    ¬ limitSet ev ⊆ ⋃ i, Set.range (g i) := by
  intro hsub
  rw [limit_ev] at hsub
  let h : ℕ → ℝ → ℝ × ℝ := fun i s => ((g i s).1.re, (g i s).2.2.re)
  have hh : ∀ i, ContDiff ℝ 1 (h i) := fun i =>
    (Complex.reCLM.contDiff.comp (contDiff_fst.comp (hg i))).prodMk
      (Complex.reCLM.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp (hg i))))
  have hU : Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 ⊆ ⋃ i, Set.range (h i) := by
    have hre : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∃ b : ℂ, ‖b‖ = 1 ∧ b.re = x := fun x hx =>
      ⟨Complex.exp (Real.arccos x * Complex.I), Complex.norm_exp_ofReal_mul_I _, by
        rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hx.1.le hx.2.le]⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨b, hb, hbx⟩ := hre x hx
    obtain ⟨c, hc, hcy⟩ := hre y hy
    have hm := @hsub (b, c, c) ⟨hb, hc, Or.inr rfl⟩
    obtain ⟨i, s, hs⟩ := Set.mem_iUnion.mp hm
    refine Set.mem_iUnion.mpr ⟨i, s, ?_⟩
    simp only [h, hs]
    exact Prod.ext hbx hcy
  have h1 : dimH (⋃ i, Set.range (h i)) ≤ 1 := by
    rw [dimH_iUnion]
    exact iSup_le fun i => by simpa using (hh i).dimH_range_le
  have h2 : dimH (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1) = 2 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [(isOpen_Ioo.prod isOpen_Ioo).interior_eq]
      exact ⟨(0, 0), by simp⟩
  have h3 := (dimH_mono hU).trans h1
  rw [h2] at h3
  exact absurd h3 (by norm_num)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_84576.main := by
  refine ⟨fun x => ⟨?_, disc_norm x⟩, limit_ev, not_cover, limit_zero,
    fun t => Complex.exp (t * Complex.I), ?_, ?_⟩
  · intro z hz
    have hd := den_ne x z (mem_closedBall_zero_iff.mp hz)
    unfold disc
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact hd))
  · exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  · ext z
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_one_iff]
    rfl
