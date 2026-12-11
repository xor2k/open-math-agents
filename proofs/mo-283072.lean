import OMAStatements.S_mo_283072

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Set
open scoped BigOperators NNReal
open OMA.S_mo_283072

namespace OMA.Mo283072Proof

variable {X : Type} {linear : Bool}

private theorem curve_ext {p q : Curve X} (ht : p.time = q.time) (hp : p.path = q.path) :
    p = q := by
  cases p
  cases q
  simp_all

variable [Fintype X] in
private theorem empty_admissible : Admissible linear (Curve.empty X) := by
  refine ⟨continuous_zero, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => le_rfl, ∅, ?_, ?_⟩
  · intro t ht
    have := ht.1
    have : t < 0 := ht.2
    linarith
  · intro _ a b ha hab hb
    have : b ≤ 0 := hb
    linarith

private theorem join_left (p q : Curve X) {t : ℝ} (h : t ≤ p.time) :
    (p.join q).path t = p.path t := if_pos h

private theorem join_right (p q : Curve X) (hq : q.path 0 = 0) {t : ℝ} (h : (p.time : ℝ) ≤ t) :
    (p.join q).path t = p.path p.time + q.path (t - p.time) := by
  rcases h.eq_or_lt with rfl | ht
  · simp [Curve.join, hq]
  · exact if_neg ht.not_ge

variable [Fintype X]

private theorem join_admissible {p q : Curve X}
    (hp : Admissible linear p) (hq : Admissible linear q) :
    Admissible linear (p.join q) := by
  classical
  rcases hp with ⟨hpc, hp0, hp1, hpn, P, hpd, hpl⟩
  rcases hq with ⟨hqc, hq0, hq1, hqn, Q, hqd, hql⟩
  have qzero := hq0 0 le_rfl
  have hj : (p.join q).path = fun t =>
      p.path (min t (p.time : ℝ)) + q.path (max 0 (t - p.time)) := by
    funext t
    rcases le_total t (p.time : ℝ) with h | h
    · rw [join_left _ _ h, min_eq_left h, max_eq_left (sub_nonpos.mpr h), qzero, add_zero]
    · rw [join_right _ _ qzero h, min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  have he : ((p.join q).time : ℝ) = (p.time : ℝ) + q.time := rfl
  have hz : (p.time : ℝ) ≤ (p.join q).time := by rw [he]; linarith [q.time.coe_nonneg]
  have hend : ((p.join q).time : ℝ) - p.time = q.time := by rw [he]; ring
  refine ⟨?_, ?_, ?_, ?_, insert (p.time : ℝ) (P ∪ Q.image (· + (p.time : ℝ))), ?_, ?_⟩
  · rw [hj]
    exact (hpc.comp (continuous_id.min continuous_const)).add
      (hqc.comp (continuous_const.max (continuous_id.sub continuous_const)))
  · intro t ht
    rw [join_left _ _ (ht.trans p.time.coe_nonneg), hp0 t ht]
  · intro t ht
    rw [join_right _ _ qzero (hz.trans ht), join_right _ _ qzero hz, hend]
    rw [hq1 _ (by rw [he] at ht; linarith)]
  · intro t x
    rcases le_total t (p.time : ℝ) with h | h
    · rw [join_left _ _ h]
      exact hpn t x
    · rw [join_right _ _ qzero h]
      exact add_nonneg (hpn _ _) (hqn _ _)
  · intro t ht hn
    have ht' : t < (p.time : ℝ) + q.time := he ▸ ht.2
    have hne : t ≠ (p.time : ℝ) := fun h => hn (by simp [h])
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨v, hv, hd⟩ := hpd t ⟨ht.1, h⟩ (fun hm => hn (by simp [hm]))
      refine ⟨v, hv, hd.congr_of_eventuallyEq ?_⟩
      filter_upwards [eventually_lt_nhds h] with u hu
      exact join_left _ _ hu.le
    · have hnot : t - p.time ∉ Q := by
        intro hm
        apply hn
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨_, hm, sub_add_cancel _ _⟩))
      obtain ⟨v, hv, hd⟩ := hqd (t - p.time) ⟨sub_pos.mpr h, by linarith⟩ hnot
      have hd' : HasDerivAt (fun u : ℝ => p.path p.time + q.path (u - p.time)) v t := by
        have hs : HasDerivAt (fun u : ℝ => u - (p.time : ℝ)) 1 t :=
          (hasDerivAt_id t).sub_const _
        have hc := hd.scomp t hs
        simpa [Function.comp_def] using hc.const_add (p.path p.time)
      refine ⟨v, hv, hd'.congr_of_eventuallyEq ?_⟩
      filter_upwards [eventually_gt_nhds h] with u hu
      exact join_right _ _ qzero hu.le
  · intro hl a b ha hab hb hc
    by_cases h : b ≤ (p.time : ℝ)
    · obtain ⟨v, hv⟩ := hpl hl a b ha hab h (fun c hm => hc c (by simp [hm]))
      refine ⟨v, fun t ht => ?_⟩
      rw [join_left _ _ (ht.2.trans h), join_left _ _ (hab.le.trans h), hv t ht]
    · have hap : (p.time : ℝ) ≤ a := by
        by_contra! hpa
        exact hc _ (Finset.mem_insert_self _ _) ⟨hpa, lt_of_not_ge h⟩
      rw [he] at hb
      have hQ : ∀ c ∈ Q, c ∉ Ioo (a - p.time) (b - p.time) := by
        intro c hm hc'
        exact hc (c + p.time) (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hm))) ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
      obtain ⟨v, hv⟩ := hql hl _ _ (sub_nonneg.mpr hap) (sub_lt_sub_right hab _)
        (by linarith) hQ
      refine ⟨v, fun t ht => ?_⟩
      rw [join_right _ _ qzero (hap.trans ht.1), join_right _ _ qzero hap,
        hv _ ⟨sub_le_sub_right ht.1 _, sub_le_sub_right ht.2 _⟩, sub_sub_sub_cancel_right,
        add_assoc]

noncomputable local instance wordMonoid : Monoid (Word X linear) where
  mul p q := ⟨p.val.join q.val, join_admissible p.prop q.prop⟩
  one := ⟨Curve.empty X, empty_admissible⟩
  one_mul p := by
    apply Subtype.ext
    apply curve_ext (zero_add _)
    funext t
    change ((Curve.empty X).join p.val).path t = p.val.path t
    rcases le_total t 0 with h | h
    · rw [join_left (Curve.empty X) _ h, p.prop.2.1 t h]
      rfl
    · rw [join_right (Curve.empty X) _ (p.prop.2.1 0 le_rfl) h]
      simp [Curve.empty]
  mul_one p := by
    apply Subtype.ext
    apply curve_ext (add_zero _)
    funext t
    change (p.val.join (Curve.empty X)).path t = p.val.path t
    rcases le_total t (p.val.time : ℝ) with h | h
    · exact join_left _ _ h
    · rw [join_right _ _ (rfl : (Curve.empty X).path 0 = 0) h, p.prop.2.2.1 t h]
      exact add_zero _
  mul_assoc p q r := by
    apply Subtype.ext
    apply curve_ext (add_assoc _ _ _)
    funext t
    change ((p.val.join q.val).join r.val).path t = (p.val.join (q.val.join r.val)).path t
    have hq := q.prop.2.1 0 le_rfl
    have hr := r.prop.2.1 0 le_rfl
    have hqr : (q.val.join r.val).path 0 = 0 :=
      (join_left _ _ q.val.time.coe_nonneg).trans hq
    have he : ((p.val.join q.val).time : ℝ) = (p.val.time : ℝ) + q.val.time := rfl
    have hz : (p.val.time : ℝ) ≤ (p.val.join q.val).time := by
      rw [he]
      linarith [q.val.time.coe_nonneg]
    by_cases hp : t ≤ (p.val.time : ℝ)
    · rw [join_left _ _ (hp.trans hz), join_left _ _ hp, join_left _ _ hp]
    · have hpl := (lt_of_not_ge hp).le
      by_cases ht : t ≤ ((p.val.join q.val).time : ℝ)
      · rw [join_left _ _ ht, join_right _ _ hq hpl, join_right _ _ hqr hpl,
          join_left _ _ (show t - (p.val.time : ℝ) ≤ q.val.time by rw [he] at ht; linarith)]
      · have htl := (lt_of_not_ge ht).le
        rw [join_right _ _ hr htl, join_right _ _ hq hz, join_right _ _ hqr hpl,
          join_right _ _ hr (show (q.val.time : ℝ) ≤ t - p.val.time by rw [he] at htl; linarith),
          he, add_sub_cancel_left, sub_sub, add_assoc]

private theorem word_eq_iff (p q : Word X linear) :
    p = q ↔ p.val.time = q.val.time ∧
      ∀ t ∈ Icc 0 (p.val.time : ℝ), p.val.path t = q.val.path t := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨ht, hp⟩
    apply Subtype.ext
    apply curve_ext ht
    funext t
    rcases le_total t 0 with h | h
    · rw [p.prop.2.1 t h, q.prop.2.1 t h]
    · rcases le_total t (p.val.time : ℝ) with h' | h'
      · exact hp t ⟨h, h'⟩
      · have hq : (q.val.time : ℝ) ≤ t := ht ▸ h'
        rw [p.prop.2.2.1 t h', q.prop.2.2.1 t hq, ← ht]
        exact hp _ ⟨p.val.time.coe_nonneg, le_rfl⟩

private theorem word_cancel (p q r : Word X linear) (h : p * q = p * r) : q = r := by
  rw [word_eq_iff]
  refine ⟨?_, fun t ht => ?_⟩
  · have hh := congrArg (fun w : Word X linear => w.val.time) h
    exact add_left_cancel hh
  · have hh := congrArg (fun w : Word X linear => w.val.path (p.val.time + t)) h
    change (p.val.join q.val).path _ = (p.val.join r.val).path _ at hh
    have hle : (p.val.time : ℝ) ≤ (p.val.time : ℝ) + t := by linarith [ht.1]
    rw [join_right _ _ (q.prop.2.1 0 le_rfl) hle, join_right _ _ (r.prop.2.1 0 le_rfl) hle,
      add_sub_cancel_left] at hh
    exact add_left_cancel hh

private theorem good_restrict {f : ℝ → Space X} {a b c d : ℝ}
    (h : GoodOn linear f a b) (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d) :
    GoodOn linear f c d := by
  refine ⟨fun t ht => h.1 t ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩, ?_⟩
  intro hl
  obtain ⟨v, hv⟩ := h.2 hl
  refine ⟨v, fun t ht => ?_⟩
  have hc : c ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
  have ht' : t ∈ Icc a b := ⟨hac.trans ht.1, ht.2.trans hdb⟩
  rw [hv t ht', hv c hc, add_assoc, ← add_smul]
  congr 2
  ring

omit [Fintype X] in
private theorem slice_at (f : ℝ → Space X) {a b : ℝ} (hab : a ≤ b) {t : ℝ}
    (ht : t ∈ Icc 0 (b - a)) :
    (slice f a b hab).path t = f (a + t) - f a := by
  have hlo : a ≤ a + t := by linarith [ht.1]
  have hhi : a + t ≤ b := by linarith [ht.2]
  simp [slice, min_eq_right hhi, max_eq_right hlo]

private theorem slice_piece {f : ℝ → Space X} {a b : ℝ}
    (hc : Continuous f) (hab : a ≤ b) (hg : GoodOn linear f a b) :
    ∃ p : Piece (X := X) linear, p.val = slice f a b hab := by
  refine ⟨⟨slice f a b hab, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact (hc.comp (continuous_const.max (continuous_const.min
      (continuous_const.add continuous_id)))).sub continuous_const
  · intro t ht
    have h : a + t ≤ a := by linarith
    simp [slice, min_eq_right (h.trans hab), max_eq_left h]
  · intro t ht
    have h : b ≤ a + t := by change b - a ≤ t at ht; linarith
    have he : a + (b - a) = b := by ring
    change f (max a (min b (a + t))) - f a = f (max a (min b (a + (b - a)))) - f a
    rw [min_eq_left h, he, min_self]
  · intro t ht
    have hlo : a < a + t := by linarith [ht.1]
    have hhi : a + t < b := by
      have : t < b - a := ht.2
      linarith
    obtain ⟨v, hv, hd⟩ := hg.1 _ ⟨hlo, hhi⟩
    have hd' := (hd.comp_const_add a t).sub_const (f a)
    refine ⟨v, hv, hd'.congr_of_eventuallyEq ?_⟩
    have hi : Ioo 0 (b - a) ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
    filter_upwards [hi] with u hu
    exact slice_at f hab ⟨hu.1.le, hu.2.le⟩
  · intro hl
    obtain ⟨v, hv⟩ := hg.2 hl
    refine ⟨v, fun t ht => ?_⟩
    have hta : a + t ∈ Icc a b := ⟨by linarith [ht.1], by
      have : t ≤ b - a := ht.2
      linarith⟩
    rw [slice_at f hab ht, slice_at f hab ⟨le_rfl, sub_nonneg.mpr hab⟩,
      hv _ hta]
    simp

omit [Fintype X] in
private theorem slice_join (f : ℝ → Space X) {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    (slice f a s has).join (slice f s b hsb) = slice f a b (has.trans hsb) := by
  apply curve_ext
  · apply NNReal.eq
    change s - a + (b - s) = b - a
    ring
  · funext t
    by_cases h : t ≤ s - a
    · have h' : a + t ≤ s := by linarith
      rw [join_left _ _ h]
      simp [slice, min_eq_right h', min_eq_right (h'.trans hsb)]
    · have ht : s - a ≤ t := le_of_not_ge h
      have h' : s ≤ a + t := by linarith
      have he : s + (t - (s - a)) = a + t := by ring
      have hr : (slice f s b hsb).path 0 = 0 := by
        simp [slice, min_eq_right hsb]
      rw [join_right _ _ hr ht]
      change (f (max a (min s (a + (s - a)))) - f a) +
        (f (max s (min b (s + (t - (s - a))))) - f s) =
        f (max a (min b (a + t))) - f a
      rw [show a + (s - a) = s by ring, min_self, max_eq_right has, he,
        max_eq_right (le_min hsb h'), max_eq_right (has.trans (le_min hsb h'))]
      abel

omit [Fintype X] in
private theorem slice_full (p : Curve X) (h0 : ∀ t ≤ 0, p.path t = 0)
    (h1 : ∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) :
    slice p.path 0 p.time p.time.coe_nonneg = p := by
  apply curve_ext (NNReal.eq (sub_zero _))
  funext t
  change p.path (max 0 (min (p.time : ℝ) (0 + t))) - p.path 0 = p.path t
  rw [zero_add, h0 0 le_rfl, sub_zero]
  rcases le_total t 0 with h | h
  · rw [min_eq_right (h.trans p.time.coe_nonneg), max_eq_left h, h0 0 le_rfl, h0 t h]
  · rcases le_total t (p.time : ℝ) with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right p.time.coe_nonneg, h1 t h']

private noncomputable def pieceWord (p : Piece (X := X) linear) : Word X linear := by
  refine ⟨p.val, ?_⟩
  obtain ⟨hc, h0, h1, hg⟩ := p.prop
  have hm (x : X) : MonotoneOn (fun t => p.val.path t x) (Icc 0 (p.val.time : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 _) ((continuous_apply x).comp hc).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨v, _, hd⟩ := hg.1 t ht
      exact (hasDerivAt_pi.mp hd x).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨v, hv, hd⟩ := hg.1 t ht
      change 0 ≤ deriv (fun u => p.val.path u x) t
      rw [(hasDerivAt_pi.mp hd x).deriv]
      exact hv.1 x
  refine ⟨hc, h0, h1, ?_, ∅, fun t ht _ => hg.1 t ht, ?_⟩
  · intro t x
    have hz : (0 : ℝ) ∈ Icc 0 (p.val.time : ℝ) := ⟨le_rfl, p.val.time.coe_nonneg⟩
    have hnon (u : ℝ) (hu : u ∈ Icc 0 (p.val.time : ℝ)) : 0 ≤ p.val.path u x := by
      have h := hm x hz hu hu.1
      change p.val.path 0 x ≤ p.val.path u x at h
      rwa [h0 0 le_rfl] at h
    rcases le_total t 0 with ht | ht
    · rw [h0 t ht]
      exact le_rfl
    · rcases le_total t (p.val.time : ℝ) with he | he
      · exact hnon _ ⟨ht, he⟩
      · rw [h1 t he]
        exact hnon _ ⟨p.val.time.coe_nonneg, le_rfl⟩
  · intro hl a b ha hab hb _
    exact (good_restrict hg ha hb hab.le).2 hl

private theorem interval_to_word (p : Curve X) (hp : IntervalAdmissible linear p) :
    ∃ q : Word X linear, q.val.time = p.time ∧
      ∀ t ∈ Icc 0 (p.time : ℝ), q.val.path t = p.path t := by
  rcases hp with ⟨hc, h0, hn, cuts, hd, hl⟩
  let f : ℝ → Space X := fun t => p.path (max 0 (min (p.time : ℝ) t))
  have hclamp (t : ℝ) : max 0 (min (p.time : ℝ) t) ∈ Icc 0 (p.time : ℝ) :=
    ⟨le_max_left _ _, max_le p.time.coe_nonneg (min_le_left _ _)⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 (p.time : ℝ)) : f t = p.path t := by
    simp [f, min_eq_right ht.2, max_eq_right ht.1]
  refine ⟨⟨⟨p.time, f⟩, ?_, ?_, ?_, ?_, cuts, ?_, ?_⟩, rfl, hf⟩
  · exact hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp
  · intro t ht
    change f t = 0
    simp [f, min_eq_right (ht.trans p.time.coe_nonneg), max_eq_left ht, h0]
  · intro t ht
    change f t = f p.time
    have ht' : (p.time : ℝ) ≤ t := ht
    simp [f, min_eq_left ht']
  · exact fun t x => hn _ (hclamp t) x
  · intro t ht hn'
    obtain ⟨v, hv, h⟩ := hd t ht hn'
    refine ⟨v, hv, (h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hf u ⟨hu.1.le, hu.2.le⟩
  · intro h a b ha hab hb hcuts
    obtain ⟨v, hv⟩ := hl h a b ha hab hb hcuts
    refine ⟨v, fun t ht => ?_⟩
    change f t = f a + (t - a) • v
    rw [hf t ⟨ha.trans ht.1, ht.2.trans hb⟩, hf a ⟨ha, hab.le.trans hb⟩, hv t ht]

private theorem word_to_interval (w : Word X linear) : IntervalAdmissible linear w.val := by
  obtain ⟨hc, h0, _, hn, cuts, hd, hl⟩ := w.prop
  refine ⟨hc.continuousOn, h0 0 le_rfl, fun t _ => hn t, cuts, ?_, hl⟩
  intro t ht hnot
  obtain ⟨v, hv, h⟩ := hd t ht hnot
  exact ⟨v, hv, h.hasDerivWithinAt⟩

private theorem piece_zero (p : Piece (X := X) linear) (h : p.val.time = 0) :
    pieceWord p = 1 := by
  apply (word_eq_iff _ _).2
  refine ⟨h, fun t ht => ?_⟩
  have htp : t ≤ (p.val.time : ℝ) := ht.2
  have ht0 : t ≤ 0 := by simpa [h] using htp
  exact p.prop.2.1 t ht0

private theorem respects_pieceWord :
    RespectsCuts X linear (MonCat.of (Word X linear)) pieceWord := by
  intro a b h
  cases h with
  | zero p hp =>
    simpa only [FreeMonoid.lift_eval_of, map_one] using piece_zero p hp
  | cut p l r s hs ht hl hr =>
    simp only [FreeMonoid.lift_eval_of, map_mul]
    apply Subtype.ext
    change p.val = l.val.join r.val
    rw [hl, hr, slice_join, slice_full p.val p.prop.2.1 p.prop.2.2.1]

private noncomputable def phi : Presented X linear →* Word X linear :=
  PresentedMonoid.lift pieceWord respects_pieceWord

private theorem phi_of (p : Piece (X := X) linear) :
    phi (PresentedMonoid.of (CutRelation X linear) p) = pieceWord p :=
  PresentedMonoid.lift_of (f := pieceWord) respects_pieceWord

private theorem phi_surjective : Function.Surjective (phi (X := X) (linear := linear)) := by
  classical
  intro w
  obtain ⟨cuts, hd, hl⟩ := w.prop.2.2.2.2
  let inside (a b : ℝ) := cuts.filter (fun t => a < t ∧ t < b)
  suffices cover : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → ∀ hab : a ≤ b, b ≤ w.val.time →
      (inside a b).card = n → ∃ z : Presented X linear, (phi z).val = slice w.val.path a b hab by
    obtain ⟨z, hz⟩ := cover _ 0 w.val.time le_rfl w.val.time.coe_nonneg le_rfl rfl
    exact ⟨z, Subtype.ext (hz.trans (slice_full w.val w.prop.2.1 w.prop.2.2.1))⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha hab hb hn
    by_cases h : (inside a b).Nonempty
    · obtain ⟨s, hs⟩ := h
      have hsm := (Finset.mem_filter.mp hs).2
      have hleft : inside a s ⊆ inside a b := by
        intro c hc
        obtain ⟨hcut, hac, hcs⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨hcut, hac, hcs.trans hsm.2⟩
      have hright : inside s b ⊆ inside a b := by
        intro c hc
        obtain ⟨hcut, hsc, hcb⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨hcut, hsm.1.trans hsc, hcb⟩
      have hL : (inside a s).card < n := by
        rw [← hn]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hleft).mpr ⟨s, hs, by
          simp [inside]⟩)
      have hR : (inside s b).card < n := by
        rw [← hn]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hright).mpr ⟨s, hs, by
          simp [inside]⟩)
      obtain ⟨l, hL⟩ := ih _ hL a s ha hsm.1.le (hsm.2.le.trans hb) rfl
      obtain ⟨r, hR⟩ := ih _ hR s b (ha.trans hsm.1.le) hsm.2.le hb rfl
      refine ⟨l * r, ?_⟩
      rw [map_mul]
      change (phi l).val.join (phi r).val = _
      rw [hL, hR, slice_join]
    · have hnot (c : ℝ) (hc : c ∈ cuts) : c ∉ Ioo a b :=
        fun hcb => h ⟨c, Finset.mem_filter.mpr ⟨hc, hcb.1, hcb.2⟩⟩
      have hg : GoodOn linear w.val.path a b := by
        refine ⟨fun t ht => hd t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
          (fun hc => hnot t hc ht), ?_⟩
        intro he
        rcases hab.eq_or_lt with rfl | hlt
        · refine ⟨0, fun t ht => ?_⟩
          have ht' : t = a := le_antisymm ht.2 ht.1
          simp [ht']
        · exact hl he a b ha hlt hb hnot
      obtain ⟨p, hp⟩ := slice_piece w.prop.1 hab hg
      refine ⟨PresentedMonoid.of _ p, ?_⟩
      rw [phi_of]
      exact hp

private noncomputable def raw (ps : List (Piece (X := X) linear)) : Presented X linear :=
  PresentedMonoid.mk _ (FreeMonoid.ofList ps)

private noncomputable def eval (ps : List (Piece (X := X) linear)) : Word X linear :=
  phi (raw ps)

private theorem raw_cons (p : Piece (X := X) linear) (ps : List (Piece (X := X) linear)) :
    raw (p :: ps) = PresentedMonoid.of _ p * raw ps := by
  rw [raw, FreeMonoid.ofList_cons, map_mul]
  rfl

private theorem eval_nil : eval ([] : List (Piece (X := X) linear)) = 1 := by
  simp [eval, raw, FreeMonoid.ofList_nil]

private theorem eval_cons (p : Piece (X := X) linear) (ps : List (Piece (X := X) linear)) :
    eval (p :: ps) = pieceWord p * eval ps := by
  simp only [eval, raw_cons, map_mul, phi_of]

private theorem raw_zero (p : Piece (X := X) linear) (hp : p.val.time = 0) :
    PresentedMonoid.of (CutRelation X linear) p = 1 := by
  simpa only [PresentedMonoid.of, map_one] using
    PresentedMonoid.mk_eq_mk_of_rel (CutRelation.zero p hp)

private theorem split_head (p q : Piece (X := X) linear)
    (ps qs : List (Piece (X := X) linear)) (hle : (p.val.time : ℝ) ≤ q.val.time)
    (he : eval (p :: ps) = eval (q :: qs)) :
    ∃ r : Piece (X := X) linear, eval ps = eval (r :: qs) ∧
      PresentedMonoid.of (CutRelation X linear) q = PresentedMonoid.of _ p * PresentedMonoid.of _ r := by
  let s : ℝ := p.val.time
  have hs : 0 ≤ s := p.val.time.coe_nonneg
  have hqr : GoodOn linear q.val.path 0 q.val.time := q.prop.2.2.2
  obtain ⟨l, hL⟩ := slice_piece q.prop.1 hs (good_restrict hqr le_rfl hle hs)
  obtain ⟨r, hR⟩ := slice_piece q.prop.1 hle (good_restrict hqr hs le_rfl hle)
  have hpl : pieceWord p = pieceWord l := by
    apply (word_eq_iff _ _).2
    refine ⟨?_, fun t ht => ?_⟩
    · change p.val.time = l.val.time
      rw [hL]
      exact NNReal.eq (sub_zero _).symm
    · rw [eval_cons, eval_cons] at he
      have htp : t ≤ (p.val.time : ℝ) := ht.2
      have htq : t ≤ q.val.time := htp.trans hle
      have hh := congrArg (fun w : Word X linear => w.val.path t) he
      change (p.val.join (eval ps).val).path t = (q.val.join (eval qs).val).path t at hh
      rw [join_left _ _ htp, join_left _ _ htq] at hh
      change p.val.path t = l.val.path t
      rw [hL, slice_at _ hs ⟨ht.1, by simpa using htp⟩, zero_add, q.prop.2.1 0 le_rfl, sub_zero]
      exact hh
  have hpl' : p = l := Subtype.ext (congrArg (fun w : Word X linear => w.val) hpl)
  have hcut : PresentedMonoid.of (CutRelation X linear) q =
      PresentedMonoid.of _ p * PresentedMonoid.of _ r := by
    rw [hpl']
    simpa only [PresentedMonoid.of, map_mul] using PresentedMonoid.mk_eq_mk_of_rel
      (CutRelation.cut q l r s hs hle hL hR)
  have hw : pieceWord q = pieceWord p * pieceWord r := by
    simpa only [map_mul, phi_of] using congrArg (phi (X := X) (linear := linear)) hcut
  refine ⟨r, word_cancel (pieceWord p) _ _ ?_, hcut⟩
  rw [eval_cons, ← mul_assoc, ← hw, ← eval_cons, ← eval_cons]
  exact he

private theorem zero_head (p : Piece (X := X) linear) (ps : List (Piece (X := X) linear))
    (h : eval (p :: ps) = 1) : p.val.time = 0 := by
  rw [eval_cons] at h
  have ht := congrArg (fun w : Word X linear => (w.val.time : ℝ)) h
  change (p.val.time : ℝ) + (eval ps).val.time = 0 at ht
  apply NNReal.eq
  change (p.val.time : ℝ) = 0
  linarith [(eval ps).val.time.coe_nonneg, p.val.time.coe_nonneg]

private theorem raw_eq_of_eval_eq (ps qs : List (Piece (X := X) linear))
    (he : eval ps = eval qs) : raw ps = raw qs := by
  suffices aux : ∀ (n : ℕ) (ps qs : List (Piece (X := X) linear)),
      ps.length + qs.length = n → eval ps = eval qs → raw ps = raw qs by
    exact aux _ ps qs rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ps qs hn he
    cases ps with
    | nil =>
      cases qs with
      | nil => rfl
      | cons q qs =>
        have hz := zero_head q qs (he.symm.trans eval_nil)
        rw [raw_cons, raw_zero q hz, one_mul]
        apply ih _ (by simp at hn ⊢; omega) [] qs rfl
        rwa [eval_cons, piece_zero q hz, one_mul] at he
    | cons p ps =>
      cases qs with
      | nil =>
        have hz := zero_head p ps (he.trans eval_nil)
        rw [raw_cons, raw_zero p hz, one_mul]
        apply ih _ (by simp at hn ⊢; omega) ps [] rfl
        rwa [eval_cons, piece_zero p hz, one_mul] at he
      | cons q qs =>
        rcases le_total (p.val.time : ℝ) (q.val.time : ℝ) with h | h
        · obtain ⟨r, hr, hcut⟩ := split_head p q ps qs h he
          have hraw := ih _ (by simp only [List.length_cons] at hn ⊢; omega) ps (r :: qs) rfl hr
          rw [raw_cons p ps, raw_cons q qs, hcut, mul_assoc, ← raw_cons r qs, ← hraw]
        · obtain ⟨r, hr, hcut⟩ := split_head q p qs ps h he.symm
          have hraw := ih _ (by simp only [List.length_cons] at hn ⊢; omega) qs (r :: ps) rfl hr
          rw [raw_cons p ps, raw_cons q qs, hcut, mul_assoc, ← raw_cons r ps, ← hraw]

private theorem phi_injective : Function.Injective (phi (X := X) (linear := linear)) := by
  intro a b
  induction a, b using PresentedMonoid.inductionOn₂ with
  | _ a b =>
    rw [← FreeMonoid.ofList_toList a, ← FreeMonoid.ofList_toList b]
    exact raw_eq_of_eval_eq a.toList b.toList

private noncomputable def geomEquiv : Presented X linear ≃* Word X linear :=
  MulEquiv.ofBijective phi ⟨phi_injective, phi_surjective⟩

private theorem axis_velocity (x : X) : Velocity (axis x) := by
  classical
  refine ⟨fun y => ?_, ?_⟩
  · unfold axis
    split_ifs <;> norm_num
  · simp [axis]

private noncomputable def letterWord (x : X) : Word X linear := by
  refine ⟨⟨1, fun t => (max 0 (min 1 t)) • axis x⟩, ?_, ?_, ?_, ?_, ∅, ?_, ?_⟩
  · exact (continuous_const.max (continuous_const.min continuous_id)).smul continuous_const
  · intro t ht
    change (max 0 (min 1 t)) • axis x = 0
    rw [min_eq_right (ht.trans zero_le_one), max_eq_left ht, zero_smul]
  · intro t ht
    change (1 : ℝ) ≤ t at ht
    change (max 0 (min 1 t)) • axis x = (max 0 (min 1 1)) • axis x
    rw [min_eq_left ht, min_self]
  · intro t y
    exact mul_nonneg (le_max_left 0 (min 1 t)) ((axis_velocity x).1 y)
  · intro t ht _
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ht
    refine ⟨axis x, axis_velocity x, ?_⟩
    have hd : HasDerivAt (fun u : ℝ => u • axis x) (axis x) t := by
      simpa using (hasDerivAt_id t).smul_const (axis x)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
    rw [min_eq_right hu.2.le, max_eq_right hu.1.le]
  · intro _ a b ha hab hb _
    have hb' : b ≤ 1 := hb
    refine ⟨axis x, fun t ht => ?_⟩
    change (max 0 (min 1 t)) • axis x =
      (max 0 (min 1 a)) • axis x + (t - a) • axis x
    rw [min_eq_right (ht.2.trans hb'), max_eq_right (ha.trans ht.1),
      min_eq_right (hab.le.trans hb'), max_eq_right ha, ← add_smul]
    congr 1
    ring

private theorem letter_path (x : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (letterWord (linear := linear) x).val.path t = t • axis x := by
  change (max 0 (min 1 t)) • axis x = t • axis x
  rw [min_eq_right ht.2, max_eq_right ht.1]

omit [Fintype X] in
private theorem axis_injective : Function.Injective (axis (X := X)) := by
  classical
  intro x y he
  by_contra hn
  have h := congrFun he x
  simp [axis, Ne.symm hn] at h

private theorem letter_lift_injective :
    Function.Injective (FreeMonoid.lift (letterWord (linear := linear) : X → Word X linear)) := by
  let j := FreeMonoid.lift (letterWord (linear := linear) : X → Word X linear)
  have hc (x : X) (xs : List X) :
      j (FreeMonoid.ofList (x :: xs)) = letterWord x * j (FreeMonoid.ofList xs) := by
    simp only [j, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of]
  have hn : j (FreeMonoid.ofList []) = 1 := by simp [j, FreeMonoid.ofList_nil]
  have hne (x : X) (xs : List X) : j (FreeMonoid.ofList (x :: xs)) ≠ 1 := by
    rw [hc]
    intro h
    have ht := congrArg (fun w : Word X linear => (w.val.time : ℝ)) h
    change (1 : ℝ) + ((j (FreeMonoid.ofList xs)).val.time : ℝ) = 0 at ht
    linarith [(j (FreeMonoid.ofList xs)).val.time.coe_nonneg]
  have hend (x : X) (w : Word X linear) : (letterWord x * w).val.path 1 = axis x := by
    change ((letterWord x).val.join w.val).path 1 = axis x
    rw [join_left _ _ (show (1 : ℝ) ≤ (letterWord (linear := linear) x).val.time from le_rfl),
      letter_path x ⟨zero_le_one, le_rfl⟩, one_smul]
  suffices hh : ∀ (xs ys : List X), j (FreeMonoid.ofList xs) = j (FreeMonoid.ofList ys) → xs = ys by
    intro a b h
    have h' := hh a.toList b.toList (by simpa only [FreeMonoid.ofList_toList] using h)
    simpa only [FreeMonoid.ofList_toList] using congrArg FreeMonoid.ofList h'
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => exact (hne y ys (h.symm.trans hn)).elim
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => exact (hne x xs (h.trans hn)).elim
    | cons y ys =>
      rw [hc, hc] at h
      have hxy : x = y := axis_injective (by
        simpa only [hend] using congrArg (fun w : Word X linear => w.val.path 1) h)
      subst y
      exact congrArg (List.cons x) (ih ys (word_cancel _ _ _ h))

private noncomputable def underEquiv {C : MonCat} {U : Under C} (hU : IsInitial U) :
    U.right ≃* C := by
  let e : U ≅ Under.mk (𝟙 C) := hU.uniqueUpToIso Under.mkIdInitial
  refine
    { toFun := e.hom.right.hom
      invFun := e.inv.right.hom
      left_inv := ?_
      right_inv := ?_
      map_mul' := e.hom.right.hom.map_mul }
  · intro z
    have h := congrArg (fun f : U ⟶ U => f.right z) e.hom_inv_id
    exact h
  · intro z
    have h := congrArg (fun f : Under.mk (𝟙 C) ⟶ Under.mk (𝟙 C) => f.right z) e.inv_hom_id
    exact h

private theorem underEquiv_hom {C : MonCat} {U : Under C} (hU : IsInitial U) (z : C) :
    underEquiv hU (U.hom z) = z := by
  let e : U ≅ Under.mk (𝟙 C) := hU.uniqueUpToIso Under.mkIdInitial
  change e.hom.right (U.hom z) = z
  exact congrArg (fun f : C ⟶ C => f z) e.hom.w

end OMA.Mo283072Proof

open OMA.Mo283072Proof

theorem OMA.solution : type_of% @OMA.S_mo_283072.main := by
  intro X _ linear
  let : MonoidalCategory (PieceModels X linear) := monoidalOfHasFiniteCoproducts _
  let I : Mon (PieceModels X linear) := Mon.trivial _
  let W : Monoid (Word X linear) := wordMonoid
  let : Monoid (Word X linear) := W
  have hinit : IsInitial I.X := initialIsInitial
  let e := underEquiv hinit
  have he (z : Presented X linear) : e (I.X.hom z) = z := underEquiv_hom hinit z
  refine ⟨I, W, ?_, fun _ _ => rfl, rfl, ?_, ?_, ?_, word_eq_iff, interval_to_word, word_to_interval⟩
  · intro M
    have hinit₂ : IsInitial (I.X ⊗ I.X) := IsInitial.ofIso hinit (leftUnitor I.X).symm
    let u := hinit.to M.X
    have : IsMonHom u := ⟨hinit.hom_ext _ _, hinit₂.hom_ext _ _⟩
    let f : I ⟶ M := Mon.Hom.mk' u
    exact ⟨f, trivial, fun g _ => Mon.Hom.ext' (hinit.hom_ext g.hom f.hom)⟩
  · refine ⟨e.trans geomEquiv, fun p => ?_⟩
    change (phi (e (I.X.hom (PresentedMonoid.of _ p)))).val = p.val
    rw [he, phi_of]
    rfl
  · intro M f hf
    let g : Presented X linear →* M := PresentedMonoid.lift f hf
    refine ⟨g.comp e.toMonoidHom, ?_, ?_⟩
    · intro p
      change g (e (I.X.hom (PresentedMonoid.of _ p))) = f p
      rw [he]
      exact PresentedMonoid.lift_of f hf
    · intro k hk
      have hk' : k.comp I.X.hom.hom = g :=
        PresentedMonoid.toMonoid.unique f hf _ hk
      ext z
      have hz : I.X.hom (e z) = z := e.injective (he (e z))
      change k z = g (e z)
      calc
        k z = k (I.X.hom (e z)) := congrArg k hz.symm
        _ = g (e z) := DFunLike.congr_fun hk' _
  · refine ⟨FreeMonoid.lift letterWord, letter_lift_injective, fun x => ?_⟩
    rw [FreeMonoid.lift_eval_of]
    exact ⟨rfl, fun _ ht => letter_path x ht⟩
