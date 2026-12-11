import OMAStatements.S_mo_393459
import Mathlib

namespace OMA.S_mo_393459
namespace Proof

open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

private abbrev J := Set.Icc (0 : ℝ) 1

private def seg {a b : X} (g : ℝ → X) : Set X :=
  g '' Icc 0 (dist a b)

private lemma geo_iso {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g) :
    Isometry (fun t : Icc 0 (dist a b) => g t.val) := by
  apply Isometry.of_dist_eq
  intro s t
  exact h.2.2 s s.2 t t.2

private lemma geo_cont {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g) :
    ContinuousOn g (Icc 0 (dist a b)) :=
  continuousOn_iff_continuous_domRestrict.mpr (geo_iso h).continuous

private lemma geo_left {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g)
    {t : ℝ} (ht : t ∈ Icc 0 (dist a b)) : dist a (g t) = t := by
  rw [← h.1, h.2.2 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]

private lemma geo_right {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g)
    {t : ℝ} (ht : t ∈ Icc 0 (dist a b)) : dist (g t) b = dist a b - t := by
  calc
    dist (g t) b = dist (g t) (g (dist a b)) := congrArg (dist (g t)) h.2.1.symm
    _ = dist a b - t := by
      rw [h.2.2 t ht _ ⟨dist_nonneg, le_rfl⟩, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      ring

private lemma geo_sum {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g)
    {t : ℝ} (ht : t ∈ Icc 0 (dist a b)) :
    dist a (g t) + dist (g t) b = dist a b := by
  rw [geo_left h ht, geo_right h ht]
  ring

private lemma seg_first {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g) :
    a ∈ seg (a := a) (b := b) g :=
  ⟨0, ⟨le_rfl, dist_nonneg⟩, h.1⟩

private lemma seg_last {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g) :
    b ∈ seg (a := a) (b := b) g :=
  ⟨dist a b, ⟨dist_nonneg, le_rfl⟩, h.2.1⟩

private lemma segment_between {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g)
    {p : X} (hp : p ∈ seg (a := a) (b := b) g) : dist a p + dist p b = dist a b := by
  obtain ⟨t, ht, rfl⟩ := hp
  exact geo_sum h ht

private lemma between_segment (h0 : IsZeroHyperbolic X) {a b p : X}
    {g : ℝ → X} (h : IsGeodesicSegment a b g) (hp : dist a p + dist p b = dist a b) :
    p ∈ seg (a := a) (b := b) g := by
  have ht : dist a p ∈ Icc 0 (dist a b) :=
    ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := b)]⟩
  refine ⟨dist a p, ht, ?_⟩
  set q := g (dist a p)
  have hl : dist a q = dist a p := geo_left h ht
  have hr : dist q b = dist a b - dist a p := geo_right h ht
  have hpq := h0 a b p q
  rw [dist_comm b p, dist_comm b q] at hpq
  apply dist_eq_zero.mp
  rcases le_max_iff.mp hpq with h₁ | h₂ <;>
    linarith [dist_nonneg (x := p) (y := q), dist_comm q p]

private lemma hyper_slim (h0 : IsZeroHyperbolic X) : ZeroSlimTriangles X := by
  intro x y z g f k hg hf hk t ht
  set p := g t
  have hp : dist x p + dist p y = dist x y := geo_sum hg ht
  rcases le_max_iff.mp (h0 x y z p) with h₁ | h₂
  · have hb : dist z p + dist p x = dist z x := by
      linarith [dist_triangle z p x, dist_comm z x, dist_comm p x, dist_comm y p]
    obtain ⟨s, hs, he⟩ := between_segment h0 hk hb
    exact Or.inr ⟨s, hs, he.symm⟩
  · have hb : dist y p + dist p z = dist y z := by
      linarith [dist_triangle y p z, dist_comm p z, dist_comm y p]
    obtain ⟨s, hs, he⟩ := between_segment h0 hf hb
    exact Or.inl ⟨s, hs, he.symm⟩

private lemma hyper_tripod (hg : IsGeodesicSpace X) (h0 : IsZeroHyperbolic X) :
    HasTripodCenters X := by
  intro x y z
  obtain ⟨g, h⟩ := hg x y
  let t := (dist x y + dist x z - dist y z) / 2
  have ht : t ∈ Icc 0 (dist x y) := by
    constructor <;> dsimp [t] <;>
      linarith [dist_triangle x y z, dist_triangle y x z, dist_comm y x]
  set c := g t
  have hl : dist x c = t := geo_left h ht
  have hr : dist c y = dist x y - t := geo_right h ht
  have hc : dist z c ≤ (dist x z + dist y z - dist x y) / 2 := by
    rcases le_max_iff.mp (h0 x y z c) with h₁ | h₂ <;>
      dsimp [t] at hl hr <;> linarith [dist_comm y c]
  refine ⟨c, geo_sum h ht, ?_, ?_⟩
  · dsimp [t] at hr
    linarith [dist_triangle y c z, dist_comm y c, dist_comm c z]
  · dsimp [t] at hl
    linarith [dist_triangle z c x, dist_comm c x, dist_comm z x]

private lemma slim_hyper (hg : IsGeodesicSpace X) (hs : ZeroSlimTriangles X) :
    IsZeroHyperbolic X := by
  intro x y z w
  obtain ⟨g, hgxy⟩ := hg x y
  obtain ⟨f, hf⟩ := hg y z
  obtain ⟨k, hk⟩ := hg z x
  let A := seg (a := y) (b := z) f
  let B := seg (a := z) (b := x) k
  let C := seg (a := x) (b := y) g
  have hA : IsClosed A := (isCompact_Icc.image_of_continuousOn (geo_cont hf)).isClosed
  have hB : IsClosed B := (isCompact_Icc.image_of_continuousOn (geo_cont hk)).isClosed
  have hC : IsPreconnected C := isPreconnected_Icc.image _ (geo_cont hgxy)
  have hcover : C ⊆ A ∪ B := by
    rintro _ ⟨t, ht, rfl⟩
    rcases hs x y z g f k hgxy hf hk t ht with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    · exact Or.inl ⟨s, hs, he.symm⟩
    · exact Or.inr ⟨s, hs, he.symm⟩
  have hcenter : (C ∩ (A ∩ B)).Nonempty := by
    by_contra hn
    have he : C ∩ (A ∩ B) = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC A B hA hB hcover he with h | h
    · exact hn ⟨x, seg_first hgxy, h (seg_first hgxy), seg_last hk⟩
    · exact hn ⟨y, seg_last hgxy, seg_first hf, h (seg_last hgxy)⟩
  obtain ⟨c, hc, hca, hcb⟩ := hcenter
  have hxy := segment_between hgxy hc
  have hyz := segment_between hf hca
  have hzx := segment_between hk hcb
  obtain ⟨t, ht, rfl⟩ := hc
  obtain ⟨f', hf'⟩ := hg y w
  obtain ⟨k', hk'⟩ := hg w x
  rcases hs x y w g f' k' hgxy hf' hk' t ht with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · have hyw : dist y (g t) + dist (g t) w = dist y w := by
      rw [he]; exact geo_sum hf' hs
    apply le_max_of_le_left
    linarith [dist_triangle z (g t) w, dist_comm x z, dist_comm z (g t), dist_comm (g t) x,
      dist_comm (g t) y]
  · have hwx : dist w (g t) + dist (g t) x = dist w x := by
      rw [he]; exact geo_sum hk' hs
    apply le_max_of_le_right
    linarith [dist_triangle z (g t) w, dist_comm x w, dist_comm z (g t), dist_comm (g t) w,
      dist_comm (g t) x, dist_comm (g t) y]

private lemma hyper_balls (hg : IsGeodesicSpace X) (h0 : IsZeroHyperbolic X) :
    ClosedBallInterIsBall X := by
  intro x y r s hr hs ⟨w, hwx, hwy⟩
  change dist w x ≤ r at hwx
  change dist w y ≤ s at hwy
  have hd : dist x y ≤ r + s := by linarith [dist_triangle x w y, dist_comm x w]
  by_cases h₁ : dist x y + r ≤ s
  · refine ⟨x, r, hr, ?_⟩
    ext z
    simp only [mem_inter_iff, Metric.mem_closedBall]
    exact ⟨And.left, fun hz => ⟨hz, by linarith [dist_triangle z x y]⟩⟩
  by_cases h₂ : dist x y + s ≤ r
  · refine ⟨y, s, hs, ?_⟩
    ext z
    simp only [mem_inter_iff, Metric.mem_closedBall]
    exact ⟨And.right, fun hz => ⟨by linarith [dist_triangle z y x, dist_comm y x], hz⟩⟩
  obtain ⟨g, h⟩ := hg x y
  let t := (dist x y + r - s) / 2
  let R := (r + s - dist x y) / 2
  have ht : t ∈ Icc 0 (dist x y) := by
    constructor <;> dsimp [t] <;> linarith [lt_of_not_ge h₁, lt_of_not_ge h₂]
  set m := g t
  have hl : dist x m = t := geo_left h ht
  have hr' : dist m y = dist x y - t := geo_right h ht
  refine ⟨m, R, by dsimp [R]; linarith, ?_⟩
  ext z
  simp only [mem_inter_iff, Metric.mem_closedBall]
  dsimp [t] at hl hr'
  dsimp [R]
  constructor
  · rintro ⟨hx, hy⟩
    rcases le_max_iff.mp (h0 x y z m) with h₃ | h₃ <;>
      linarith [dist_comm x z, dist_comm y z, dist_comm y m]
  · intro hm
    constructor
    · linarith [dist_triangle z m x, dist_comm m x]
    · linarith [dist_triangle z m y]

private def diameter (t : J) : ℝ := 2 * t.val - 1

private noncomputable def semi (upper : Bool) (t : J) : UnitCircle :=
  ⟨(diameter t, if upper then Real.sqrt (1 - diameter t ^ 2)
    else -Real.sqrt (1 - diameter t ^ 2)), by
    have h₁ : 0 ≤ 1 - diameter t := by dsimp [diameter]; linarith [t.2.2]
    have h₂ : 0 ≤ 1 + diameter t := by dsimp [diameter]; linarith [t.2.1]
    have h₃ : 0 ≤ 1 - diameter t ^ 2 := by nlinarith [mul_nonneg h₁ h₂]
    cases upper <;> simp [Real.sq_sqrt h₃]⟩

private lemma semi_cont (upper : Bool) : Continuous (semi upper) := by
  apply Continuous.subtype_mk
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true, diameter] <;> fun_prop

private lemma semi_inj (upper : Bool) : Function.Injective (semi upper) := by
  intro s t h
  have he := congrArg (fun p : UnitCircle => p.val.1) h
  change diameter s = diameter t at he
  apply Subtype.ext
  dsimp [diameter] at he
  linarith

private lemma unique_no_circle (hu : UniqueArc X) : NoEmbeddedCircle X := by
  rintro ⟨f, hf, hi⟩
  let l : UnitCircle := ⟨(-1, 0), by norm_num⟩
  let r : UnitCircle := ⟨(1, 0), by norm_num⟩
  have he : f l ≠ f r := by
    intro h
    have hv := congrArg (fun p : UnitCircle => p.val.1) (hi h)
    norm_num [l, r] at hv
  have ha (u : Bool) : IsArc (f l) (f r) (f ∘ semi u) := by
    refine ⟨hf.comp (semi_cont u), hi.comp (semi_inj u), ?_, ?_⟩
    all_goals
      apply congrArg f
      apply Subtype.ext
      cases u <;> norm_num [semi, diameter, l, r]
  have hr := hu _ _ he _ _ (ha true) (ha false)
  let t : J := ⟨1 / 2, by norm_num⟩
  have hm : (f ∘ semi true) t ∈ range (f ∘ semi false) :=
    hr ▸ mem_range_self t
  obtain ⟨s, hs⟩ := hm
  have hy := congrArg (fun p : UnitCircle => p.val.2) (hi hs)
  have ht : (semi true t).val.2 = 1 := by norm_num [semi, t, diameter]
  change (semi false s).val.2 = (semi true t).val.2 at hy
  rw [ht] at hy
  change -Real.sqrt (1 - diameter s ^ 2) = 1 at hy
  linarith [Real.sqrt_nonneg (1 - diameter s ^ 2)]

private noncomputable def circle_parameter (p : UnitCircle) : J := by
  have h : p.val.1 ^ 2 ≤ 1 := by nlinarith [p.2, sq_nonneg p.val.2]
  have hab : |p.val.1| ≤ 1 :=
    (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs, one_pow])
  have hb := abs_le.mp hab
  exact ⟨(p.val.1 + 1) / 2, ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩

private lemma glue_circle {a b : X} {f g : J → X}
    (hf : IsArc a b f) (hg : IsArc a b g)
    (hd : ∀ s t : J, 0 < s.val → s.val < 1 → f s ≠ g t) :
    ∃ k : UnitCircle → X, Continuous k ∧ Function.Injective k := by
  let T := circle_parameter
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    change Continuous (fun p : UnitCircle => (p.val.1 + 1) / 2)
    fun_prop
  have hboundary (p : UnitCircle) (hp : p.val.2 = 0) : f (T p) = g (T p) := by
    have hx : p.val.1 ^ 2 = 1 := by simpa [hp] using p.2
    rcases sq_eq_one_iff.mp hx with hx | hx
    · have h : T p = (1 : unitInterval) := by
        apply Subtype.ext
        change (p.val.1 + 1) / 2 = 1
        rw [hx]; norm_num
      rw [h]
      exact hf.2.2.2.trans hg.2.2.2.symm
    · have h : T p = (0 : unitInterval) := by
        apply Subtype.ext
        change (p.val.1 + 1) / 2 = 0
        rw [hx]; norm_num
      rw [h]
      exact hf.2.2.1.trans hg.2.2.1.symm
  have hsame {p q : UnitCircle} (ht : T p = T q)
      (hs : 0 ≤ p.val.2 ∧ 0 ≤ q.val.2 ∨ p.val.2 ≤ 0 ∧ q.val.2 ≤ 0) : p = q := by
    have he := congrArg Subtype.val ht
    change (p.val.1 + 1) / 2 = (q.val.1 + 1) / 2 at he
    have hx : p.val.1 = q.val.1 := by linarith
    have hp := p.2
    rw [hx] at hp
    have hy : p.val.2 ^ 2 = q.val.2 ^ 2 := by linarith [q.2]
    refine Subtype.ext (Prod.ext hx ?_)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
    · exact h
    · rcases hs with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> linarith
  have hcross {p q : UnitCircle} (hp : 0 ≤ p.val.2) (hq : q.val.2 < 0)
      (he : f (T p) = g (T q)) : p = q := by
    by_cases hz : p.val.2 = 0
    · rw [hboundary p hz] at he
      exact hsame (hg.2.1 he) (Or.inr ⟨hz.le, hq.le⟩)
    have hsq : p.val.1 ^ 2 < 1 := by linarith [p.2, sq_pos_iff.mpr hz]
    have hab : |p.val.1| < 1 :=
      (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs, one_pow])
    obtain ⟨hl, hr⟩ := abs_lt.mp hab
    exact (hd (T p) (T q) (by change 0 < (p.val.1 + 1) / 2; linarith)
      (by change (p.val.1 + 1) / 2 < 1; linarith) he).elim
  let k := fun p : UnitCircle => if 0 ≤ p.val.2 then f (T p) else g (T p)
  refine ⟨k, ?_, ?_⟩
  · exact Continuous.if_le (hf.1.comp hT) (hg.1.comp hT) continuous_const
      (continuous_snd.comp continuous_subtype_val) fun p hp => hboundary p hp.symm
  · intro p q he
    by_cases hp : 0 ≤ p.val.2 <;> by_cases hq : 0 ≤ q.val.2 <;> simp [k, hp, hq] at he
    · exact hsame (hf.2.1 he) (Or.inl ⟨hp, hq⟩)
    · exact hcross hp (lt_of_not_ge hq) he
    · exact (hcross hq (lt_of_not_ge hp) he.symm).symm
    · exact hsame (hg.2.1 he) (Or.inr ⟨(lt_of_not_ge hp).le, (lt_of_not_ge hq).le⟩)

private noncomputable def interp (a b t : J) : J :=
  ⟨a.val + t.val * (b.val - a.val),
    (convex_Icc 0 1).add_smul_sub_mem a.2 b.2 t.2⟩

private lemma interp_zero (a b : J) : interp a b 0 = a := by
  apply Subtype.ext
  change a.val + 0 * (b.val - a.val) = a.val
  ring

private lemma interp_one (a b : J) : interp a b 1 = b := by
  apply Subtype.ext
  change a.val + 1 * (b.val - a.val) = b.val
  ring

private lemma interp_cont (a b : J) : Continuous (interp a b) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : J => a.val + t.val * (b.val - a.val))
  fun_prop

private lemma interp_inj {a b : J} (hab : a ≠ b) : Function.Injective (interp a b) := by
  intro s t h
  have he := congrArg Subtype.val h
  change a.val + s.val * (b.val - a.val) = a.val + t.val * (b.val - a.val) at he
  have hne : b.val - a.val ≠ 0 := sub_ne_zero.mpr (fun hh => hab (Subtype.ext hh.symm))
  exact Subtype.ext (mul_right_cancel₀ hne (add_left_cancel he))

private lemma arc_part {f : J → X} (hc : Continuous f) (hi : Function.Injective f)
    {a b : J} (hab : a ≠ b) : IsArc (f a) (f b) (f ∘ interp a b) :=
  ⟨hc.comp (interp_cont a b), hi.comp (interp_inj hab),
    congrArg f (interp_zero a b), congrArg f (interp_one a b)⟩

private lemma contact_closed {f g : J → X} (hf : Continuous f) (hg : Continuous g) :
    IsClosed (Subtype.val '' (f ⁻¹' range g)) :=
  (((isCompact_range hg).isClosed.preimage hf).isCompact.image continuous_subtype_val).isClosed

private lemma gap {K : Set ℝ} (hK : IsClosed K) (h0 : 0 ∈ K) (h1 : 1 ∈ K)
    {t : J} (ht : t.val ∉ K) :
    ∃ a ∈ K, ∃ b ∈ K, a < b ∧ ∀ u ∈ Ioo a b, u ∉ K := by
  let L := K ∩ Iic t.val
  let R := K ∩ Ici t.val
  have hl : BddAbove L := ⟨t.val, fun _ h => h.2⟩
  have hr : BddBelow R := ⟨t.val, fun _ h => h.2⟩
  have ha := (hK.inter isClosed_Iic).csSup_mem (s := L) ⟨0, h0, t.2.1⟩ hl
  have hb := (hK.inter isClosed_Ici).csInf_mem (s := R) ⟨1, h1, t.2.2⟩ hr
  have hat : sSup L < t.val := lt_of_le_of_ne ha.2 (fun h => ht (h ▸ ha.1))
  have htb : t.val < sInf R := lt_of_le_of_ne hb.2 (fun h => ht (h.symm ▸ hb.1))
  refine ⟨sSup L, ha.1, sInf R, hb.1, hat.trans htb, ?_⟩
  intro u hu huk
  rcases le_or_gt u t.val with h | h
  · exact hu.1.not_ge (le_csSup hl ⟨huk, h⟩)
  · exact hu.2.not_ge (csInf_le hr ⟨huk, h.le⟩)

private lemma arc_subset (hn : NoEmbeddedCircle X) {x y : X} {f g : J → X}
    (hf : IsArc x y f) (hg : IsArc x y g) : range f ⊆ range g := by
  rintro _ ⟨t, rfl⟩
  by_contra ht
  let K := Subtype.val '' (f ⁻¹' range g)
  have h0 : 0 ∈ K := ⟨(0 : unitInterval), ⟨(0 : unitInterval), hg.2.2.1.trans hf.2.2.1.symm⟩, rfl⟩
  have h1 : 1 ∈ K := ⟨(1 : unitInterval), ⟨(1 : unitInterval), hg.2.2.2.trans hf.2.2.2.symm⟩, rfl⟩
  have htk : t.val ∉ K := by
    rintro ⟨u, hu, he⟩
    have hut : u = t := Subtype.ext he
    exact ht (hut ▸ hu)
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, hgap⟩ :=
    gap (contact_closed hf.1 hg.1) h0 h1 htk
  obtain ⟨s, hs⟩ := ha
  obtain ⟨r, hr⟩ := hb
  have hab' : a ≠ b := fun he => hab.ne (congrArg Subtype.val he)
  have hsr : s ≠ r := by
    intro he
    apply hab'
    apply hf.2.1
    exact hs.symm.trans ((congrArg g he).trans hr)
  have ha' := arc_part hf.1 hf.2.1 hab'
  have hb' : IsArc (f a) (f b) (g ∘ interp s r) := by
    rw [← hs, ← hr]
    exact arc_part hg.1 hg.2.1 hsr
  apply hn
  refine glue_circle ha' hb' ?_
  intro u v hu hv he
  have hmid : (interp a b u).val ∈ Ioo a.val b.val := by
    change a.val < a.val + u.val * (b.val - a.val) ∧
      a.val + u.val * (b.val - a.val) < b.val
    constructor
    · linarith [mul_pos hu (sub_pos.mpr hab)]
    · nlinarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr hab)]
  exact hgap _ hmid ⟨interp a b u, ⟨interp s r v, he.symm⟩, rfl⟩

private lemma no_circle_unique (hn : NoEmbeddedCircle X) : UniqueArc X := by
  intro x y _ f g hf hg
  exact Subset.antisymm (arc_subset hn hf hg) (arc_subset hn hg hf)

private noncomputable def path_part {a b x y : X} (p : Path a b)
    (s t : J) (hs : p s = x) (ht : p t = y) : Path x y where
  toFun := p ∘ interp s t
  continuous_toFun := p.continuous.comp (interp_cont s t)
  source' := (congrArg p (interp_zero s t)).trans hs
  target' := (congrArg p (interp_one s t)).trans ht

private lemma trans_inj {a b c : X} {p : Path a b} {q : Path b c}
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hd : ∀ s t : J, p s = q t → t = 0) : Function.Injective (p.trans q) := by
  intro u v he
  rw [Path.trans_apply, Path.trans_apply] at he
  split at he <;> split at he
  · have h := congrArg Subtype.val (hp he)
    change 2 * u.val = 2 * v.val at h
    exact Subtype.ext (by linarith)
  · have h := congrArg Subtype.val (hd _ _ he)
    change 2 * v.val - 1 = 0 at h
    exfalso
    rename_i hv
    exact hv (by linarith)
  · have h := congrArg Subtype.val (hd _ _ he.symm)
    change 2 * u.val - 1 = 0 at h
    exfalso
    rename_i hu _
    exact hu (by linarith)
  · have h := congrArg Subtype.val (hq he)
    change 2 * u.val - 1 = 2 * v.val - 1 at h
    exact Subtype.ext (by linarith)

private lemma bridge {a b c : X} (hab : a ≠ b) (p : Path a c) (q : Path c b)
    (hp : a ≠ c → Function.Injective p) (hq : c ≠ b → Function.Injective q) :
    ∃ r : Path a b, Function.Injective r ∧ range r ⊆ range p ∪ range q := by
  by_cases hac : a = c
  · subst c
    exact ⟨q, hq hab, fun _ h => Or.inr h⟩
  by_cases hcb : c = b
  · subst c
    exact ⟨p, hp hab, fun _ h => Or.inl h⟩
  have hp := hp hac
  have hq := hq hcb
  by_cases ha : a ∈ range q
  · obtain ⟨s, hs⟩ := ha
    have hne : s ≠ 1 := fun h => hab (hs.symm.trans ((congrArg q h).trans q.target))
    refine ⟨path_part q s 1 hs q.target, hq.comp (interp_inj hne), ?_⟩
    rintro _ ⟨u, rfl⟩
    exact Or.inr ⟨interp s 1 u, rfl⟩
  by_cases hb : b ∈ range p
  · obtain ⟨t, ht⟩ := hb
    have hne : 0 ≠ t := fun h => hab (p.source.symm.trans ((congrArg p h).trans ht))
    refine ⟨path_part p 0 t p.source ht, hp.comp (interp_inj hne), ?_⟩
    rintro _ ⟨u, rfl⟩
    exact Or.inl ⟨interp 0 t u, rfl⟩
  let K := Subtype.val '' (p ⁻¹' range q)
  have hlo : BddBelow K := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.2.1⟩
  have hK : IsClosed K := contact_closed p.continuous q.continuous
  have hKne : K.Nonempty := ⟨1, (1 : unitInterval),
    ⟨(0 : unitInterval), q.source.trans p.target.symm⟩, rfl⟩
  obtain ⟨t, ⟨s, hs⟩, ht⟩ := hK.csInf_mem hKne hlo
  have htne : 0 ≠ t := by
    intro he
    apply ha
    exact ⟨s, hs.trans (he ▸ p.source)⟩
  have hsne : s ≠ 1 := by
    intro he
    apply hb
    exact ⟨t, hs.symm.trans (he ▸ q.target)⟩
  let P := path_part p 0 t p.source rfl
  let Q := path_part q s 1 hs q.target
  have hiQ : Function.Injective Q := hq.comp (interp_inj hsne)
  refine ⟨P.trans Q, trans_inj (hp.comp (interp_inj htne)) hiQ ?_, ?_⟩
  · intro u v huv
    have hu : u = 1 := by
      have hk : (interp 0 t u).val ∈ K := ⟨interp 0 t u, ⟨interp s 1 v, huv.symm⟩, rfl⟩
      have h := csInf_le hlo hk
      rw [← ht] at h
      change t.val ≤ 0 + u.val * (t.val - 0) at h
      have htpos : 0 < t.val := lt_of_le_of_ne t.2.1 (fun h => htne (Subtype.ext h))
      apply Subtype.ext
      change u.val = 1
      by_contra hn
      have hlt : u.val < 1 := lt_of_le_of_ne u.2.2 hn
      nlinarith [mul_pos (sub_pos.mpr hlt) htpos]
    apply hiQ
    exact huv.symm.trans ((congrArg P hu).trans (P.target.trans Q.source.symm))
  · rw [Path.trans_range]
    refine union_subset ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact Or.inl ⟨interp 0 t u, rfl⟩
    · rintro _ ⟨u, rfl⟩
      exact Or.inr ⟨interp s 1 u, rfl⟩

private noncomputable def geo_param (D : ℝ) (hd : 0 ≤ D) (t : J) : Icc 0 D :=
  ⟨t.val * D, mul_nonneg t.2.1 hd, mul_le_of_le_one_left hd t.2.2⟩

private noncomputable def geo_path {a b : X} {g : ℝ → X}
    (h : IsGeodesicSegment a b g) : Path a b where
  toFun t := g (geo_param (dist a b) dist_nonneg t).val
  continuous_toFun := by
    refine (geo_iso h).continuous.comp (Continuous.subtype_mk ?_ _)
    change Continuous (fun t : J => t.val * dist a b)
    fun_prop
  source' := by change g (0 * dist a b) = a; rw [zero_mul, h.1]
  target' := by change g (1 * dist a b) = b; rw [one_mul, h.2.1]

private lemma geo_path_inj {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g)
    (hab : a ≠ b) : Function.Injective (geo_path h) := by
  intro s t he
  have hst := congrArg Subtype.val ((geo_iso h).injective he)
  change s.val * dist a b = t.val * dist a b at hst
  exact Subtype.ext (mul_right_cancel₀ (dist_ne_zero.mpr hab) hst)

private lemma geo_path_range {a b : X} {g : ℝ → X} (h : IsGeodesicSegment a b g) :
    range (geo_path h) = seg (a := a) (b := b) g := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, (geo_param (dist a b) dist_nonneg t).2, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_cases hz : dist a b = 0
    · have ht0 : t = 0 := by linarith [ht.1, ht.2]
      refine ⟨0, ?_⟩
      change g (0 * dist a b) = g t
      rw [zero_mul, ht0]
    · have hd : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
      refine ⟨⟨t / dist a b, div_nonneg ht.1 hd.le, (div_le_iff₀ hd).mpr ?_⟩, ?_⟩
      · simpa only [one_mul] using ht.2
      · change g (t / dist a b * dist a b) = g t
        rw [div_mul_cancel₀ _ hz]

private lemma symm_inj {a b : X} {p : Path a b} (hp : Function.Injective p) :
    Function.Injective p.symm := by
  intro s t h
  have he := congrArg Subtype.val (hp h)
  change 1 - s.val = 1 - t.val at he
  exact Subtype.ext (by linarith)

private lemma path_arc {a b : X} {p : Path a b} (hp : Function.Injective p) :
    IsArc a b p := ⟨p.continuous, hp, p.source, p.target⟩

private lemma unique_slim (hu : UniqueArc X) : ZeroSlimTriangles X := by
  intro x y z g f k hg hf hk t ht
  by_cases hxy : x = y
  · have ht0 : t = 0 := by simpa [hxy] using ht
    exact Or.inr ⟨dist z x, ⟨dist_nonneg, le_rfl⟩, by rw [ht0, hg.1, hk.2.1]⟩
  obtain ⟨p, hp, hsub⟩ := bridge (Ne.symm hxy) (geo_path hf) (geo_path hk)
    (geo_path_inj hf) (geo_path_inj hk)
  have he := hu y x (Ne.symm hxy) _ _ (path_arc (symm_inj (geo_path_inj hg hxy))) (path_arc hp)
  rw [Path.symm_range, geo_path_range] at he
  rw [geo_path_range, geo_path_range] at hsub
  have hm := hsub (he ▸ (show g t ∈ seg (a := x) (b := y) g from ⟨t, ht, rfl⟩))
  rcases hm with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
  · exact Or.inl ⟨s, hs, h.symm⟩
  · exact Or.inr ⟨s, hs, h.symm⟩

private lemma between_in_connected (h0 : IsZeroHyperbolic X) {C : Set X}
    (hC : IsPreconnected C) {a b p : X} (ha : a ∈ C) (hb : b ∈ C)
    (hbet : dist a p + dist p b = dist a b) : p ∈ C := by
  by_contra hp
  let U : Set X := {z | dist a z < dist a p + dist p z}
  let V : Set X := {z | z ≠ p ∧ dist a p + dist p z ≤ dist a z}
  have hU : IsOpen U := isOpen_lt (continuous_const.dist continuous_id)
    (continuous_const.add (continuous_const.dist continuous_id))
  have hV : IsOpen V := by
    refine Metric.isOpen_iff.mpr ?_
    intro z hz
    obtain ⟨hzp, hz⟩ := hz
    refine ⟨dist p z, dist_pos.mpr hzp.symm, ?_⟩
    intro w hw
    change dist w z < dist p z at hw
    refine ⟨fun h => by subst w; exact (lt_irrefl _) hw, ?_⟩
    rcases le_max_iff.mp (h0 a z w p) with h | h
    · linarith [dist_comm z p, dist_comm w p]
    · exfalso
      linarith [dist_comm z w, dist_nonneg (x := w) (y := p)]
  have hcover : C ⊆ U ∪ V := by
    intro z hz
    exact (lt_or_ge (dist a z) (dist a p + dist p z)).imp id
      (fun h => ⟨fun he => hp (he ▸ hz), h⟩)
  have he : C ∩ (U ∩ V) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (not_le_of_gt hz.2.1) hz.2.2.2
  rcases isPreconnected_iff_subset_of_disjoint.mp hC U V hU hV hcover he with h | h
  · have hh : dist a b < dist a p + dist p b := h hb
    linarith
  · have hh : dist a p + dist p a ≤ dist a a := (h ha).2
    have hne : a ≠ p := fun h => hp (h ▸ ha)
    linarith [dist_self a, dist_pos.mpr hne, dist_comm p a]

private lemma fill_arc {a b : X} {f : J → X} {C : Set X}
    (hf : IsArc a b f) (hC : IsPreconnected C) (hsub : C ⊆ range f)
    (ha : a ∈ C) (hb : b ∈ C) : range f = C := by
  let S := f ⁻¹' C
  have he := (hf.1.isClosedEmbedding hf.2.1).isInducing
  have hS : IsPreconnected S :=
    he.isPreconnected_image.mp (by change IsPreconnected (f '' (f ⁻¹' C)); rwa [image_preimage_eq_of_subset hsub])
  have hR : IsPreconnected (Subtype.val '' S) :=
    hS.image _ continuous_subtype_val.continuousOn
  have hzero : (0 : ℝ) ∈ Subtype.val '' S :=
    ⟨(0 : unitInterval), by
      change f (0 : unitInterval) ∈ C
      rw [show f (0 : unitInterval) = a from hf.2.2.1]
      exact ha, rfl⟩
  have hone : (1 : ℝ) ∈ Subtype.val '' S :=
    ⟨(1 : unitInterval), by
      change f (1 : unitInterval) ∈ C
      rw [show f (1 : unitInterval) = b from hf.2.2.2]
      exact hb, rfl⟩
  apply Subset.antisymm _ hsub
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs, he⟩ := hR.ordConnected.out hzero hone t.2
  have hst : s = t := Subtype.ext he
  exact hst ▸ hs

private lemma hyper_unique (hg : IsGeodesicSpace X) (h0 : IsZeroHyperbolic X) :
    UniqueArc X := by
  intro a b _ f k hf hk
  obtain ⟨g, h⟩ := hg a b
  let C := seg (a := a) (b := b) g
  have hC : IsPreconnected C := isPreconnected_Icc.image _ (geo_cont h)
  have hfill {u : J → X} (hu : IsArc a b u) : range u = C := by
    have : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Icc
    have hconn : IsPreconnected (range u) := isPreconnected_range hu.1
    have ha : a ∈ range u := ⟨0, hu.2.2.1⟩
    have hb : b ∈ range u := ⟨1, hu.2.2.2⟩
    refine fill_arc hu hC ?_ (seg_first h) (seg_last h)
    intro p hp
    exact between_in_connected h0 hconn ha hb (segment_between h hp)
  exact (hfill hf).trans (hfill hk).symm

end Proof
end OMA.S_mo_393459

open OMA.S_mo_393459.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_393459.main := by
  intro X _ hg
  exact ⟨⟨unique_no_circle, no_circle_unique⟩,
    ⟨fun h => unique_slim (no_circle_unique h),
      fun h => unique_no_circle (hyper_unique hg (slim_hyper hg h))⟩,
    ⟨slim_hyper hg, hyper_slim⟩, hyper_tripod hg, hyper_balls hg⟩
