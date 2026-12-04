import OMAStatements.S_mo_397982
open OMA.S_mo_397982

open Filter Set Function BoundedContinuousFunction
open scoped Topology BigOperators

namespace OMA.Mo397982

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

instance : CompleteSpace (Slow G) := slowComplete G

lemma bar_eval_cont (f : Slow G) : Continuous (fun x : Bar G => x f) := by
  exact (WeakDual.eval_continuous f).comp continuous_subtype_val

lemma point_eval (t : G) (f : Slow G) : point G t f = (f : Bounded G) t := by rfl

lemma action_eval (s : G) (x : Bar G) (f : Slow G) :
    onBar G s x f = x (leftPull G s f) := by rfl

lemma action_cont (s : G) : Continuous (onBar G s) := by
  apply continuous_induced_rng.2
  apply WeakDual.continuous_of_continuous_eval
  intro f
  exact bar_eval_cont (leftPull G s f)

lemma action_point (s t : G) : onBar G s (point G t) = point G (s * t) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  rfl

lemma boundary_closed : IsClosed (boundarySet G) := by
  change IsClosed {x : Bar G | ∀ f ∈ vanishingIdeal G, x f = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (bar_eval_cont f) continuous_const

noncomputable def spike (t : G) : Slow G := by
  classical
  let f : Bounded G := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => if x = t then 1 else 0) continuous_of_discreteTopology 1 (by
      intro x
      split <;> simp)
  refine ⟨f, ?_⟩
  intro s
  apply tendsto_const_nhds.congr'
  have h : ∀ᶠ x : G in cofinite, x ≠ t ∧ x ≠ t * s⁻¹ :=
    (eventually_cofinite_ne t).and (eventually_cofinite_ne (t * s⁻¹))
  filter_upwards [h] with x hx
  have hn : x * s ≠ t := fun he => hx.2 (by rw [← he, mul_inv_cancel_right])
  change (0 : ℂ) = (if x = t then 1 else 0) - (if x * s = t then 1 else 0)
  simp [hx.1, hn]

lemma spike_apply (t x : G) [DecidableEq G] :
    (spike t : Bounded G) x = if x = t then 1 else 0 := by
  classical
  by_cases h : x = t <;> simp [spike, h]

lemma spike_vanish (t : G) : spike t ∈ vanishingIdeal G := by
  classical
  change Tendsto (fun x => (spike t : Bounded G) x) cofinite (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cofinite_ne t] with x hx
  simp [spike_apply, hx]

lemma point_of_spike {x : Bar G} {t : G} (h : x (spike t) ≠ 0) : x = point G t := by
  classical
  let hx := WeakDual.CharacterSpace.toAlgHom x
  apply WeakDual.CharacterSpace.equivAlgHom.injective
  apply AlgHom.ext
  intro f
  have hm : f * spike t = algebraMap ℂ (Slow G) ((f : Bounded G) t) * spike t := by
    apply Subtype.ext
    ext y
    change (f : Bounded G) y * (spike t : Bounded G) y =
      (f : Bounded G) t * (spike t : Bounded G) y
    by_cases hy : y = t <;> simp [spike_apply, hy]
  have hh := congrArg hx hm
  simp only [map_mul, AlgHom.commutes] at hh
  have hh' : hx f = (f : Bounded G) t := by
    apply mul_right_cancel₀ (show hx (spike t) ≠ 0 from h)
    simpa using hh
  exact (show x f = (f : Bounded G) t from hh').trans (point_eval t f).symm

lemma point_open (t : G) : IsOpen ({point G t} : Set (Bar G)) := by
  classical
  have he : ({point G t} : Set (Bar G)) = {x | x (spike t) ≠ 0} := by
    ext x
    constructor
    · rintro (rfl : x = point G t)
      simp [point_eval, spike_apply]
    · exact point_of_spike
  rw [he]
  exact (isClosed_eq (bar_eval_cont (spike t)) continuous_const).isOpen_compl

lemma point_injective : Injective (point G) := by
  classical
  intro t u h
  have he := congrArg (fun x : Bar G => x (spike t)) h
  by_contra hn
  simp [point_eval, spike_apply, Ne.symm hn] at he

lemma bar_cases (x : Bar G) : x ∈ boundarySet G ∨ ∃ t, x = point G t := by
  classical
  by_cases h : ∃ t, x (spike t) ≠ 0
  · obtain ⟨t, ht⟩ := h
    exact Or.inr ⟨t, point_of_spike ht⟩
  left
  intro f hf
  by_contra hn
  let L : Slow G →L[ℂ] ℂ := x.val
  let δ : ℝ := ‖x f‖ / (‖L‖ + 1)
  have hd : 0 < δ := div_pos (norm_pos_iff.mpr hn) (by positivity)
  have he : ∀ᶠ t : G in cofinite, ‖(f : Bounded G) t‖ < δ := by
    change Tendsto (fun t => (f : Bounded G) t) cofinite (𝓝 0) at hf
    exact ((continuous_norm.tendsto (0 : ℂ)).comp hf).eventually
      (eventually_lt_nhds (by simpa using hd : ‖(0 : ℂ)‖ < δ))
  have hk : {t : G | ¬ ‖(f : Bounded G) t‖ < δ}.Finite := he
  let K := hk.toFinset
  let g : Slow G := f - ∑ t ∈ K, ((f : Bounded G) t) • spike t
  have hxg : L g = x f := by
    change L (f - ∑ t ∈ K, ((f : Bounded G) t) • spike t) = L f
    simp [map_sum, show ∀ t, L (spike t) = 0 from fun t => not_not.mp (fun ht => h ⟨t, ht⟩)]
  have hg : ‖g‖ ≤ δ := by
    change ‖(g : Bounded G)‖ ≤ δ
    apply (BoundedContinuousFunction.norm_le hd.le).2
    intro t
    let E := WeakDual.CharacterSpace.toAlgHom (point G t)
    change ‖E (f - ∑ u ∈ K, (f : Bounded G) u • spike u)‖ ≤ δ
    rw [map_sub, map_sum]
    simp only [map_smul]
    change ‖(f : Bounded G) t - ∑ u ∈ K, (f : Bounded G) u * (spike u : Bounded G) t‖ ≤ δ
    by_cases ht : t ∈ K
    · rw [Finset.sum_eq_single_of_mem t ht]
      · simp [spike_apply, hd.le]
      · intro u hu hne
        simp [spike_apply, Ne.symm hne]
    · have hsmall : ‖(f : Bounded G) t‖ < δ := by
        simpa [K] using ht
      exact (by rw [Finset.sum_eq_zero (fun u hu => by
        have hne : t ≠ u := fun e => ht (e ▸ hu)
        simp [spike_apply, hne]), sub_zero]; exact hsmall.le)
  have hb := (L.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg L))
  rw [hxg] at hb
  have hδ : δ * (‖L‖ + 1) = ‖x f‖ := div_mul_cancel₀ _ (by positivity)
  nlinarith

lemma point_not_boundary (t : G) : point G t ∉ boundarySet G := by
  classical
  intro h
  have hh := h (spike t) (spike_vanish t)
  simp [point_eval, spike_apply] at hh

lemma compact_points {K : Set (Bar G)} (hK : IsCompact K)
    (h : ∀ x ∈ K, x ∉ boundarySet G) : K.Finite := by
  have hc : K ⊆ ⋃ t : G, ({point G t} : Set (Bar G)) := by
    intro x hx
    obtain hb | ⟨t, rfl⟩ := bar_cases x
    · exact (h x hx hb).elim
    · exact mem_iUnion.mpr ⟨t, rfl⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover _ point_open hc
  apply (T.finite_toSet.image (point G)).subset
  intro x hx
  obtain ⟨t, ht⟩ := mem_iUnion.mp (hT hx)
  obtain ⟨hm, he⟩ := mem_iUnion.mp ht
  exact ⟨t, hm, he.symm⟩

lemma prob_norm (p : Prob G) : ‖p.val‖ = 1 := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < ENNReal.toReal 1)]
  simp only [ENNReal.toReal_one, div_self one_ne_zero, Real.rpow_one]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (p.property.1 _)] using p.property.2.tsum_eq

lemma dirac_value (t u : G) [DecidableEq G] :
    (dirac t).val u = if u = t then 1 else 0 := by
  classical
  by_cases h : u = t
  · subst u
    simp [dirac]
  · simp [dirac, lp.single_apply_ne, h]

lemma translate_dirac (s t : G) : onL1 s (dirac t).val = (dirac (s * t)).val := by
  classical
  apply Subtype.ext
  funext u
  change (dirac t).val (s⁻¹ * u) = (dirac (s * t)).val u
  simp only [dirac_value]
  have he : s⁻¹ * u = t ↔ u = s * t := by
    constructor <;> intro h
    · rw [← h, mul_inv_cancel_left]
    · rw [h, inv_mul_cancel_left]
  simp only [he]

lemma dirac_separated {t u : G} (h : t ≠ u) : 1 ≤ dist (dirac t) (dirac u) := by
  classical
  rw [Subtype.dist_eq (dirac t) (dirac u), dist_eq_norm]
  have hh := lp.norm_apply_le_norm (by simp : (1 : ENNReal) ≠ 0)
    ((dirac t).val - (dirac u).val) t
  change ‖(dirac t).val t - (dirac u).val t‖ ≤ _ at hh
  simpa [dirac_value, h] using hh

lemma finite_of_paste (v : C(Bar G, Prob G)) (hv : ∀ t, v (point G t) = dirac t) :
    Finite G := by
  classical
  have hc : IsCompact (range v) := isCompact_range v.continuous
  obtain ⟨T, hT, hcov⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded (1/3) (by norm_num)
  have hmem (t : G) : ∃ p : T, dirac t ∈ Metric.ball p.val (1/3) := by
    have hh := hcov (show dirac t ∈ range v from ⟨point G t, hv t⟩)
    obtain ⟨p, hp⟩ := mem_iUnion.mp hh
    obtain ⟨hm, he⟩ := mem_iUnion.mp hp
    exact ⟨⟨p, hm⟩, he⟩
  choose q hq using hmem
  letI : Finite T := hT.to_subtype
  apply Finite.of_injective q
  intro t u he
  by_contra hn
  have ht := Metric.mem_ball.mp (hq t)
  have hu := Metric.mem_ball.mp (hq u)
  rw [he] at ht
  have hd := dist_triangle_right (dirac t) (dirac u) (q u).val
  linarith [dirac_separated hn]

noncomputable def mix (p q : Prob G) (a : ℝ) (ha : a ∈ Icc 0 1) : Prob G :=
  ⟨a • p.val + (1-a) • q.val, by
    constructor
    · intro t
      change 0 ≤ a * p.val t + (1-a) * q.val t
      exact add_nonneg (mul_nonneg ha.1 (p.property.1 t))
        (mul_nonneg (sub_nonneg.mpr ha.2) (q.property.1 t))
    · have h := (p.property.2.mul_left a).add (q.property.2.mul_left (1-a))
      have hs : a * 1 + (1-a) * 1 = 1 := by ring
      rw [hs] at h
      exact h⟩

lemma continuous_mix {X : Type*} [TopologicalSpace X] {p q : X → Prob G} {a : X → ℝ}
    (hp : Continuous p) (hq : Continuous q) (ha : Continuous a)
    (hb : ∀ x, a x ∈ Icc 0 1) :
    Continuous (fun x => mix (p x) (q x) (a x) (hb x)) := by
  apply Continuous.subtype_mk
  exact (ha.smul (continuous_subtype_val.comp hp)).add
    ((continuous_const.sub ha).smul (continuous_subtype_val.comp hq))

lemma mix_zero (p q : Prob G) (h : (0 : ℝ) ∈ Icc 0 1) : mix p q 0 h = q := by
  apply Subtype.ext
  change (0 : ℝ) • p.val + (1 - 0 : ℝ) • q.val = _
  simp

lemma mix_one (p q : Prob G) (h : (1 : ℝ) ∈ Icc 0 1) : mix p q 1 h = p := by
  apply Subtype.ext
  change (1 : ℝ) • p.val + (1 - 1 : ℝ) • q.val = _
  simp

lemma mix_close (p q r : Prob G) (a : ℝ) (ha : a ∈ Icc 0 1) {δ : ℝ}
    (hp : ‖p.val - r.val‖ < δ) (hq : ‖q.val - r.val‖ < δ) :
    ‖(mix p q a ha).val - r.val‖ < δ := by
  change ‖a • p.val + (1-a) • q.val - r.val‖ < δ
  have he : a • p.val + (1-a) • q.val - r.val =
      a • (p.val - r.val) + (1-a) • (q.val - r.val) := by
    module
  rw [he]
  apply (norm_add_le _ _).trans_lt
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1,
    abs_of_nonneg (sub_nonneg.mpr ha.2)]
  calc
    _ ≤ a * max ‖p.val - r.val‖ ‖q.val - r.val‖ +
        (1-a) * max ‖p.val - r.val‖ ‖q.val - r.val‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ha.2))
    _ = max ‖p.val - r.val‖ ‖q.val - r.val‖ := by ring
    _ < δ := max_lt hp hq

lemma approx_extend {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {S : Set X} (hS : IsClosed S) (μ : C(S, Prob G)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : C(X, Prob G), ∀ x : S, ‖(u x.val).val - (μ x).val‖ < δ := by
  classical
  have hw (y : S) : ∃ w : C(X, ℝ), (∀ x, w x ∈ Icc 0 1) ∧ w y.val = 1 ∧
      ∀ x : S, w x.val ≠ 0 → ‖(μ y).val - (μ x).val‖ < δ := by
    let B : Set S := {x | δ ≤ ‖(μ y).val - (μ x).val‖}
    have hB : IsClosed B := isClosed_le continuous_const
      (continuous_const.sub (continuous_subtype_val.comp μ.continuous)).norm
    have hc : IsClosed (Subtype.val '' B : Set X) := hS.isClosedEmbedding_subtypeVal.isClosedMap _ hB
    have hd : Disjoint (Subtype.val '' B : Set X) {y.val} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨x, hx, he⟩
      have hh : x = y := Subtype.ext he
      subst x
      exact (not_le_of_gt hδ) (by simpa [B] using hx)
    obtain ⟨w, hw0, hw1, hwI⟩ := exists_continuous_zero_one_of_isClosed hc isClosed_singleton hd
    refine ⟨w, hwI, hw1 rfl, ?_⟩
    intro x h
    by_contra hn
    exact h (hw0 ⟨x, le_of_not_gt hn, rfl⟩)
  choose w hwI hw1 hw0 using hw
  let a (y : S) : C(X, ℝ) := ⟨fun x => min 1 (2 * w y x),
    continuous_const.min (continuous_const.mul (w y).continuous)⟩
  have ha (y : S) (x : X) : a y x ∈ Icc 0 1 := by
    change 0 ≤ min 1 (2 * w y x) ∧ min 1 (2 * w y x) ≤ 1
    exact ⟨le_min (by norm_num) (mul_nonneg (by norm_num) (hwI y x).1), min_le_left _ _⟩
  let U (y : S) : Set X := {x | 1/2 < w y x}
  have hU (y : S) : IsOpen (U y) := isOpen_lt continuous_const (w y).continuous
  have hcover : S ⊆ ⋃ y, U y := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    change 1/2 < w ⟨x, hx⟩ x
    rw [hw1]
    norm_num
  obtain ⟨T, hT⟩ := hS.isCompact.elim_finite_subcover U hU hcover
  have hconstruct (R : Finset S) : ∃ u : C(X, Prob G), ∀ x : S,
      (∃ y ∈ R, x.val ∈ U y) → ‖(u x.val).val - (μ x).val‖ < δ := by
    induction R using Finset.induction_on with
    | empty =>
      exact ⟨ContinuousMap.const X (dirac (1 : G)), fun x ⟨y, hy, _⟩ => (Finset.notMem_empty y hy).elim⟩
    | @insert y R hy ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨⟨fun x => mix (μ y) (u x) (a y x) (ha y x),
        continuous_mix continuous_const u.continuous (a y).continuous (ha y)⟩, ?_⟩
      intro x hx
      change ‖(mix (μ y) (u x.val) (a y x.val) (ha y x.val)).val - (μ x).val‖ < δ
      by_cases he : x.val ∈ U y
      · have hy' : a y x.val = 1 := by
          change min 1 (2 * w y x.val) = 1
          change 1/2 < w y x.val at he
          exact min_eq_left (by linarith)
        have hw' : w y x.val ≠ 0 := by
          change 1/2 < w y x.val at he
          linarith
        simpa [hy', mix_one] using hw0 y x hw'
      · have hprev : ∃ z ∈ R, x.val ∈ U z := by
          obtain ⟨z, hz, hh⟩ := hx
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (he hh).elim
          · exact ⟨z, hz, hh⟩
        by_cases hz : a y x.val = 0
        · simpa [hz, mix_zero] using hu x hprev
        · apply mix_close _ _ _ _ _ _ (hu x hprev)
          apply hw0
          intro h
          apply hz
          change min 1 (2 * w y x.val) = 0
          simp [h]
  obtain ⟨u, hu⟩ := hconstruct T
  refine ⟨u, fun x => hu x ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hT x.property)
  obtain ⟨hm, he⟩ := mem_iUnion.mp hy
  exact ⟨y, hm, he⟩

noncomputable def grow (F K : Finset G) : ℕ → Finset G
  | 0 => K
  | n+1 => by
    classical
    exact grow F K n ∪ F.biUnion (fun s =>
      (grow F K n).image (fun t => s * t) ∪ (grow F K n).image (fun t => s⁻¹ * t))

lemma grow_mono (F K : Finset G) : Monotone (grow F K) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  exact Finset.subset_union_left

lemma grow_step {F K : Finset G} {s t : G} (hs : s ∈ F) {n : ℕ} (ht : t ∈ grow F K n) :
    s * t ∈ grow F K (n+1) := by
  classical
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)⟩

lemma grow_step_inv {F K : Finset G} {s t : G} (hs : s ∈ F) {n : ℕ}
    (ht : t ∈ grow F K n) : s⁻¹ * t ∈ grow F K (n+1) := by
  classical
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩

def pts (K : Finset G) : Set (Bar G) := point G '' (K : Set G)

lemma pts_closed (K : Finset G) : IsClosed (pts K) :=
  (K.finite_toSet.image _).isClosed

lemma pts_open (K : Finset G) : IsOpen (pts K) := by
  have he : pts K = ⋃ t ∈ K, ({point G t} : Set (Bar G)) := by
    ext x
    simp [pts, eq_comm]
  rw [he]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ => point_open t

lemma mem_pts (K : Finset G) (t : G) : point G t ∈ pts K ↔ t ∈ K := by
  constructor
  · rintro ⟨u, hu, he⟩
    rwa [← point_injective he]
  · intro ht
    exact ⟨t, ht, rfl⟩

noncomputable def flag (K : Finset G) (x : Bar G) : ℝ := by
  classical
  exact if x ∈ pts K then 1 else 0

lemma flag_cont (K : Finset G) : Continuous (flag K) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ pts K
  · apply (continuousAt_const (y := (1 : ℝ))).congr
    filter_upwards [(pts_open K).mem_nhds hx] with y hy
    exact (if_pos hy).symm
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(pts_closed K).isOpen_compl.mem_nhds hx] with y hy
    exact (if_neg hy).symm

lemma flag_bounds (K : Finset G) (x : Bar G) : flag K x ∈ Icc 0 1 := by
  classical
  unfold flag
  split <;> norm_num

noncomputable def cutoff (F K : Finset G) (N : ℕ) (x : Bar G) : ℝ :=
  (∑ n ∈ Finset.range N, flag (grow F K n) x) / N

lemma cutoff_cont (F K : Finset G) (N : ℕ) : Continuous (cutoff F K N) :=
  (continuous_finsetSum _ (fun n _ => flag_cont (grow F K n))).div_const _

lemma cutoff_bounds (F K : Finset G) (N : ℕ) (x : Bar G) :
    cutoff F K N x ∈ Icc 0 1 := by
  unfold cutoff
  refine ⟨div_nonneg (Finset.sum_nonneg fun n _ => (flag_bounds _ _).1) (by positivity), ?_⟩
  by_cases hn : N = 0
  · simp [hn]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
    simpa using (Finset.sum_le_sum (s := Finset.range N)
      (g := fun _ => (1 : ℝ)) fun n _ => (flag_bounds (grow F K n) x).2)

lemma cutoff_one {F K : Finset G} {N : ℕ} (hN : N ≠ 0) {t : G} (ht : t ∈ K) :
    cutoff F K N (point G t) = 1 := by
  classical
  have hf (n : ℕ) : flag (grow F K n) (point G t) = 1 :=
    if_pos ((mem_pts _ _).2 (grow_mono F K (Nat.zero_le n) ht))
  simp [cutoff, hf, hN]

lemma cutoff_zero {F K : Finset G} {N : ℕ} {x : Bar G} (hx : x ∉ pts (grow F K N)) :
    cutoff F K N x = 0 := by
  classical
  unfold cutoff
  rw [Finset.sum_eq_zero, zero_div]
  intro n hn
  apply if_neg
  rintro ⟨t, ht, rfl⟩
  exact hx ⟨t, grow_mono F K (Nat.le_of_lt (Finset.mem_range.mp hn)) ht, rfl⟩

lemma sum_shift (f : ℕ → ℝ) (N : ℕ) (h0 : 0 ≤ f 0) (hN : f N ≤ 1) :
    (∑ i ∈ Finset.range N, f (i+1)) ≤ (∑ i ∈ Finset.range N, f i) + 1 := by
  have he := (Finset.sum_range_succ f N).symm.trans (Finset.sum_range_succ' f N)
  linarith

lemma cutoff_diff {F K : Finset G} {N : ℕ} (hN : N ≠ 0)
    {s : G} (hs : s ∈ F) (t : G) :
    |cutoff F K N (point G t) - cutoff F K N (point G (s*t))| ≤ 1/(N : ℝ) := by
  classical
  let f n := flag (grow F K n) (point G t)
  let g n := flag (grow F K n) (point G (s*t))
  have hfg (n : ℕ) : f n ≤ g (n+1) := by
    by_cases h : t ∈ grow F K n
    · have h' := grow_step hs h
      simp [f, g, flag, mem_pts, h, h']
    · simpa only [f, g, flag, mem_pts, if_neg h] using (flag_bounds (grow F K (n+1)) (point G (s*t))).1
  have hgf (n : ℕ) : g n ≤ f (n+1) := by
    by_cases h : s*t ∈ grow F K n
    · have h' : t ∈ grow F K (n+1) := by simpa using grow_step_inv hs h
      simp [f, g, flag, mem_pts, h, h']
    · simpa only [f, g, flag, mem_pts, if_neg h] using (flag_bounds (grow F K (n+1)) (point G t)).1
  have hab := (Finset.sum_le_sum (s := Finset.range N) fun n _ => hfg n).trans
    (sum_shift g N (flag_bounds _ _).1 (flag_bounds _ _).2)
  have hba := (Finset.sum_le_sum (s := Finset.range N) fun n _ => hgf n).trans
    (sum_shift f N (flag_bounds _ _).1 (flag_bounds _ _).2)
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  change |(∑ i ∈ Finset.range N, f i) / N - (∑ i ∈ Finset.range N, g i) / N| ≤ 1 / N
  rw [← sub_div, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn.le

noncomputable def qpoint (x : Bar G) : Prob G :=
  dirac (Function.invFun (point G) x)

lemma qpoint_apply (t : G) : qpoint (point G t) = dirac t := by
  unfold qpoint
  rw [Function.leftInverse_invFun point_injective t]

lemma continuousAt_point {Y : Type*} [TopologicalSpace Y] (f : Bar G → Y) (t : G) :
    ContinuousAt f (point G t) := by
  apply (continuousAt_const (y := f (point G t))).congr
  filter_upwards [(point_open t).mem_nhds (Set.mem_singleton _)] with y hy
  rw [Set.mem_singleton_iff.mp hy]

lemma prob_sub_le (p q : Prob G) : ‖p.val - q.val‖ ≤ 2 := by
  simpa only [prob_norm, one_add_one_eq_two] using norm_sub_le p.val q.val

lemma amenable_extend (h : Amenable (onBoundary G)) : Amenable (onBar G) := by
  classical
  intro F ε hε
  obtain ⟨μ, hμ⟩ := h F (ε/4) (by positivity)
  obtain ⟨u, hu⟩ := approx_extend boundary_closed μ (ε/8) (by positivity)
  let err (s : G) (x : Bar G) := ‖onL1 s (u x).val - (u (onBar G s x)).val‖
  let D : Set (Bar G) := {x | ∀ s ∈ F, err s x < ε/2}
  have hD : IsOpen D := by
    have hEq : D = ⋂ s ∈ F, {x | err s x < ε/2} := by
      ext x
      simp [D]
    rw [hEq]
    apply isOpen_biInter_finset
    intro s hs
    exact isOpen_lt (((onL1 s).continuous.comp
      (continuous_subtype_val.comp u.continuous)).sub
        (continuous_subtype_val.comp (u.continuous.comp (action_cont s)))).norm continuous_const
  have hb (x : Boundary G) : x.val ∈ D := by
    intro s hs
    let y := onBoundary G s x
    have hex : ‖onL1 s ((u x.val).val - (μ x).val)‖ < ε/8 := by
      rw [LinearIsometry.norm_map]
      exact hu x
    have hey : ‖(μ y).val - (u y.val).val‖ < ε/8 := by
      rw [norm_sub_rev]
      exact hu y
    have he := hμ s hs x
    change ‖onL1 s (μ x).val - (μ y).val‖ < ε/4 at he
    change ‖onL1 s (u x.val).val - (u y.val).val‖ < ε/2
    have heq : onL1 s (u x.val).val - (u y.val).val =
        (onL1 s ((u x.val).val - (μ x).val) +
          (onL1 s (μ x).val - (μ y).val)) + ((μ y).val - (u y.val).val) := by
      rw [map_sub]
      abel
    rw [heq]
    have hn := (norm_add_le
      (onL1 s ((u x.val).val - (μ x).val) + (onL1 s (μ x).val - (μ y).val))
      ((μ y).val - (u y.val).val)).trans (add_le_add
        (norm_add_le (onL1 s ((u x.val).val - (μ x).val)) (onL1 s (μ x).val - (μ y).val)) le_rfl)
    linarith
  have hc : Dᶜ.Finite := compact_points hD.isClosed_compl.isCompact
    (fun x hx hxb => hx (hb ⟨x, hxb⟩))
  have hk : (point G ⁻¹' Dᶜ).Finite := by
    apply Set.Finite.of_finite_image _ point_injective.injOn
    exact hc.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht)
  let K := hk.toFinset
  obtain ⟨N, hN⟩ := exists_nat_gt (4/ε)
  have hn : (0 : ℝ) < N := (by positivity : 0 < 4/ε).trans hN
  have hn' : N ≠ 0 := by exact_mod_cast hn.ne'
  have hsmall : 2 * (1/(N : ℝ)) < ε/2 := by
    have hh := (div_lt_iff₀ hε).mp hN
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hn).2
    nlinarith
  let a := cutoff F K N
  let ha (x : Bar G) := cutoff_bounds F K N x
  let v (x : Bar G) := mix (qpoint x) (u x) (a x) (ha x)
  have hv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ pts (grow F K N)
    · obtain ⟨t, ht, rfl⟩ := hx
      exact continuousAt_point v t
    · apply u.continuous.continuousAt.congr
      filter_upwards [(pts_closed (grow F K N)).isOpen_compl.mem_nhds hx] with y hy
      have hz : a y = 0 := cutoff_zero hy
      have hh := mix_zero (qpoint y) (u y) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      simpa [v, hz] using hh.symm
  refine ⟨⟨v, hv⟩, ?_⟩
  intro s hs x
  change ‖onL1 s (v x).val - (v (onBar G s x)).val‖ < ε
  have hvb (x : Boundary G) : v x.val = u x.val := by
    have hx : x.val ∉ pts (grow F K N) := by
      rintro ⟨t, ht, he⟩
      exact point_not_boundary t (he ▸ x.property)
    have hz : a x.val = 0 := cutoff_zero hx
    simp [v, hz, mix_zero]
  obtain hx | ⟨t, rfl⟩ := bar_cases x
  · let z : Boundary G := ⟨x, hx⟩
    change ‖onL1 s (v z.val).val - (v (onBoundary G s z).val).val‖ < ε
    rw [hvb, hvb]
    exact (hb z s hs).trans (by linarith)
  · rw [action_point]
    let b := a (point G t)
    let c := a (point G (s*t))
    let P := (u (point G t)).val
    let Q := (u (point G (s*t))).val
    let R := (dirac (s*t)).val
    have heq : onL1 s (v (point G t)).val - (v (point G (s*t))).val =
        (1-b) • (onL1 s P - Q) + (b-c) • (R-Q) := by
      change onL1 s (b • (qpoint (point G t)).val + (1-b) • P) -
        (c • (qpoint (point G (s*t))).val + (1-c) • Q) = _
      simp only [qpoint_apply, map_add, map_smul, translate_dirac]
      change b • R + (1-b) • onL1 s P - (c • R + (1-c) • Q) = _
      module
    rw [heq]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (ha _).2)]
    have ht : (1-b) * ‖onL1 s P - Q‖ ≤ ε/2 := by
      by_cases hg : point G t ∈ D
      · have hh := hg s hs
        change ‖onL1 s P - (u (onBar G s (point G t))).val‖ < ε/2 at hh
        rw [action_point] at hh
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(ha (point G t)).1])).trans hh.le
      · have htk : t ∈ K := hk.mem_toFinset.mpr hg
        have hbt : b = 1 := cutoff_one hn' htk
        rw [hbt, sub_self, zero_mul]
        positivity
    have ht' : |b-c| * ‖R-Q‖ ≤ (1/(N : ℝ)) * 2 :=
      mul_le_mul (cutoff_diff hn' hs t) (prob_sub_le _ _) (norm_nonneg _) (by positivity)
    linarith

lemma finite_paste [Finite G] (μ : C(Boundary G, Prob G)) :
    ∃ v : C(Bar G, Prob G), (∀ t : G, v (point G t) = dirac t) ∧
      (∀ x : Boundary G, v x.val = μ x) := by
  have h1 : (1 : Slow G) ∈ vanishingIdeal G := by
    change Tendsto (fun t : G => (1 : ℂ)) cofinite (𝓝 0)
    simp
  have hempty (x : Boundary G) : False := by
    have h := x.property 1 h1
    have hm := (WeakDual.CharacterSpace.toAlgHom x.val).map_one
    exact one_ne_zero (hm.symm.trans h)
  refine ⟨⟨qpoint, continuous_iff_continuousAt.mpr ?_⟩, qpoint_apply, fun x => (hempty x).elim⟩
  intro x
  obtain hx | ⟨t, rfl⟩ := bar_cases x
  · exact (hempty ⟨x, hx⟩).elim
  · exact continuousAt_point qpoint t

end OMA.Mo397982

open OMA.Mo397982

theorem OMA.solution : type_of% @OMA.S_mo_397982.main := by
  intro G _ _ _ _
  constructor
  · constructor
    · exact amenable_extend
    · intro h F ε hε
      obtain ⟨u, hu⟩ := h F ε hε
      exact ⟨⟨fun x => u x.val, u.continuous.comp continuous_subtype_val⟩,
        fun s hs x => hu s hs x.val⟩
  · intro μ
    constructor
    · rintro ⟨v, hv, _⟩
      exact finite_of_paste v hv
    · intro hf
      exact finite_paste μ
