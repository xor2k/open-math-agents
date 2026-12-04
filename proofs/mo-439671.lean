import OMAStatements.S_mo_439671
open OMA.S_mo_439671
open Set Filter
open scoped Topology

namespace OMA.Transport

lemma chart_eventually {X Y : Type*} [TopologicalSpace X] {U : Set X} {f : X → Y}
    (hu : IsOpen U) (hf : LocallyConstantOn f U) (x : U) :
    ∀ᶠ z in 𝓝 x.val, f z = f x.val := by
  have t := (IsLocallyConstant.iff_eventually_eq _).mp hf x
  rwa [← hu.nhdsWithin_eq x.property, ← map_nhds_subtype_val, eventually_map]

lemma chart_locallyConstant {X Y : Type*} [TopologicalSpace X] {U : Set X} {f : X → Y}
    (hf : ∀ x ∈ U, ∀ᶠ z in 𝓝 x, f z = f x) : LocallyConstantOn f U := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  exact continuous_subtype_val.continuousAt.eventually (hf x.val x.property)

lemma open_rectangle {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set (X × Y)} (hS : IsOpen S) {x : X} {y : Y} (h : (x,y) ∈ S) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ U ×ˢ V ⊆ S := by
  have hh := hS.mem_nhds h
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hh
  obtain ⟨U, hU, V, hV, hsub⟩ := hh
  obtain ⟨U', h1, h2, h3⟩ := mem_nhds_iff.mp hU
  obtain ⟨V', h4, h5, h6⟩ := mem_nhds_iff.mp hV
  exact ⟨U', h2, h3, V', h5, h6, (Set.prod_mono h1 h4).trans hsub⟩

lemma open_interval (V : Set ℝ) (hv : IsOpen V) (x : ℝ) (hx : x ∈ V) :
    ∃ l r, l < x ∧ x < r ∧ Ioo l r ⊆ V := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hv x hx
  refine ⟨x - ε, x + ε, by linarith, by linarith, ?_⟩
  intro y hy
  exact hsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)

section

variable {B H ι X Y : Type*} [TopologicalSpace B] [Group H]
  [TopologicalSpace X] [TopologicalSpace Y]

def Parallel (E : ParallelAtlas B H ι) (p : X → B) (f : X → H) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ i, p x ∈ E.baseSet i →
    ∀ᶠ y in 𝓝 x, E.transition (E.indexAt (p y)) i (p y) * f y =
      E.transition (E.indexAt (p x)) i (p x) * f x

lemma Parallel.comp {E : ParallelAtlas B H ι} {p : X → B} {f : X → H}
    {S : Set X} {q : Y → X} {T : Set Y}
    (hf : Parallel E p f S) (hq : Continuous q) (hT : MapsTo q T S) :
    Parallel E (p ∘ q) (f ∘ q) T := by
  intro x hx i hi
  exact hq.continuousAt.eventually (hf (q x) (hT hx) i hi)

lemma Parallel.congrAt {E : ParallelAtlas B H ι} {p : X → B} {f g : X → H}
    {S : Set X} (hf : Parallel E p f S) {x : X} (hx : x ∈ S)
    (he : ∀ᶠ y in 𝓝 x, g y = f y) (i : ι) (hi : p x ∈ E.baseSet i) :
    ∀ᶠ y in 𝓝 x,
      E.transition (E.indexAt (p y)) i (p y) * g y =
        E.transition (E.indexAt (p x)) i (p x) * g x := by
  have hex := he.self_of_nhds
  filter_upwards [he, hf x hx i hi] with y hy hy'
  rw [hy, hex, hy']

lemma Parallel.eq_on {E : ParallelAtlas B H ι} {p : X → B} {f g : X → H}
    {S : Set X} (hf : Parallel E p f S) (hg : Parallel E p g S)
    (hS : IsPreconnected S) {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (he : f a = g a) : f b = g b := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hl : LocallyConstantOn (fun x => (f x)⁻¹ * g x) S := by
    apply chart_locallyConstant
    intro x hx
    let i := E.indexAt (p x)
    have hi := E.mem_baseSet_at (p x)
    filter_upwards [hf x hx i hi, hg x hx i hi] with y hy hz
    calc
      (f y)⁻¹ * g y =
          (E.transition (E.indexAt (p y)) i (p y) * f y)⁻¹ *
            (E.transition (E.indexAt (p y)) i (p y) * g y) := by group
      _ = (f x)⁻¹ * g x := by rw [hy, hz]; group
  have hh := IsLocallyConstant.apply_eq_of_preconnectedSpace hl
    (⟨b, hb⟩ : S) (⟨a, ha⟩ : S)
  change (f b)⁻¹ * g b = (f a)⁻¹ * g a at hh
  rw [he, inv_mul_cancel] at hh
  simpa using congrArg (fun z => f b * z) hh.symm

def constantFrame (E : ParallelAtlas B H ι) (p : X → B) (j : ι) (c : H) (x : X) : H :=
  (E.transition (E.indexAt (p x)) j (p x))⁻¹ * c

lemma constantFrame_coord {Z : Type*} (E : ParallelAtlas B H ι) (p : Z → B) (i j : ι)
    (c : H) (x : Z) (hi : p x ∈ E.baseSet i) (hj : p x ∈ E.baseSet j) :
    E.transition (E.indexAt (p x)) i (p x) * constantFrame E p j c x =
      E.transition j i (p x) * c := by
  unfold constantFrame
  rw [← E.transition_comp (E.indexAt (p x)) j i (p x) (E.mem_baseSet_at _) hj hi]
  group

lemma constantFrame_parallel (E : ParallelAtlas B H ι) {p : X → B}
    (hp : Continuous p) (j : ι) (c : H) :
    Parallel E p (constantFrame E p j c) (p ⁻¹' E.baseSet j) := by
  intro x hx i hi
  have ho := (E.isOpen_baseSet j).inter (E.isOpen_baseSet i)
  have he := hp.continuousAt.eventually
    (chart_eventually ho (E.locallyConstant_transition j i) ⟨p x, hx, hi⟩)
  have hm := hp.continuousAt.eventually (ho.mem_nhds (show p x ∈ _ from ⟨hx, hi⟩))
  filter_upwards [he, hm] with y hy hy'
  rw [constantFrame_coord E p i j c y hy'.2 hy'.1,
    constantFrame_coord E p i j c x hi hx, hy]

end

section

variable {B H ι : Type*} [TopologicalSpace B] [Group H]

def Reach (E : ParallelAtlas B H ι) (p : B × ℝ → B) (x : B) (t : ℝ) : Prop :=
  ∃ (r : ℝ) (U : Set B) (f : B × ℝ → H),
    t < r ∧ 0 < r ∧ IsOpen U ∧ x ∈ U ∧
      Parallel E p f (U ×ˢ Iio r) ∧ ∀ y ∈ U, f (y, 0) = 1

lemma reach_extend (E : ParallelAtlas B H ι) {p : B × ℝ → B}
    (hp : Continuous p) {x : B} {U : Set B} (ho : IsOpen U) (hx : x ∈ U)
    {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (j : ι)
    (hj : U ×ˢ Ioo l r ⊆ p ⁻¹' E.baseSet j)
    {t : ℝ} (ht : l < t) (h : Reach E p x t) :
    ∀ v < r, Reach E p x v := by
  classical
  obtain ⟨R, W, f, htR, hR, hW, hxW, hf, hf0⟩ := h
  let s := (l + min R r) / 2
  have hls : l < s := by
    dsimp [s]
    have := lt_min (ht.trans htR) hlr
    linarith
  have hsmin : s < min R r := by
    dsimp [s]
    have := lt_min (ht.trans htR) hlr
    linarith
  have hsR := hsmin.trans_le (min_le_left _ _)
  have hsr := hsmin.trans_le (min_le_right _ _)
  let c := E.transition (E.indexAt (p (x, s))) j (p (x, s)) * f (x, s)
  let g := constantFrame E p j c
  have he := hf (x, s) ⟨hxW, hsR⟩ j (hj ⟨hx, hls, hsr⟩)
  have hc : Continuous (fun y : B => (y, s)) := continuous_id.prodMk continuous_const
  have he' := hc.continuousAt.eventually he
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.mp
    (show {y : B | E.transition (E.indexAt (p (y, s))) j (p (y, s)) * f (y, s) = c}
      ∈ 𝓝 x from he')
  let A := (U ∩ W) ∩ V
  have hA : IsOpen A := (ho.inter hW).inter hV
  have hxA : x ∈ A := ⟨⟨hx, hxW⟩, hxV⟩
  have hg := constantFrame_parallel E hp j c
  have hagree (y : B) (hy : y ∈ A) (u : ℝ) (hu : l < u) (huR : u < R)
      (hur : u < r) : f (y,u) = g (y,u) := by
    let q := fun z : ℝ => (y, z)
    have hq : Continuous q := continuous_const.prodMk continuous_id
    have ha : MapsTo q (Ioo l (min R r)) (W ×ˢ Iio R) :=
      fun z hz => ⟨hy.1.2, hz.2.trans_le (min_le_left _ _)⟩
    have hb : MapsTo q (Ioo l (min R r)) (p ⁻¹' E.baseSet j) :=
      fun z hz => hj ⟨hy.1.1, hz.1, hz.2.trans_le (min_le_right _ _)⟩
    apply Parallel.eq_on (hf.comp hq ha) (hg.comp hq hb) isPreconnected_Ioo
      (a := s) (b := u) ⟨hls, hsmin⟩ ⟨hu, lt_min huR hur⟩
    change f (y,s) = g (y,s)
    have heq := hVsub hy.2
    change E.transition (E.indexAt (p (y,s))) j (p (y,s)) * f (y,s) = c at heq
    simp [g, constantFrame, ← heq]
  let F : B × ℝ → H := fun z => if z.2 < R then f z else g z
  intro v hv
  refine ⟨r, A, F, hv, hl.trans_lt hlr, hA, hxA, ?_, ?_⟩
  · intro z hz i hi
    by_cases hzR : z.2 < R
    · have hmem : ∀ᶠ u in 𝓝 z, u.2 < R :=
        (isOpen_Iio.preimage continuous_snd).mem_nhds hzR
      apply hf.congrAt (show z ∈ W ×ˢ Iio R from ⟨hz.1.1.2, hzR⟩) ?_ i hi
      filter_upwards [hmem] with u hu
      exact if_pos hu
    · have hmem : ∀ᶠ u in 𝓝 z, u ∈ A ×ˢ Ioo l r :=
        (hA.prod isOpen_Ioo).mem_nhds ⟨hz.1, (ht.trans htR).trans_le (le_of_not_gt hzR), hz.2⟩
      apply hg.congrAt (hj ⟨hz.1.1.1, (ht.trans htR).trans_le (le_of_not_gt hzR), hz.2⟩)
        ?_ i hi
      filter_upwards [hmem] with u hu
      change (if u.2 < R then f u else g u) = g u
      split_ifs with h
      · exact hagree u.1 hu.1 u.2 hu.2.1 h hu.2.2
      · rfl
  · intro y hy
    change (if (0 : ℝ) < R then f (y, 0) else g (y, 0)) = 1
    rw [if_pos hR]
    exact hf0 y hy.1.2

lemma reach_all (E : ParallelAtlas B H ι) {p : B × ℝ → B}
    (hp : Continuous p) (o x : B) (hzero : ∀ y t, t ≤ 0 → p (y,t) = o) :
    ∀ t, Reach E p x t := by
  have rect (t : ℝ) :
      ∃ (U : Set B) (l r : ℝ), IsOpen U ∧ x ∈ U ∧ l < t ∧ t < r ∧
        U ×ˢ Ioo l r ⊆ p ⁻¹' E.baseSet (E.indexAt (p (x,t))) := by
    obtain ⟨U, hU, hx, V, hV, ht, hsub⟩ :=
      open_rectangle ((E.isOpen_baseSet _).preimage hp) (E.mem_baseSet_at (p (x,t)))
    obtain ⟨l, r, hl, hr, hvr⟩ := open_interval V hV t ht
    exact ⟨U, l, r, hU, hx, hl, hr, (Set.prod_mono (subset_refl _) hvr).trans hsub⟩
  have hstart : ∀ t ≤ 0, Reach E p x t := by
    intro t ht
    obtain ⟨U, l, r, hU, hx, hl, hr, hsub⟩ := rect 0
    rw [hzero x 0 le_rfl] at hsub
    let j := E.indexAt o
    let f := constantFrame E p j 1
    refine ⟨r, U, f, ht.trans_lt hr, hr, hU, hx, ?_, ?_⟩
    · intro z hz i hi
      apply constantFrame_parallel E hp j 1 z ?_ i hi
      change p z ∈ E.baseSet j
      by_cases hh : z.2 ≤ 0
      · rw [show p z = o from hzero z.1 z.2 hh]
        exact E.mem_baseSet_at o
      · exact hsub ⟨hz.1, hl.trans (lt_of_not_ge hh), hz.2⟩
    · intro y hy
      simp [f, j, constantFrame, hzero y 0 le_rfl, E.transition_self _ _ (E.mem_baseSet_at o)]
  let S : Set ℝ := {t | Reach E p x t}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨r, U, f, hj, hr, hU, hx, hf, hf0⟩ := (show Reach E p x t from ht)
    apply Filter.mem_of_superset (isOpen_Iio.mem_nhds hj)
    intro v hv
    exact ⟨r, U, f, hv, hr, hU, hx, hf, hf0⟩
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have ht0 : 0 < t := lt_of_not_ge (fun h => ht (hstart t h))
    obtain ⟨U, l, r, hU, hx, hl, hr, hsub⟩ := rect t
    have hlt : max 0 l < t := max_lt ht0 hl
    apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show t ∈ Ioo (max 0 l) r from ⟨hlt, hr⟩))
    intro v hv hv'
    apply ht
    have hsub' : U ×ˢ Ioo (max 0 l) r ⊆ p ⁻¹' E.baseSet (E.indexAt (p (x,t))) := by
      intro z hz
      exact hsub ⟨hz.1, (le_max_right 0 l).trans_lt hz.2.1, hz.2.2⟩
    exact reach_extend E hp hU hx (le_max_left 0 l) (hlt.trans hr) _ hsub' hv.1 hv' t hr
  have hall : S = univ := (show IsClopen S from ⟨isOpen_compl_iff.mp hc, ho⟩).eq_univ
    ⟨0, hstart 0 le_rfl⟩
  intro t
  show t ∈ S
  rw [hall]
  exact mem_univ t

lemma global_frame (E : ParallelAtlas B H ι) {p : B × ℝ → B}
    (hp : Continuous p) (o : B) (hzero : ∀ y t, t ≤ 0 → p (y,t) = o)
    (hone : ∀ y, p (y,1) = y) :
    ∃ frame : B → H, ∀ i, LocallyConstantOn (frameInChart E frame i) (E.baseSet i) := by
  classical
  have h (x : B) := reach_all E hp o x hzero 1
  choose r U f hr hr0 hU hx hf hf0 using h
  let frame : B → H := fun y => f y (y,1)
  have heq (x y : B) (hy : y ∈ U x) : frame y = f x (y,1) := by
    let q := fun t : ℝ => (y,t)
    have hq : Continuous q := continuous_const.prodMk continuous_id
    have h₁ : MapsTo q (Iio (min (r y) (r x))) (U y ×ˢ Iio (r y)) :=
      fun t ht => ⟨hx y, (show t < min (r y) (r x) from ht).trans_le (min_le_left _ _)⟩
    have h₂ : MapsTo q (Iio (min (r y) (r x))) (U x ×ˢ Iio (r x)) :=
      fun t ht => ⟨hy, (show t < min (r y) (r x) from ht).trans_le (min_le_right _ _)⟩
    apply Parallel.eq_on ((hf y).comp hq h₁) ((hf x).comp hq h₂) isPreconnected_Iio
      (a := 0) (b := 1) (lt_min (hr0 y) (hr0 x)) (lt_min (hr y) (hr x))
    exact (hf0 y y (hx y)).trans (hf0 x y hy).symm
  refine ⟨frame, fun i => chart_locallyConstant ?_⟩
  intro x hxi
  have hc : Continuous (fun y : B => (y, (1 : ℝ))) := continuous_id.prodMk continuous_const
  have hh := hc.continuousAt.eventually
    (hf x (x,1) ⟨hx x, hr x⟩ i (by rwa [hone]))
  filter_upwards [hh, (hU x).mem_nhds (hx x)] with y hy hy'
  simpa only [frameInChart, Function.comp_apply, heq x y hy', heq x x (hx x), hone] using hy

end

section

variable {d : ℕ}

def center (d : ℕ) : Ball d :=
  ⟨0, by simp [Metric.mem_ball]⟩

noncomputable def radial (z : Ball d × ℝ) : Ball d :=
  ⟨max 0 (min 1 z.2) • z.1.val, by
    have hz : ‖z.1.val‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using z.1.property
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_max_left _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans_lt hz⟩

lemma continuous_radial : Continuous (radial (d := d)) := by
  apply Continuous.subtype_mk
  exact (continuous_const.max (continuous_const.min continuous_snd)).smul
    (continuous_subtype_val.comp continuous_fst)

lemma radial_zero (y : Ball d) (t : ℝ) (ht : t ≤ 0) : radial (y,t) = center d := by
  apply Subtype.ext
  change max 0 (min 1 t) • y.val = 0
  rw [max_eq_left ((min_le_right 1 t).trans ht), zero_smul]

lemma radial_one (y : Ball d) : radial (y,1) = y := by
  apply Subtype.ext
  change max 0 (min 1 (1 : ℝ)) • y.val = y.val
  simp

lemma continuous_rotate (g : SpecialOrthogonal d) : Continuous (rotate g) := by
  apply Continuous.subtype_mk
  exact (rotationIsometry g).continuous.comp continuous_subtype_val

lemma rotate_center (g : SpecialOrthogonal d) : rotate g (center d) = center d := by
  apply Subtype.ext
  change rotationIsometry g 0 = 0
  exact map_zero _

variable {H ι : Type*} [Group H] {G : Subgroup (SpecialOrthogonal d)}
  {E : ParallelAtlas (Ball d) H ι}

lemma equivariant (a : InvariantAction G E) : EquivariantTrivialization a := by
  classical
  obtain ⟨f, hf⟩ := global_frame E continuous_radial (center d) radial_zero radial_one
  let o := center d
  let ρ : G →* H :=
    { toFun := fun g => (f o)⁻¹ * a.fiberMap g o * f o
      map_one' := by simp [a.one_fiberMap]
      map_mul' := by
        intro g h
        rw [a.mul_fiberMap, show rotate h.val o = o from rotate_center h.val]
        group }
  refine ⟨ρ, f, hf, ?_⟩
  intro g x
  let b := rotate g.val
  let F : Ball d → H := fun y => (f (b y))⁻¹ * a.fiberMap g y * f y
  have hF : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    let i := E.indexAt y
    let j := E.indexAt (b y)
    have hi : y ∈ E.baseSet i := E.mem_baseSet_at _
    have hj : b y ∈ E.baseSet j := E.mem_baseSet_at _
    have h₁ := chart_eventually (E.isOpen_baseSet i) (hf i) ⟨y, hi⟩
    have h₂ := (continuous_rotate g.val).continuousAt.eventually
      (chart_eventually (E.isOpen_baseSet j) (hf j) ⟨b y, hj⟩)
    have h₃ := chart_eventually
      ((E.isOpen_baseSet i).inter ((E.isOpen_baseSet j).preimage (continuous_rotate g.val)))
      (a.preserves_connection g i j) ⟨y, hi, hj⟩
    have he (z : Ball d) :
        F z = (frameInChart E f j (b z))⁻¹ *
          actionInCharts E b (a.fiberMap g) i j z * frameInChart E f i z := by
      unfold F actionInCharts frameInChart
      group
    filter_upwards [h₁, h₂, h₃] with z hz₁ hz₂ hz₃
    change frameInChart E f j (b z) = frameInChart E f j (b y) at hz₂
    change actionInCharts E b (a.fiberMap g) i j z =
      actionInCharts E b (a.fiberMap g) i j y at hz₃
    rw [he z, he y, hz₁, hz₂, hz₃]
  letI : PreconnectedSpace (Ball d) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : Ambient d) 1).isPreconnected
  have he := hF.apply_eq_of_preconnectedSpace x o
  have hρ : F o = ρ g := by
    change (f (rotate g.val o))⁻¹ * a.fiberMap g o * f o = _
    rw [show rotate g.val o = o from rotate_center g.val]
    rfl
  have hx : (f (b x))⁻¹ * a.fiberMap g x * f x = ρ g := he.trans hρ
  calc
    a.fiberMap g x * f x = f (b x) * ((f (b x))⁻¹ * a.fiberMap g x * f x) := by group
    _ = f (rotate g.val x) * ρ g := by rw [hx]

end

end OMA.Transport

theorem OMA.solution : type_of% @OMA.S_mo_439671.main := by
  intro d G hG
  constructor
  · intro r ι E a
    exact OMA.Transport.equivariant a
  · intro r ι E a
    exact OMA.Transport.equivariant a
