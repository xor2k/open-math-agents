import OMAStatements.S_mo_158059

open scoped Manifold ContDiff ContinuousMap
open Filter Topology Set Metric OMA.S_mo_158059

noncomputable section
namespace OMA_Helpers

variable {X : Type} [TopologicalSpace X] {f : X → ℝ}

-- Locally, all points strictly above the level join up, and they approach x.
def Good (f : X → ℝ) (x : X) : Prop :=
  x ∈ closure {z | f x < f z} ∧
  ∃ b, ∀ᶠ z in 𝓝 x, f x < f z → JoinedIn {w | f x < f w} z b

lemma upper [CompactSpace X] [T2Space X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (hf : Continuous f) (hg : ∀ x, f x < 0 → Good f x)
    {a b : X} (ha : 0 ≤ f a) (hb : 0 ≤ f b)
    {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hau : a ∈ U) (hbv : b ∈ V) (hc : ∀ x, 0 ≤ f x → x ∈ U ∪ V) : False := by
  -- Take the highest level at which a compact connected set can join a and b.
  let S := {r : ℝ | ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ a ∈ K ∧ b ∈ K ∧
    ∀ x ∈ K, r ≤ f x}
  have hs : S.Nonempty := by
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn ⟨a, trivial⟩ hf.continuousOn
    exact ⟨f x, univ, isCompact_univ, isPreconnected_univ, trivial, trivial, fun _ h => hx h⟩
  have bound : BddAbove S := by
    refine ⟨f a, ?_⟩
    rintro r ⟨K,_,_,ha',_,h⟩
    exact h a ha'
  let c := sSup S
  have inseparable {P R : Set X} (op : IsOpen P) (orr : IsOpen R) (d : Disjoint P R)
      (ap : a ∈ P) (br : b ∈ R) (cover : ∀ x, c ≤ f x → x ∈ P ∪ R) : False := by
    have out (r : ℝ) (hr : r ∈ S) : ∃ x ∈ (P ∪ R)ᶜ, r ≤ f x := by
      obtain ⟨K,_,hk,ak,bk,h⟩ := hr
      by_contra! h'
      have sub : K ⊆ P ∪ R := by
        intro x hx
        by_contra hn
        exact (h' x hn).not_ge (h x hx)
      exact disjoint_left.mp d (hk.subset_left_of_subset_union op orr d sub ⟨a,ak,ap⟩ bk) br
    obtain ⟨r,hr⟩ := hs
    obtain ⟨x,hx,_⟩ := out r hr
    obtain ⟨z,hz,hmax⟩ := (op.union orr).isClosed_compl.isCompact.exists_isMaxOn
      ⟨x,hx⟩ hf.continuousOn
    apply hz
    apply cover
    apply csSup_le (show S.Nonempty from ⟨r, hr⟩)
    intro t ht
    obtain ⟨y,hy,hy'⟩ := out t ht
    exact hy'.trans (hmax hy)
  have hn : c < 0 := lt_of_not_ge fun h =>
    inseparable hu hv hd hau hbv (fun x hx => hc x (h.trans hx))
  let T := {x | c < f x}
  let P := pathComponentIn T a
  let R := T \ P
  have ot : IsOpen T := isOpen_lt continuous_const hf
  have ap : a ∈ P := JoinedIn.refl (hn.trans_le ha)
  have br : b ∈ R := by
    refine ⟨hn.trans_le hb, ?_⟩
    intro h
    change JoinedIn T a b at h
    let p := h.somePath
    have ak : a ∈ range p := ⟨0,p.source⟩
    have bk : b ∈ range p := ⟨1,p.target⟩
    have ck := isCompact_range p.continuous
    obtain ⟨z,hz,hmin⟩ := ck.exists_isMinOn ⟨a,ak⟩ hf.continuousOn
    have l : f z ≤ c := le_csSup bound ⟨range p,ck,isPreconnected_range p.continuous,
      ak,bk,fun _ hy => hmin hy⟩
    obtain ⟨t,rfl⟩ := hz
    exact l.not_gt (h.somePath_mem t)
  have localPath (x : X) (hx : c ≤ f x) :
      x ∈ closure T ∧ ∃ y, ∀ᶠ z in 𝓝 x, z ∈ T → JoinedIn T z y := by
    rcases hx.eq_or_lt with he|hl
    · have h := hg x (he ▸ hn)
      unfold Good at h
      rw [← he] at h
      exact h
    · refine ⟨subset_closure hl,x,?_⟩
      filter_upwards [(ot.pathComponentIn x).mem_nhds (show x ∈ pathComponentIn T x from
        JoinedIn.refl hl)] with z hz
      exact fun _ => JoinedIn.symm hz
  have cl (x : X) (hx : x ∈ closure T) : c ≤ f x :=
    closure_minimal (fun y hy => le_of_lt hy) (isClosed_le continuous_const hf) hx
  -- A common limit point would join the two parts of the strict superlevel set.
  have d : Disjoint (closure P) (closure R) := by
    apply disjoint_left.mpr
    intro x hp hr
    obtain ⟨y,hy⟩ := (localPath x (cl x (closure_mono sdiff_subset hr))).2
    obtain ⟨u,hu',up⟩ := mem_closure_iff_nhds.mp hp _ hy
    obtain ⟨v,hv',vt,vp⟩ := mem_closure_iff_nhds.mp hr _ hy
    change JoinedIn T a u at up
    exact vp ((up.trans (hu' up.mem.2)).trans (hv' vt).symm)
  obtain ⟨A,B,oA,oB,sa,sb,dd⟩ := normal_separation isClosed_closure isClosed_closure d
  apply inseparable oA oB dd (sa (subset_closure ap)) (sb (subset_closure br))
  intro x hx
  have sub : T ⊆ P ∪ R := by
    intro y hy
    exact or_iff_not_imp_left.mpr fun h => ⟨hy,h⟩
  have h := closure_mono sub (localPath x hx).1
  rw [closure_union] at h
  exact union_subset_union sa sb h

def Q (k : ℕ) (y : E) : ℝ :=
  ∑ i : Fin 4, if i.val < k then -(y i ^ 2) else y i ^ 2

def axis (i : Fin 4) (r : ℝ) : E := EuclideanSpace.single i r

lemma axis_norm (i : Fin 4) (r : ℝ) : ‖axis i r‖ = |r| := by
  simp [axis]

lemma qmix (y : E) (i : Fin 4) {k : ℕ} (hi : k ≤ i.val) (a b r : ℝ) :
    Q k (a • y + b • axis i r) = a^2 * Q k y + (b*r)^2 + 2*a*b*y i*r := by
  rw [Q,Q,Finset.mul_sum,add_assoc]
  have h : (b*r)^2 + 2*a*b*y i*r =
      ∑ j : Fin 4, if j = i then (b*r)^2 + 2*a*b*y i*r else 0 := by simp
  rw [h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp [axis, not_lt.mpr hi]
    ring
  · simp [axis, hj]
    split_ifs <;> ring

lemma qaxis (i : Fin 4) {k : ℕ} (hi : k ≤ i.val) (r : ℝ) : Q k (axis i r) = r^2 := by
  simpa using qmix (0 : E) i hi 0 1 r

lemma qsegment {k : ℕ} {y : E} (hy : 0 < Q k y) (i : Fin 4) (hi : k ≤ i.val)
    (r : ℝ) (hr : r ≠ 0) (h : 0 ≤ y i * r) :
    segment ℝ y (axis i r) ⊆ {w | 0 < Q k w} := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  simp only [mem_ofPred_eq, qmix y i hi]
  have hp : 0 ≤ 2*a*b*y i*r := by
    rw [mul_assoc _ (y i)]
    positivity
  rcases ha.eq_or_lt with he|hl
  · have : b = 1 := by linarith
    subst b
    subst a
    simpa using sq_pos_of_ne_zero hr
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

-- The last two coordinate directions are positive for every allowed index.
lemma critical [ChartedSpace E X] {x : X} {k : ℕ} (hk : k ≤ 2) {u : E → X}
    (hu : u 0 = x) (hd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ u 0)
    (he : ∀ᶠ y in 𝓝 (0 : E), f (u y) = f x + Q k y) :
    Good f x := by
  subst x
  have h2 : k ≤ (2 : Fin 4).val := hk
  have h3 : k ≤ (3 : Fin 4).val := hk.trans (by decide)
  have hc : ∀ᶠ z in 𝓝 (0 : E), ContinuousAt u z := by
    obtain ⟨φ,hφ,eφ⟩ := hd
    filter_upwards [φ.open_source.mem_nhds hφ] with z hz
    exact (show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ u z from ⟨φ,hz,eφ⟩).contMDiffAt.continuousAt
  have hm (r : ℝ) (hr : 0 < r) : axis 2 (r/2) ∈ ball (0 : E) r := by
    simp [mem_ball, axis_norm, abs_of_pos (half_pos hr), half_lt_self hr]
  constructor
  · rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (inter_mem he (hd.contMDiffAt.continuousAt ht))
    refine ⟨_,(h (hm r hr)).2,?_⟩
    change f (u 0) < f (u (axis 2 (r/2)))
    rw [(h (hm r hr)).1, qaxis 2 h2]
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.1 (inter_mem he hc)
  let W := {z | f (u 0) < f z}
  let T := ball (0 : E) r ∩ {y | 0 < Q k y}
  have mapPath {p q : E} (hp : JoinedIn T p q) : JoinedIn W (u p) (u q) := by
    refine (hp.map_continuousOn (f := u) fun y hy =>
      (show ContinuousAt u y from (h hy.1).2).continuousWithinAt).mono ?_
    rintro _ ⟨z,hz,rfl⟩
    change f (u 0) < f (u z)
    rw [(h hz.1).1]
    exact lt_add_of_pos_right _ hz.2
  refine ⟨u (axis 3 (r/2)), ?_⟩
  have iv := hd.localInverse_contMDiffAt.continuousAt
  have iv0 : hd.localInverse (u 0) = 0 := hd.localInverse_eventuallyEq_left.eq_of_nhds
  have hball : ∀ᶠ z in 𝓝 (u 0), hd.localInverse z ∈ ball (0 : E) r :=
    iv (iv0.symm ▸ ball_mem_nhds (0 : E) hr)
  filter_upwards [hball,hd.localInverse_eventuallyEq_right] with z hz ez
  let y := hd.localInverse z
  change u y = z at ez
  intro hgt
  have hy : 0 < Q k y := by
    rw [← ez, (h hz).1] at hgt
    exact (lt_add_iff_pos_right _).mp hgt
  rw [← ez]
  apply mapPath
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, |s| = r/2 ∧ 0 ≤ y 2 * s := by
    rcases le_total 0 (y 2) with hy'|hy'
    · exact ⟨r/2,abs_of_pos (by positivity),by positivity⟩
    · exact ⟨-(r/2),by rw [abs_neg,abs_of_pos (by positivity)],
        mul_nonneg_of_nonpos_of_nonpos hy' (by linarith)⟩
  have hs0 : s ≠ 0 := abs_pos.mp (hs.symm ▸ half_pos hr)
  have hs2 : axis 2 s ∈ ball (0 : E) r := by
    simp [mem_ball,axis_norm,hs,half_lt_self hr]
  have hs3 : axis 3 (r/2) ∈ ball (0 : E) r := by
    simp [mem_ball,axis_norm,abs_of_pos (half_pos hr),half_lt_self hr]
  refine JoinedIn.trans (y := axis 2 s) (JoinedIn.of_segment_subset ?_)
    (JoinedIn.of_segment_subset ?_)
  · exact subset_inter ((convex_ball (0 : E) r).segment_subset hz hs2)
      (qsegment hy 2 h2 s hs0 hs')
  · refine subset_inter ((convex_ball (0 : E) r).segment_subset hs2 hs3)
      (qsegment ?_ 3 h3 (r/2) (by positivity) ?_)
    · rw [qaxis 2 h2]
      exact sq_pos_of_ne_zero hs0
    · simp [axis, show (3 : Fin 4) ≠ 2 by decide]

lemma regular {g : E → ℝ} {a : E} {D : E →L[ℝ] ℝ}
    (hd : HasStrictFDerivAt g D a) (hn : D ≠ 0) {s : Set E} (hs : s ∈ 𝓝 a) :
    a ∈ closure {z | g a < g z} ∧
    ∃ b, ∀ᶠ z in 𝓝 a, g a < g z → JoinedIn (s ∩ {w | g a < g w}) z b := by
  constructor
  · by_contra h
    apply hn
    have hm : IsLocalMax g a := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z hz
      exact le_of_not_gt (fun h' => hz (subset_closure h'))
    exact hm.hasFDerivAt_eq_zero hd.hasFDerivAt
  obtain ⟨v,hv⟩ : ∃ v, 0 < D v := by
    by_contra! h
    apply hn
    ext z
    have hh := h (-z)
    rw [map_neg] at hh
    exact le_antisymm (h z) (neg_nonpos.mp hh)
  let c : NNReal := ⟨D v / (‖v‖ + 1),by positivity⟩
  have hc : 0 < c := by change 0 < D v / (‖v‖ + 1); positivity
  have hcv : (c : ℝ) * ‖v‖ < D v := by
    change D v / (‖v‖ + 1) * ‖v‖ < D v
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨t,ht,he⟩ := hd.approximates_deriv_on_nhds (c := c) (Or.inr hc)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.1 (inter_mem hs ht)
  have he' : ∀ᶠ u : ℝ in 𝓝[>] 0, a + u • v ∈ ball a r := by
    have hu : Continuous (fun u : ℝ => a + u • v) := by fun_prop
    exact hu.continuousWithinAt (by simpa using ball_mem_nhds a hr)
  obtain ⟨u,hu,hu'⟩ := (he'.and self_mem_nhdsWithin).exists
  change 0 < u at hu'
  let b := a + u • v
  have hh : (c : ℝ) * ‖b - a‖ < D (b - a) := by
    simp only [b,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hu',
      map_smul,smul_eq_mul]
    nlinarith [mul_lt_mul_of_pos_left hcv hu']
  have ev : ∀ᶠ z in 𝓝 a, (c : ℝ) * ‖b - z‖ < D (b - z) :=
    (isOpen_lt (show Continuous (fun z => (c : ℝ) * ‖b - z‖) by fun_prop)
      (show Continuous (fun z => D (b - z)) by fun_prop)).mem_nhds hh
  refine ⟨b, ?_⟩
  filter_upwards [ev,ball_mem_nhds a hr] with z hz hz'
  intro hgt
  apply JoinedIn.of_segment_subset
  intro w hw
  have hw' := (convex_ball a r).segment_subset hz' hu hw
  refine ⟨(h hw').1, ?_⟩
  have hh' := he w (h hw').2 z (h hz').2
  rw [Real.norm_eq_abs,abs_le] at hh'
  have hl : (c : ℝ) * ‖w - z‖ ≤ D (w - z) := by
    obtain ⟨p,q,hp,hq,hpq,rfl⟩ := hw
    rw [show p • z + q • b - z = q • (b - z) by
          rw [show p = 1 - q by linarith]; module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hq,map_smul,smul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz.le hq
  change g a < g w
  linarith

lemma good_of_handles [ChartedSpace E X] [IsManifold (𝓡 4) ∞ X]
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f)
    (hc : ∀ x, f x ≤ 0 → mfderiv (𝓡 4) 𝓘(ℝ) f x = 0 →
      f x < 0 ∧ ∃ (k : ℕ) (u : E → X), k ≤ 2 ∧ u 0 = x ∧
        IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ u 0 ∧
        ∀ᶠ y in 𝓝 (0 : E), f (u y) = f x + Q k y)
    (x : X) (hx : f x < 0) : Good f x := by
  by_cases hd : mfderiv (𝓡 4) 𝓘(ℝ) f x = 0
  · obtain ⟨_,k,u,hk,hu,hu',he⟩ := hc x hx.le hd
    exact critical hk hu hu' he
  let e := chartAt E x
  have ex : x ∈ e.source := mem_chart_source E x
  let a := e x
  let g := f ∘ e.symm
  have hga : g a = f x := congrArg f (e.left_inv ex)
  have hg : ContDiffAt ℝ ∞ g a := by
    have hh := (contMDiffAt_iff.mp (hf x)).2
    simpa [modelWithCornersSelf_coe, contDiffWithinAt_univ] using! hh
  have hn : fderiv ℝ g a ≠ 0 := by
    intro h
    apply hd
    have hh : fderivWithin ℝ g (range (𝓡 4)) a = 0 := by simpa using h
    exact ((hf x).mdifferentiableAt (by simp)).mfderiv.trans hh
  obtain ⟨hl,b,hb⟩ := regular (hg.hasStrictFDerivAt (by simp)) hn
    (e.open_target.mem_nhds (e.map_source ex))
  constructor
  · rw [mem_closure_iff_nhds]
    intro t ht
    have hh : e.symm ⁻¹' t ∈ 𝓝 a := e.symm.continuousAt (e.map_source ex)
      (by rw [e.left_inv ex]; exact ht)
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hl _ hh
    exact ⟨e.symm z,hz,show f x < g z by rw [← hga]; exact hz'⟩
  refine ⟨e.symm b, ?_⟩
  filter_upwards [e.open_source.mem_nhds ex,(e.continuousAt ex).eventually hb] with z hz hz'
  intro hgt
  have hh : g (e z) = f z := congrArg f (e.left_inv hz)
  have hj := hz' (by rw [hga, hh]; exact hgt)
  have hp := hj.map_continuousOn (e.symm.continuousOn.mono inter_subset_left)
  rw [e.left_inv hz] at hp
  apply hp.mono
  rintro _ ⟨w,hw,rfl⟩
  change f x < g w
  rw [← hga]
  exact hw.2

lemma connectedImage {A : Set S4} (h : TwoHandleExterior A)
    {U V : Set S4} (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (ha : (A ∩ U).Nonempty) (hb : (A ∩ V).Nonempty) (hc : A ⊆ U ∪ V) : False := by
  let : LocallyPathConnectedSpace S4 := ChartedSpace.locallyPathConnectedSpace E S4
  let : ConnectedSpace S4 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ zero_le_one)
  obtain ⟨f,hf,rfl,hm⟩ := h
  obtain ⟨a,ha,ha'⟩ := ha
  obtain ⟨b,hb,hb'⟩ := hb
  exact upper hf.continuous (good_of_handles hf hm) ha hb hu hv hd ha' hb' (fun _ => @hc _)

lemma obstruction (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    (e : M → S4) (he : SmoothEmbedding e)
    (s : Set M) (hs : IsClopen s) (ha : s.Nonempty) (hb : sᶜ.Nonempty) :
    ¬ (type_of% @OMA.S_mo_158059.main) := by
  intro H
  obtain ⟨g,hg,h⟩ := H M ⟨e,he⟩
  have hd : Disjoint (g '' s) (g '' sᶜ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact hy (hg.1.injective hyx ▸ hx)
  obtain ⟨u,v,ou,ov,hu,hv,d⟩ := normal_separation
    (hs.isClosed.isCompact.image hg.1.continuous).isClosed
    (hs.compl.isClosed.isCompact.image hg.1.continuous).isClosed hd
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  apply connectedImage h ou ov d ⟨_,mem_range_self a,hu ⟨a,ha,rfl⟩⟩
    ⟨_,mem_range_self b,hv ⟨b,hb,rfl⟩⟩
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ s
  · exact Or.inl (hu ⟨x,hx,rfl⟩)
  · exact Or.inr (hv ⟨x,hx,rfl⟩)

-- The counterexample consists of two disjoint copies of the closed unit ball.
abbrev H := EuclideanHalfSpace 4
abbrev D := ↥(closedBall (0 : E) 1)
abbrev B := Bool × D

-- Inversion at a boundary point gives a chart onto the entire half-space.
def p : E := axis 0 1
def T : E → E := EuclideanGeometry.inversion (-p) (Real.sqrt 2)

lemma t_inv : Function.Involutive T :=
  EuclideanGeometry.inversion_involutive _ (by positivity)

lemma t_fix : T (-p) = -p := EuclideanGeometry.inversion_self _ _

lemma t_smooth {x : E} (hx : x ≠ -p) : ContDiffAt ℝ ∞ T x :=
  ContDiffAt.inversion (c := fun _ => -p) (R := fun _ => Real.sqrt 2) (x := id)
    contDiffAt_const contDiffAt_const contDiffAt_id hx

lemma hne (x : H) : (𝓡∂ 4) x ≠ -p := by
  intro e
  have h : 0 ≤ (𝓡∂ 4) x 0 := x.2
  norm_num [e,p,axis] at h

lemma t_iff (x : E) (hx : x ≠ -p) : 0 ≤ T x 0 ↔ ‖x‖ ≤ 1 := by
  have h : 0 < ‖x + p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (fun h => hx (eq_neg_of_add_eq_zero_left h)))
  have he : ‖x + p‖ ^ 2 = ‖x‖ ^ 2 + 2 * x 0 + 1 := by
    simp [norm_add_sq_real,p,axis,EuclideanSpace.inner_single_right]
  have hp : p 0 = 1 := by simp [p,axis]
  simp only [T, EuclideanGeometry.inversion, vsub_eq_sub, vadd_eq_add, dist_eq_norm,
    sub_neg_eq_add, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,hp]
  rw [div_mul_eq_mul_div, ← sub_eq_add_neg, sub_nonneg, le_div_iff₀ h]
  constructor <;> intro hh <;> nlinarith [norm_nonneg x]

lemma t_ne {x : E} (hx : x ≠ -p) : T x ≠ -p :=
  fun h => hx (t_inv.injective (h.trans t_fix.symm))

def flip (s : Bool) (x : E) : E := if s then -x else x

@[simp] lemma flip_flip (s : Bool) (x : E) : flip s (flip s x) = x := by
  cases s <;> simp [flip]

@[simp] lemma flip_norm (s : Bool) (x : E) : ‖flip s x‖ = ‖x‖ := by
  cases s <;> simp [flip]

lemma flip_smooth (s : Bool) : ContDiff ℝ ∞ (flip s) := by
  cases s
  · exact contDiff_id
  · exact contDiff_id.neg

def back (b s : Bool) (x : H) : B :=
  (b, ⟨flip s (T ((𝓡∂ 4) x)), by
    rw [mem_closedBall,dist_zero_right,flip_norm,← t_iff _ (t_ne (hne x)),t_inv ((𝓡∂ 4) x)]
    exact x.2⟩)

def front (s : Bool) (x : B) : H :=
  if h : flip s x.2 ≠ -p then
    ⟨T (flip s x.2), (t_iff _ h).mpr (by
      rw [flip_norm]
      simpa only [mem_closedBall,dist_zero_right] using x.2.property)⟩
  else 0

lemma front_eq {s : Bool} {x : B} (h : flip s x.2 ≠ -p) :
    (𝓡∂ 4) (front s x) = T (flip s x.2) := by
  rw [front,dif_pos h]
  rfl

def ch (b s : Bool) : OpenPartialHomeomorph B H where
  toFun := front s
  invFun := back b s
  source := {x | x.1 = b ∧ flip s x.2 ≠ -p}
  target := univ
  map_source' := fun _ _ => trivial
  map_target' := by
    intro x _
    exact ⟨rfl, by simpa [back] using t_ne (hne x)⟩
  left_inv' := by
    intro x hx
    apply Prod.ext hx.1.symm
    apply Subtype.ext
    change flip s (T ((𝓡∂ 4) (front s x))) = x.2.val
    rw [front_eq hx.2,t_inv _,flip_flip]
  right_inv' := by
    intro x _
    apply (𝓡∂ 4).injective
    rw [front_eq (by simpa [back] using t_ne (hne x))]
    simp [back,t_inv _]
  open_source := by
    apply IsOpen.inter
    · exact (isOpen_discrete {b}).preimage continuous_fst
    · exact isOpen_ne_fun ((flip_smooth s).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply ((𝓡∂ 4).leftInverse.isClosedEmbedding (𝓡∂ 4).continuous_symm (𝓡∂ 4).continuous).isEmbedding.isInducing.continuousOn_iff.mpr
    apply ContinuousOn.congr (f := fun x : B => T (flip s x.2))
    · intro x hx
      exact ((t_smooth hx.2).continuousAt.comp (f := fun z : B => flip s z.2)
        ((flip_smooth s).continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousAt).continuousWithinAt
    · exact fun _ hx => front_eq hx.2
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply continuous_const.prodMk
    apply Continuous.subtype_mk
    apply (flip_smooth s).continuous.comp
    exact continuous_iff_continuousAt.mpr fun x =>
      (t_smooth (hne x)).continuousAt.comp (𝓡∂ 4).continuous.continuousAt

def pick (x : B) : Bool := if (x.2 : E) = -p then true else false

lemma pick_ok (x : B) : flip (pick x) x.2 ≠ -p := by
  by_cases hx : (x.2 : E) = -p
  · have hn : p ≠ -p := by
      intro h
      have hh := congrArg (fun z : E => z 0) h
      norm_num [p,axis] at hh
    simpa [pick,hx,flip] using hn
  · simp [pick,hx,flip]

abbrev charts : ChartedSpace H B where
  atlas := {e | ∃ b s, e = ch b s}
  chartAt x := ch x.1 (pick x)
  mem_chart_source x := ⟨rfl,pick_ok x⟩
  chart_mem_atlas _ := ⟨_,_,rfl⟩

local instance : ChartedSpace H B := charts

lemma manifold : IsManifold (𝓡∂ 4) ∞ B := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨b,s,rfl⟩ ⟨b',s',rfl⟩ y hy
  let I := 𝓡∂ 4
  obtain ⟨x,rfl⟩ := hy.2
  have hh : ∀ z : H, I.symm (I z) = z := fun z => I.left_inv z
  have h : (ch b s).symm (I.symm (I x)) ∈ (ch b' s').source := hy.1.2
  rw [hh] at h
  have h' : flip s' (flip s (T (I x))) ≠ -p := h.2
  let F := T ∘ flip s' ∘ flip s ∘ T
  have hf : ContDiffAt ℝ ∞ F (I x) :=
    (t_smooth h').comp (f := flip s' ∘ flip s ∘ T) (I x) ((flip_smooth s').contDiffAt.comp (f := flip s ∘ T) (I x)
      ((flip_smooth s).contDiffAt.comp _ (t_smooth (hne x))))
  apply hf.contDiffWithinAt.congr
  · rintro _ ⟨hz,z,rfl⟩
    change I (front s' (back b s (I.symm (I z)))) = F (I z)
    have hw : back b s (I.symm (I z)) ∈ (ch b' s').source := hz.2
    rw [hh] at hw ⊢
    exact front_eq hw.2
  · change I (front s' (back b s (I.symm (I x)))) = F (I x)
    rw [hh]
    exact front_eq h.2

-- Translate the balls apart before applying the inverse stereographic chart.
def ctr (b : Bool) : E := if b then axis 0 4 else 0
def incl (x : B) : E := ctr x.1 + (x.2 : E)

lemma incl_inj : Function.Injective incl := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  change ctr b + (x : E) = ctr c + (y : E) at h
  have he : b = c := by
    have hx : ‖(x : E)‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using x.property
    have hy : ‖(y : E)‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using y.property
    have hle : ‖ctr b - ctr c‖ ≤ 1 + 1 := by
      rw [show ctr b - ctr c = (y : E) - (x : E) by linear_combination (norm := module) h]
      exact (norm_sub_le _ _).trans (add_le_add hy hx)
    cases b <;> cases c <;> first | rfl | norm_num [ctr,axis_norm] at hle
  subst c
  rw [Subtype.ext (add_left_cancel h : (x : E) = (y : E))]

local instance : IsManifold (𝓡∂ 4) ∞ B := manifold

lemma incl_smooth : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ incl := by
  intro x
  let e := extChartAt (𝓡∂ 4) x
  let F : E → E := fun y => ctr x.1 + flip (pick x) (T y)
  have he : ContDiffAt ℝ ∞ F (e x) :=
    contDiffAt_const.add ((flip_smooth (pick x)).contDiffAt.comp _ (t_smooth (hne (chartAt H x x))))
  have hh : ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ e x := contMDiffAt_extChartAt
  apply (he.contMDiffAt.comp x hh).congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  change incl y = incl ((chartAt H x).symm (chartAt H x y))
  rw [(chartAt H x).left_inv hy]

lemma all_target (q : S4) (x : E) : x ∈ (chartAt E q).target := by
  trivial

lemma embedding (q : S4) : ∃ e : B → S4, SmoothEmbedding e := by
  let c := chartAt E q
  let e := c.symm ∘ incl
  have inv (y : B) : c (e y) = incl y := c.right_inv (all_target q _)
  have he : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ e := by
    intro x
    have hc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact (hc.contMDiffAt (c.open_target.mem_nhds (all_target q _))).comp x (incl_smooth x)
  have hi : Function.Injective e := by
    intro x y h
    apply incl_inj
    rw [← inv,← inv,h]
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨e, (he.continuous.isClosedEmbedding hi).isEmbedding,he,?_⟩
  intro x
  let F : E → E := fun z => flip (pick x) (z - ctr x.1)
  have hF : ContDiff ℝ ∞ F :=
    (flip_smooth _).comp (contDiff_id.sub contDiff_const)
  have hf : F (c (e x)) ≠ -p := by
    rw [inv]
    simpa [F,incl] using pick_ok x
  have hc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c c.source := contMDiffOn_chart
  have hc' : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c (e x) :=
    hc.contMDiffAt (c.open_source.mem_nhds (c.map_target (all_target q _)))
  let G := T ∘ F ∘ c
  have hG : ContMDiffAt (𝓡 4) (𝓡 4) ∞ G (e x) :=
    (t_smooth hf).contMDiffAt.comp (f := F ∘ c) (e x)
      (hF.contDiffAt.contMDiffAt.comp (e x) hc')
  have eq : G ∘ e =ᶠ[𝓝 x] extChartAt (𝓡∂ 4) x := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    change T (F (c (e y))) = (𝓡∂ 4) (front (pick x) y)
    rw [inv,front_eq hy.2]
    have hxy : y.1 = x.1 := hy.1
    simp [F,incl,hxy]
  have hinj : Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) (G ∘ e) x) := by
    rw [eq.mfderiv_eq]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective
  rw [mfderiv_comp x (hG.mdifferentiableAt (by simp))
    ((he x).mdifferentiableAt (by simp))] at hinj
  exact fun _ _ h => hinj (congrArg (mfderiv (𝓡 4) (𝓡 4) G (e x)) h)

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158059.main) := by
  let d : D := ⟨0, by simp⟩
  let : Nonempty B := ⟨(false,d)⟩
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : ChartedSpace H B := charts
  let : IsManifold (𝓡∂ 4) ∞ B := manifold
  let q : S4 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨e,he⟩ := embedding q
  exact obstruction B e he (Prod.fst ⁻¹' {false})
    ((isClopen_discrete _).preimage continuous_fst) ⟨(false,d),rfl⟩
    ⟨(true,d), by simp⟩
