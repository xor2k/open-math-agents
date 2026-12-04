import OMAStatements.S_mo_227490
open OMA.S_mo_227490
open Set Filter Topology

namespace Mo227490

abbrev I := ℕ → Bool
abbrev P := I → OnePoint ℕ

lemma uncountableI : Uncountable I := by
  classical
  rw [uncountable_iff_not_countable]
  intro h
  let : Countable I := h
  obtain ⟨f, hf⟩ := (Set.countable_univ : (Set.univ : Set I).Countable).exists_eq_range Set.univ_nonempty
  have hs : Function.Surjective f := by
    intro x
    change x ∈ Set.range f
    rw [← hf]
    trivial
  obtain ⟨n, hn⟩ := hs (fun j => !(f j j))
  have hh := congrFun hn n
  generalize f n n = b at hh
  cases b <;> contradiction

lemma denseFinite : DenseRange (OnePoint.some : ℕ → OnePoint ℕ) :=
  OnePoint.denseRange_coe

lemma denseFamily : ∃ (D : Type) (_ : Countable D) (f : D → P), DenseRange f := by
  classical
  refine ⟨Σ k : Finset ℕ, ((k → Bool) → ℕ), inferInstance,
    fun d i => OnePoint.some (d.2 (fun n => i n)), ?_⟩
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨J, V, hV, hsub⟩ := isOpen_pi_iff.mp hU x hx
  let pick : I × I → ℕ := fun ij =>
    if h : ij.1 ≠ ij.2 then Classical.choose (Function.ne_iff.mp h) else 0
  let k := (J.product J).image pick
  have hinj : Set.InjOn (fun (i : I) (n : k) => i n) (↑J : Set I) := by
    intro i hi j hj he
    by_contra h
    have hm : pick (i,j) ∈ k :=
      Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩
    have hn := congrFun he ⟨pick (i,j), hm⟩
    change i (pick (i,j)) = j (pick (i,j)) at hn
    simp only [pick, dif_pos h] at hn
    exact Classical.choose_spec (Function.ne_iff.mp h) hn
  have hv : ∀ i : J, ∃ n : ℕ, OnePoint.some n ∈ V i :=
    fun i => denseFinite.exists_mem_open (hV i i.2).1 ⟨x i, (hV i i.2).2⟩
  choose v hv using hv
  let g : (k → Bool) → ℕ := fun b =>
    if h : ∃ i : J, (fun n : k => (i : I) n) = b then v (Classical.choose h) else 0
  refine ⟨_, hsub ?_, ⟨⟨k,g⟩, rfl⟩⟩
  intro i hi
  change OnePoint.some (g (fun n : k => i n)) ∈ V i
  have h : ∃ j : J, (fun n : k => (j : I) n) = (fun n : k => i n) := ⟨⟨i,hi⟩, rfl⟩
  have he : Classical.choose h = ⟨i,hi⟩ :=
    Subtype.ext (hinj (Classical.choose h).2 hi (Classical.choose_spec h))
  simpa only [g, dif_pos h, he] using hv ⟨i,hi⟩

def SupportedBorel (s : Set P) : Prop :=
  ∃ J : Set I, J.Countable ∧ ∃ G : Set (Set P), G.Countable ∧
    (∀ g ∈ G, IsOpen g ∧ Dense g) ∧
    ∀ x y, Set.EqOn x y J → (∀ g ∈ G, x ∈ g) → (x ∈ s ↔ y ∈ s)

lemma supported_open (s : Set P) (hs : IsOpen s) : SupportedBorel s := by
  classical
  obtain ⟨D, hD, f, hf⟩ := denseFamily
  let U := s ∪ (closure s)ᶜ
  have ho : IsOpen U := hs.union isClosed_closure.isOpen_compl
  have hd : Dense U := by
    rw [dense_iff_inter_open]
    intro V hV hne
    by_cases h : (V ∩ s).Nonempty
    · obtain ⟨x,hx,hxs⟩ := h
      exact ⟨x,hx,Or.inl hxs⟩
    · obtain ⟨x,hx⟩ := hne
      refine ⟨x,hx,Or.inr ?_⟩
      intro hc
      exact h ((mem_closure_iff.mp hc) V hV hx)
  let A := {d : D // f d ∈ U}
  have hw : ∀ d : A, ∃ (J : Finset I) (V : I → Set (OnePoint ℕ)),
      (∀ i ∈ J, IsOpen (V i) ∧ f d i ∈ V i) ∧
      (∀ x ∈ (↑J : Set I).pi V, x ∈ s ↔ f d ∈ s) := by
    intro d
    rcases d.2 with hm | hm
    · obtain ⟨J,V,hV,hsub⟩ := isOpen_pi_iff.mp hs (f d) hm
      exact ⟨J,V,hV,fun x hx => iff_of_true (hsub hx) hm⟩
    · obtain ⟨J,V,hV,hsub⟩ := isOpen_pi_iff.mp isClosed_closure.isOpen_compl (f d) hm
      exact ⟨J,V,hV,fun x hx =>
        iff_of_false (fun hx' => hsub hx (subset_closure hx')) (fun hd' => hm (subset_closure hd'))⟩
  choose J V hV hsub using hw
  let W := ⋃ d : A, (↑(J d) : Set I).pi (V d)
  have hWo : IsOpen W := isOpen_iUnion fun d =>
    isOpen_set_pi (J d).finite_toSet fun i hi => (hV d i hi).1
  have hWd : Dense W := by
    rw [dense_iff_inter_open]
    intro O hO hne
    obtain ⟨d,hdO,hdU⟩ := hf.exists_mem_open (hO.inter ho) (hd.inter_open_nonempty O hO hne)
    exact ⟨f d, hdO, mem_iUnion.mpr ⟨⟨d,hdU⟩, fun i hi => (hV ⟨d,hdU⟩ i hi).2⟩⟩
  refine ⟨⋃ d : A, (↑(J d) : Set I), countable_iUnion (fun d => (J d).finite_toSet.countable),
    {W}, countable_singleton W, ?_, ?_⟩
  · intro g hg
    obtain rfl : g = W := hg
    exact ⟨hWo,hWd⟩
  · intro x y he hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp (hx W rfl)
    have hy : y ∈ (↑(J d) : Set I).pi (V d) := fun i hi => by
      rw [← he (mem_iUnion.mpr ⟨d,hi⟩)]
      exact hd i hi
    exact (hsub d x hd).trans (hsub d y hy).symm

lemma supported_borel (s : Set P) (hs : @MeasurableSet P (borel P) s) :
    SupportedBorel s := by
  classical
  change MeasurableSpace.GenerateMeasurable {s : Set P | IsOpen s} s at hs
  induction hs with
  | basic s hs => exact supported_open s hs
  | empty => exact supported_open ∅ isOpen_empty
  | compl s _ ih =>
    obtain ⟨J,hJ,G,hG,ho,h⟩ := ih
    exact ⟨J,hJ,G,hG,ho, fun x y he hx => not_congr (h x y he hx)⟩
  | iUnion f _ ih =>
    choose J hJ G hG ho h using ih
    refine ⟨⋃ n, J n, countable_iUnion hJ, ⋃ n, G n, countable_iUnion hG, ?_, ?_⟩
    · intro g hg
      obtain ⟨n,hn⟩ := mem_iUnion.mp hg
      exact ho n g hn
    · intro x y he hx
      simp only [mem_iUnion]
      exact exists_congr fun n => h n x y (fun i hi => he (mem_iUnion.mpr ⟨n,hi⟩))
        (fun g hg => hx g (mem_iUnion.mpr ⟨n,hg⟩))

lemma nonmeasurableInfinity :
    ¬ @MeasurableSet P (borel P) {x | ∃ i, x i = OnePoint.infty} := by
  classical
  let : Uncountable I := uncountableI
  intro hs
  obtain ⟨J,hJ,G,hG,ho,h⟩ := supported_borel _ hs
  obtain ⟨i,hi⟩ : ∃ i, i ∉ J := by
    by_contra! h
    exact not_countable_univ (hJ.mono fun a _ => h a)
  let : Countable G := hG
  let : Countable J := hJ
  let F : G ⊕ J → Set P := Sum.elim Subtype.val
    (fun j => {x | x j ≠ OnePoint.infty})
  have hF : ∀ k, IsOpen (F k) ∧ Dense (F k) := by
    intro k
    cases k with
    | inl g => exact ho g g.2
    | inr j =>
      refine ⟨isClosed_singleton.isOpen_compl.preimage (continuous_apply (j : I)), ?_⟩
      rw [dense_iff_inter_open]
      intro U hU hne
      obtain ⟨x,hx⟩ := hne
      obtain ⟨K,V,hV,hsub⟩ := isOpen_pi_iff.mp hU x hx
      have hN : ∃ n : ℕ, (j : I) ∈ K → OnePoint.some n ∈ V j := by
        by_cases hj : (j : I) ∈ K
        · obtain ⟨n,hn⟩ := denseFinite.exists_mem_open (hV j hj).1 ⟨x j,(hV j hj).2⟩
          exact ⟨n,fun _ => hn⟩
        · exact ⟨0,fun h => (hj h).elim⟩
      obtain ⟨n,hn⟩ := hN
      refine ⟨Function.update x (j : I) (OnePoint.some n), hsub ?_, ?_⟩
      · intro a ha
        by_cases he : a = (j : I)
        · subst a
          simpa using hn ha
        · simpa [Function.update_of_ne he] using (hV a ha).2
      · change Function.update x (j : I) (OnePoint.some n) j ≠ _
        simp
  obtain ⟨x,hx⟩ :=
    (dense_iInter_of_isOpen (fun k => (hF k).1) (fun k => (hF k).2)).nonempty
  let y : P := fun j => if j ∈ J then x j else OnePoint.some 0
  let z : P := Function.update y i OnePoint.infty
  have hy : Set.EqOn x y J := fun j hj => by simp [y,hj]
  have hz : Set.EqOn x z J := fun j hj => by
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simpa [z,Function.update_of_ne hji] using hy hj
  have hxG : ∀ g ∈ G, x ∈ g := fun g hg => mem_iInter.mp hx (Sum.inl ⟨g,hg⟩)
  have hyn : ¬ ∃ j, y j = OnePoint.infty := by
    push Not
    intro j
    by_cases hj : j ∈ J
    · have hnj : x j ≠ OnePoint.infty := mem_iInter.mp hx (Sum.inr ⟨j,hj⟩)
      simpa [y,hj] using hnj
    · simp [y,hj]
  exact hyn ((h x y hy hxG).mp ((h x z hz hxG).mpr ⟨i,by simp [z]⟩))

end Mo227490

namespace Mo227490

abbrev K := I × ℕ
abbrev H := lp (fun _ : K => ℝ) 2

def active (p : P) : Set K := {j | p j.1 = OnePoint.some j.2}

noncomputable def coords (p : P) (x : H) (j : K) : ℝ := by
  classical
  exact if j ∈ active p then x ⟨j.1,0⟩ else 0

lemma active_inj (p : P) :
    Function.Injective (fun j : active p => (((j : K).1,0) : K)) := by
  intro a b h
  change ((a : K).1, (0 : ℕ)) = ((b : K).1, (0 : ℕ)) at h
  have hh := congrArg (fun z : K => z.1) h
  change (a : K).1 = (b : K).1 at hh
  have ha : p (a : K).1 = OnePoint.some (a : K).2 := a.2
  have hb : p (b : K).1 = OnePoint.some (b : K).2 := b.2
  apply Subtype.ext
  exact Prod.ext hh (OnePoint.isOpenEmbedding_coe.injective (ha.symm.trans (by rw [hh]; exact hb)))

lemma lp_squares (x : H) : Summable (fun j : K => ‖x j‖ ^ 2) := by
  have he : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [he, Real.rpow_natCast] using
    (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp x)

lemma coords_indicator (p : P) (x : H) :
    (fun j => ‖coords p x j‖ ^ 2) =
      (active p).indicator (fun j => ‖x (j.1,0)‖ ^ 2) := by
  classical
  funext j
  by_cases hj : j ∈ active p <;> simp [coords, hj, Set.indicator]

lemma coords_summable (p : P) (x : H) :
    Summable (fun j => ‖coords p x j‖ ^ 2) := by
  rw [coords_indicator, ← summable_subtype_iff_indicator]
  exact (lp_squares x).comp_injective (active_inj p)

noncomputable def opLinear (p : P) : H →ₗ[ℝ] H := by
  classical
  refine
    { toFun := fun x => ⟨coords p x, ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
  · change Memℓp (coords p x) 2
    apply memℓp_gen (p := 2)
    have he : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [he, Real.rpow_natCast] using coords_summable p x
  · intro x y
    ext j
    change coords p (x+y) j = coords p x j + coords p y j
    by_cases hj : j ∈ active p <;> simp [coords,hj]
  · intro a x
    ext j
    change coords p (a • x) j = a * coords p x j
    by_cases hj : j ∈ active p <;> simp [coords,hj,smul_eq_mul]

lemma op_apply (p : P) (x : H) (j : K) : (opLinear p x) j = coords p x j := rfl

lemma lp_norm_sq (x : H) : ‖x‖ ^ 2 = ∑' j : K, ‖x j‖ ^ 2 := by
  have he : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [he, Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

lemma op_bound (p : P) (x : H) : ‖opLinear p x‖ ≤ ‖x‖ := by
  have h : ‖opLinear p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [lp_norm_sq, lp_norm_sq]
    simp only [op_apply]
    rw [coords_indicator, ← tsum_subtype]
    exact Summable.tsum_le_tsum_of_inj _ (active_inj p) (fun j _ => sq_nonneg _)
      (fun _ => le_rfl) ((lp_squares x).comp_injective (active_inj p)) (lp_squares x)
  nlinarith [norm_nonneg (opLinear p x), norm_nonneg x]

noncomputable def op (p : P) : H →WOT[ℝ] H :=
  ContinuousLinearMapWOT.ofCLM ((opLinear p).mkContinuous 1 (fun x => by
    simpa only [one_mul] using op_bound p x))

lemma op_coords (p : P) (x : H) (j : K) : (op p x) j = coords p x j := rfl

lemma coords_continuous (x : H) (j : K) : Continuous (fun p => coords p x j) := by
  classical
  have h : IsOpen {p : P | p j.1 = OnePoint.some j.2} := by
    have h' : IsOpen ({OnePoint.some j.2} : Set (OnePoint ℕ)) := by
      simpa only [Set.image_singleton] using OnePoint.isOpenMap_coe _ (isOpen_discrete {j.2})
    have hev : Continuous (fun p : P => p j.1) := continuous_apply j.1
    exact h'.preimage hev
  have hc : IsClosed {p : P | p j.1 = OnePoint.some j.2} :=
    isClosed_singleton.preimage (continuous_apply j.1)
  have hfront : frontier {p : P | p j.1 = OnePoint.some j.2} = ∅ := by
    rw [frontier, hc.closure_eq, h.interior_eq, sdiff_self]
  have hpiece : Continuous (({p : P | p j.1 = OnePoint.some j.2}).piecewise
      (fun _ => x (j.1,0)) (fun _ => (0 : ℝ))) :=
    Continuous.piecewise (fun a ha => by rw [hfront] at ha; exact ha.elim)
      continuous_const continuous_const
  convert hpiece using 1
  funext p
  by_cases hp : p j.1 = OnePoint.some j.2 <;> simp [coords, active, Set.piecewise, hp]

lemma continuous_op : Continuous op := by
  classical
  rw [ContinuousLinearMapWOT.continuous_iff]
  intro x y
  let ys (s : Finset K) : H := ∑ j ∈ s, lp.single 2 j (y j)
  have hy : Tendsto ys atTop (𝓝 y) := lp.hasSum_single (p := 2) (by norm_num) y
  let F (s : Finset K) (p : P) := inner ℝ (ys s) (op p x)
  have hF (s : Finset K) : Continuous (F s) := by
    change Continuous (fun p => inner ℝ (∑ j ∈ s, lp.single 2 j (y j)) (op p x))
    simp only [sum_inner, lp.inner_single_left, op_coords]
    exact continuous_finsetSum _ (fun j _ => continuous_const.inner (coords_continuous x j))
  have hu : TendstoUniformly F (fun p => inner ℝ y (op p x)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hh := (Metric.tendsto_nhds.mp hy) (ε / (‖x‖ + 1)) (by positivity)
    filter_upwards [hh] with s hs p
    have hbound : ‖op p x‖ ≤ ‖x‖ := op_bound p x
    have hn : ‖y - ys s‖ < ε / (‖x‖ + 1) := by
      simpa only [dist_eq_norm, norm_sub_rev] using hs
    change dist (inner ℝ y (op p x)) (inner ℝ (ys s) (op p x)) < ε
    rw [dist_eq_norm, ← inner_sub_left]
    calc
      _ ≤ ‖y - ys s‖ * ‖op p x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y - ys s‖ * (‖x‖ + 1) := by gcongr; linarith
      _ < ε := (lt_div_iff₀ (by positivity)).mp hn
  exact hu.continuous (Eventually.of_forall hF).frequently

noncomputable def basisVec (i : I) : H := by
  classical
  exact lp.single 2 (i,0) 1

lemma basisVec_self (i : I) : basisVec i (i,0) = 1 := by
  classical
  simp [basisVec, lp.single_apply]

lemma basisVec_ne (i : I) (j : K) (h : j ≠ (i,0)) : basisVec i j = 0 := by
  classical
  exact lp.single_apply_ne 2 (i,0) 1 h

lemma norm_op_single (p : P) (i : I) :
    ‖op p (basisVec i)‖ < (1/2 : ℝ) ↔ p i = OnePoint.infty := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨n,hn⟩ := OnePoint.ne_infty_iff_exists.mp hn
    have ha : (i,n) ∈ active p := hn.symm
    have hb := lp.norm_apply_le_norm (p := 2) (by norm_num)
      (op p (basisVec i)) (i,n)
    rw [op_coords] at hb
    simp [coords,ha,basisVec_self] at hb
    linarith
  · intro h
    have he : op p (basisVec i) = 0 := by
      ext j
      change coords p (basisVec i) j = 0
      by_cases hj : j ∈ active p
      · have hne : (j.1,0) ≠ ((i,0) : K) := by
          intro hh
          have hi : j.1 = i := congrArg Prod.fst hh
          have hh' : p j.1 = OnePoint.some j.2 := hj
          rw [hi,h] at hh'
          cases hh'
        simp [coords,hj,basisVec_ne _ _ hne]
      · simp [coords,hj]
    rw [he,norm_zero]
    norm_num

lemma nonseparableH : ¬ TopologicalSpace.SeparableSpace H := by
  classical
  let : Uncountable I := uncountableI
  intro hs
  obtain ⟨s,hs,hd⟩ := hs.exists_countable_dense
  let e : I → H := basisVec
  have hsep {i j : I} (hne : i ≠ j) : 1 ≤ dist (e i) (e j) := by
    rw [dist_eq_norm]
    have ne : ((i,0) : K) ≠ (j,0) := fun h => hne (congrArg Prod.fst h)
    have h := lp.norm_apply_le_norm (p := 2) (by norm_num) (e i - e j) (i,0)
    change ‖(e i : H) (i,0) - (e j : H) (i,0)‖ ≤ _ at h
    simpa [e, basisVec_self, basisVec_ne _ _ ne] using h
  have hw (i : I) : ∃ a : s, dist (e i) a < (1/2 : ℝ) := by
    obtain ⟨a,ha,has⟩ := hd.inter_open_nonempty (Metric.ball (e i) (1/2)) Metric.isOpen_ball
      ⟨e i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨a,has⟩, by simpa [dist_comm] using ha⟩
  choose a ha using hw
  have hi : Function.Injective a := by
    intro i j h
    by_contra hn
    have h₁ := ha i
    have h₂ := ha j
    have ht := dist_triangle (e i) (a i : H) (e j)
    rw [h,dist_comm (a j : H) (e j)] at ht
    rw [h] at h₁
    linarith [hsep hn]
  let : Countable s := hs
  exact (uncountable_iff_not_countable I).mp uncountableI (hi.countable)

end Mo227490

open Mo227490

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227490.main) := by
  classical
  intro h
  have he := h ℝ H nonseparableH
  let U : Set (H →WOT[ℝ] H) := {T | ∃ i : I, ‖T (basisVec i)‖ < (1/2 : ℝ)}
  have ho : @IsOpen _ (strong ℝ H) U := by
    rw [show U = ⋃ i : I, {T | ‖T (basisVec i)‖ < (1/2 : ℝ)} by
      ext T
      simp [U]]
    let : TopologicalSpace (H →WOT[ℝ] H) := strong ℝ H
    apply isOpen_iUnion
    intro i
    have hc : @Continuous _ _ (strong ℝ H) _ (fun T => T (basisVec i)) :=
      (continuous_apply _).comp continuous_induced_dom
    exact isOpen_Iio.preimage hc.norm
  have hm : @MeasurableSet _ (borel (H →WOT[ℝ] H)) U := by
    rw [← he]
    exact MeasurableSpace.GenerateMeasurable.basic _ ho
  have hp : @MeasurableSet P (borel P) (op ⁻¹' U) := by
    let := borel P
    let : BorelSpace P := ⟨rfl⟩
    let := borel (H →WOT[ℝ] H)
    let : BorelSpace (H →WOT[ℝ] H) := ⟨rfl⟩
    exact continuous_op.measurable hm
  apply nonmeasurableInfinity
  convert hp using 1
  ext p
  exact exists_congr fun i => (norm_op_single p i).symm
