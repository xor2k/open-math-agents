import OMAStatements.S_mo_423480
open OMA.S_mo_423480
open Set Function
open scoped ContDiff
open Filter
open scoped Topology Manifold

private noncomputable def moSign (r : ℝ) : Bool := decide (0 < r)

private lemma mo_const_sign {A : Type*} [TopologicalSpace A] {s : Set A}
    (hs : IsPreconnected s) {g : A → ℝ} (hg : ContinuousOn g s)
    (hn : ∀ x ∈ s, g x ≠ 0) {x y : A} (hx : x ∈ s) (hy : y ∈ s) :
    moSign (g x) = moSign (g y) := by
  have hh := (hs.image g hg).ordConnected
  have h0 : (0 : ℝ) ∉ g '' s := by
    rintro ⟨z,hz,h⟩
    exact hn z hz h
  by_contra h
  apply h0
  unfold moSign at h
  by_cases h1 : 0 < g x <;> by_cases h2 : 0 < g y <;> simp_all only [decide_true, decide_false, not_true_eq_false]
  · exact h0 (hh.out (mem_image_of_mem g hy) (mem_image_of_mem g hx) ⟨le_of_not_gt h2, h1.le⟩)
  · exact h0 (hh.out (mem_image_of_mem g hx) (mem_image_of_mem g hy) ⟨le_of_not_gt h1, h2.le⟩)

private lemma mo_chart_both {n : ℕ} (e : OpenPartialHomeomorph (Ambient n) (Ambient n))
    {W : Set (Ambient n)} (hW : IsOpen W) (hWe : W ⊆ e.source)
    {x : Ambient n} (hx : x ∈ W) (h0 : (e x).2 = 0) :
    (∃ y ∈ W, 0 < (e y).2) ∧ (∃ y ∈ W, (e y).2 < 0) := by
  have ho : IsOpen (Prod.snd '' (e '' W)) :=
    isOpenMap_snd _ (e.isOpen_image_of_subset_source hW hWe)
  have hz : (0 : ℝ) ∈ Prod.snd '' (e '' W) := ⟨e x, mem_image_of_mem e hx, h0⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho 0 hz
  have hp : r / 2 ∈ Prod.snd '' (e '' W) := hsub (by
    simp [Metric.mem_ball, abs_of_pos hr, half_lt_self hr])
  have hm : -(r / 2) ∈ Prod.snd '' (e '' W) := hsub (by
    simp [Metric.mem_ball, abs_of_pos hr, half_lt_self hr])
  obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := hp
  obtain ⟨_, ⟨z, hz, rfl⟩, h'⟩ := hm
  exact ⟨⟨y, hy, h ▸ half_pos hr⟩, ⟨z, hz, h' ▸ neg_lt_zero.mpr (half_pos hr)⟩⟩

private lemma mo_chart_transition {n : ℕ} {X : Set (Ambient n)}
    (e d : OpenPartialHomeomorph (Ambient n) (Ambient n))
    (he : ∀ y ∈ e.source, y ∈ X ↔ (e y).2 = 0)
    (hd : ∀ y ∈ d.source, y ∈ X ↔ (d y).2 = 0)
    {x : Ambient n} (hx : x ∈ X) (hxe : x ∈ e.source) (hxd : x ∈ d.source) :
    ∃ b : Bool, ∀ᶠ y in 𝓝[Xᶜ] x, moSign (e y).2 = (moSign (d y).2 ^^ b) := by
  let V := e '' (e.source ∩ d.source)
  have hV : IsOpen V := e.isOpen_image_of_subset_source (e.open_source.inter d.open_source) inter_subset_left
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV (e x) (mem_image_of_mem e ⟨hxe,hxd⟩)
  let B := Metric.ball (e x) r
  have htarget : B ⊆ e.target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hrV hz
    exact e.map_source hy.1
  have hs : ∀ z ∈ B, e.symm z ∈ e.source ∩ d.source := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hrV hz
    simpa only [e.left_inv hy.1] using hy
  let W := e.source ∩ e ⁻¹' B
  have hW : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxe, Metric.mem_ball_self hr⟩
  have hWd : W ⊆ d.source := fun y hy => by
    simpa only [e.left_inv hy.1] using (hs (e y) hy.2).2
  let G : Ambient n → ℝ := fun z => (d (e.symm z)).2
  have hG : ContinuousOn G B :=
    continuous_snd.comp_continuousOn (d.continuousOn.comp (e.symm.continuousOn.mono htarget)
      (fun z hz => (hs z hz).2))
  have hzero : ∀ z ∈ B, G z = 0 ↔ z.2 = 0 := by
    intro z hz
    have h := (hd _ (hs z hz).2).symm.trans (he _ (hs z hz).1)
    simpa only [e.right_inv (htarget hz)] using h
  have hplus : IsPreconnected (B ∩ {z : Ambient n | 0 < z.2}) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ (Fin n → ℝ) ℝ).isLinear 0)).isPreconnected
  have hminus : IsPreconnected (B ∩ {z : Ambient n | z.2 < 0}) :=
    ((convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.snd ℝ (Fin n → ℝ) ℝ).isLinear 0)).isPreconnected
  obtain ⟨⟨p,hp,hgp⟩,⟨m,hm,hgm⟩⟩ := mo_chart_both d hW hWd hxW ((hd x hxd).mp hx)
  have hn : ∀ z ∈ B ∩ {z : Ambient n | 0 < z.2}, G z ≠ 0 :=
    fun z hz h => (ne_of_gt hz.2) ((hzero z hz.1).mp h)
  have hn' : ∀ z ∈ B ∩ {z : Ambient n | z.2 < 0}, G z ≠ 0 :=
    fun z hz h => (ne_of_lt hz.2) ((hzero z hz.1).mp h)
  have np : (e p).2 ≠ 0 := fun h => (ne_of_gt hgp) ((show G (e p) = (d p).2 by simp [G,e.left_inv hp.1]).symm.trans ((hzero _ hp.2).mpr h))
  have nm : (e m).2 ≠ 0 := fun h => (ne_of_lt hgm) ((show G (e m) = (d m).2 by simp [G,e.left_inv hm.1]).symm.trans ((hzero _ hm.2).mpr h))
  have heq : ∀ a ∈ W, ∀ c ∈ W, (e a).2 ≠ 0 → (e c).2 ≠ 0 →
      moSign (e a).2 = moSign (e c).2 → moSign (d a).2 = moSign (d c).2 := by
    intro a ha c hc na nc h
    have hh : moSign (G (e a)) = moSign (G (e c)) := by
      by_cases hpa : 0 < (e a).2
      · have hpc : 0 < (e c).2 := by simpa [moSign, hpa] using h.symm
        exact mo_const_sign hplus (hG.mono inter_subset_left) hn ⟨ha.2,hpa⟩ ⟨hc.2,hpc⟩
      · have hpc : ¬ 0 < (e c).2 := by simpa [moSign, hpa] using h.symm
        exact mo_const_sign hminus (hG.mono inter_subset_left) hn'
          ⟨ha.2, lt_of_le_of_ne (le_of_not_gt hpa) na⟩ ⟨hc.2, lt_of_le_of_ne (le_of_not_gt hpc) nc⟩
    simpa only [G,e.left_inv ha.1,e.left_inv hc.1] using hh
  have hdiff : moSign (e p).2 ≠ moSign (e m).2 := by
    intro h
    have hh := heq p hp m hm np nm h
    exact (not_lt_of_ge hgm.le) (by simpa [moSign, hgp] using hh)
  refine ⟨!(moSign (e p).2), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW), self_mem_nhdsWithin] with y hy hyX
  have ny := fun h => hyX ((he y hy.1).mpr h)
  by_cases hh : moSign (e y).2 = moSign (e p).2
  · rw [hh, heq y hy p hp ny np hh]
    simp [moSign, hgp]
  · have hh' : moSign (e y).2 = moSign (e m).2 := by
      revert hh hdiff
      cases moSign (e y).2 <;> cases moSign (e p).2 <;> cases moSign (e m).2 <;> decide
    rw [heq y hy m hm ny nm hh']
    have hfalse : moSign (d m).2 = false := by simp [moSign,hgm.le]
    rw [hfalse]
    revert hh
    cases moSign (e y).2 <;> cases moSign (e p).2 <;> decide
private lemma mo_orientation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (hS : IsOpen S) (hDense : ∀ x : E, (𝓝[S] x).NeBot)
    (U : E → Set E) (ho : ∀ i, IsOpen (U i)) (hu : ∀ i, i ∈ U i)
    (s : E → E → Bool)
    (htr : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ b : Bool, ∀ᶠ y in 𝓝[S] x, s i y = (s j y ^^ b)) :
    ∃ a : E → Bool, ∀ i x, x ∈ U i →
      ∃ b : Bool, ∀ᶠ y in 𝓝 x, y ∈ S → a y = (s i y ^^ b) := by
  classical
  let R (i j x : E) (b : Bool) := ∀ᶠ y in 𝓝[S] x, s i y = (s j y ^^ b)
  let c (i j x : E) : Bool := if R i j x true then true else false
  have uniq : ∀ {i j x b d}, R i j x b → R i j x d → b = d := by
    intro i j x b d hb hd
    letI := hDense x
    obtain ⟨y,hy,hz⟩ := (hb.and hd).exists
    have hh := hy.symm.trans hz
    cases b <;> cases d <;> cases s j y <;> simp_all
  have hc : ∀ i j x, x ∈ U i → x ∈ U j → R i j x (c i j x) := by
    intro i j x hi hj
    obtain ⟨b,hb⟩ := htr i j x hi hj
    by_cases h : R i j x true
    · simpa only [c, if_pos h] using h
    · cases b
      · simpa only [c, if_neg h] using hb
      · exact (h hb).elim
  have hself : ∀ i x, x ∈ U i → c i i x = false := by
    intro i x hi
    apply uniq (hc i i x hi hi)
    exact Eventually.of_forall (by simp)
  have hcoc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      c i k x = (c j k x ^^ c i j x) := by
    intro i j k x hi hj hk
    apply uniq (hc i k x hi hk)
    filter_upwards [hc i j x hi hj, hc j k x hj hk] with y h1 h2
    rw [h1,h2,Bool.xor_assoc]
  have hloc : ∀ i j x, x ∈ U i → x ∈ U j →
      ∀ᶠ y in 𝓝 x, y ∈ U i ∧ y ∈ U j ∧ c i j y = c i j x := by
    intro i j x hi hj
    obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hc i j x hi hj)
    obtain ⟨W,hWV,hW,hxW⟩ := mem_nhds_iff.mp hV
    filter_upwards [hW.mem_nhds hxW, (ho i).mem_nhds hi, (ho j).mem_nhds hj] with y hy hyi hyj
    refine ⟨hyi,hyj,uniq (hc i j y hyi hyj) ?_⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨W,hW.mem_nhds hy,
      fun z hz => hsub ⟨hWV hz.1,hz.2⟩⟩
  let D := E × Bool
  let p : D → E := Prod.fst
  let k (i : E) (z : D) : Bool := z.2 ^^ c i z.1 z.1
  let V (i : E) (b : Bool) : Set D := {z | p z ∈ U i ∧ k i z = b}
  let seeds : Set (Set D) :=
    {v | (∃ o : Set E, IsOpen o ∧ v = p ⁻¹' o) ∨ ∃ i b, v = V i b}
  letI : TopologicalSpace D := TopologicalSpace.generateFrom seeds
  have op (o : Set E) (h : IsOpen o) : IsOpen (p ⁻¹' o) :=
    TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨o,h,rfl⟩)
  have ov (i : E) (b : Bool) : IsOpen (V i b) :=
    TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨i,b,rfl⟩)
  have cp : Continuous p := continuous_def.mpr op
  have xor_cancel (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> decide
  have change_coord (i j : E) (z : D) (hi : p z ∈ U i) (hj : p z ∈ U j) :
      k i z = (k j z ^^ c i j (p z)) := by
    dsimp [k,p] at *
    rw [hcoc i j z.1 z.1 hi hj (hu z.1), Bool.xor_assoc]
  have cov : IsCoveringMap p := by
    intro i
    let F := p ⁻¹' ({i} : Set E)
    have hdisc : DiscreteTopology F := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro z
      refine isOpen_induced_iff.mpr ⟨V i z.val.2, ov i z.val.2, ?_⟩
      have hz : p z.val = i := z.property
      ext w
      have hw : p w.val = i := w.property
      change (p w.val ∈ U i ∧ k i w.val = z.val.2) ↔ w = z
      unfold k
      change (p w.val ∈ U i ∧ (w.val.2 ^^ c i (p w.val) (p w.val)) = z.val.2) ↔ w = z
      rw [hw, hself i i (hu i)]
      simp only [Bool.xor_false, hu, true_and]
      constructor
      · intro hh
        exact Subtype.ext (Prod.ext (hw.trans hz.symm) hh)
      · rintro rfl
        rfl
    letI : DiscreteTopology F := hdisc
    let enc : Bool → F := fun b => ⟨(i,b), rfl⟩
    let A := p ⁻¹' U i
    let e : A ≃ U i × F :=
      { toFun := fun z => (⟨p z.val,z.property⟩, enc (k i z.val))
        invFun := fun z => ⟨(z.1.val, z.2.val.2 ^^ c i z.1.val z.1.val), z.1.property⟩
        left_inv := fun z => Subtype.ext (Prod.ext rfl (xor_cancel _ _))
        right_inv := by
          intro z
          refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
          exact Prod.ext (show i = z.2.val.1 from (show p z.2.val = i from z.2.property).symm) (xor_cancel _ _) }
    refine ⟨hdisc, U i, hu i, ho i, op _ (ho i), ⟨e, ?_, ?_⟩, fun _ => rfl⟩
    · apply Continuous.prodMk
      · exact (cp.comp continuous_subtype_val).subtype_mk _
      · apply continuous_def.mpr
        intro o _
        have hh : (fun z : A => enc (k i z.val)) ⁻¹' o =
            ⋃ b ∈ {b : Bool | enc b ∈ o}, (Subtype.val : A → D) ⁻¹' V i b := by
          ext z
          simp only [mem_preimage, mem_iUnion, mem_setOf_eq]
          constructor
          · intro h
            exact ⟨k i z.val,h,z.property,rfl⟩
          · rintro ⟨b,h,hz⟩
            exact hz.2 ▸ h
        rw [hh]
        exact isOpen_iUnion (fun b => isOpen_iUnion (fun _ => (ov i b).preimage continuous_subtype_val))
    · apply Continuous.subtype_mk
      apply continuous_generateFrom_iff.mpr
      intro o h
      rcases h with ⟨W,hW,rfl⟩ | ⟨j,b,rfl⟩
      · exact hW.preimage (continuous_subtype_val.comp continuous_fst)
      · apply isOpen_iff_mem_nhds.mpr
        intro z hz
        let q : U i × F → E := fun w => w.1.val
        have qcont : Continuous q := continuous_subtype_val.comp continuous_fst
        have hzj : q z ∈ U j := hz.1
        have h1 := (qcont.tendsto z).eventually (hloc j i (q z) hzj z.1.property)
        have h2 : ∀ᶠ w : U i × F in 𝓝 z, w.2 = z.2 :=
          (continuous_snd.tendsto z).eventually (show ∀ᶠ v : F in 𝓝 z.2, v = z.2 from
            (isOpen_discrete ({z.2} : Set F)).mem_nhds rfl)
        filter_upwards [h1,h2] with w hw hw'
        refine ⟨hw.1, ?_⟩
        have key (v : U i × F) (hv : q v ∈ U j) :
            k j (e.symm v).val = (v.2.val.2 ^^ c j i (q v)) := by
          rw [change_coord j i _ hv v.1.property]
          exact congrArg (fun t => t ^^ c j i (q v)) (xor_cancel _ _)
        change k j (e.symm w).val = b
        change w.2 = z.2 at hw'
        rw [key w hw.1, hw.2.2, hw', ← key z hzj]
        exact hz.2
  let H : C(↑unitInterval × E,E) := ⟨fun z => (z.1 : ℝ) • z.2, by fun_prop⟩
  let f0 : C(E,D) := ContinuousMap.const E (0,false)
  have h0 (a : E) : H (0,a) = p (f0 a) := by simp [H,f0,p]
  let L := cov.liftHomotopy H f0 h0
  let l : E → D := fun x => L (1,x)
  have cl : Continuous l := L.continuous.comp (continuous_const.prodMk continuous_id)
  have lp (x : E) : p (l x) = x := by
    have h := congrFun (cov.liftHomotopy_lifts H f0 h0) (1,x)
    simpa [H,l,L] using h
  refine ⟨fun x => s x x ^^ (l x).2, ?_⟩
  intro i x hx
  let b := k i (l x)
  have hxv : l x ∈ V i b := ⟨by simpa only [lp] using hx,rfl⟩
  refine ⟨b, ?_⟩
  filter_upwards [((ov i b).preimage cl).mem_nhds hxv] with y hy hyS
  have hyi : y ∈ U i := by simpa only [lp] using hy.1
  have hh : s i y = (s y y ^^ c i y y) :=
    Filter.EventuallyEq.eq_of_nhdsWithin (hc i y y hyi (hu y)) hyS
  have hb : ((l y).2 ^^ c i y y) = b := by
    have hh' : (l y).1 = y := lp y
    simpa only [k,hh'] using hy.2
  rw [hh, ← hb]
  cases s y y <;> cases (l y).2 <;> cases c i y y <;> decide
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_423480.main := by
  classical
  intro n X _ hcompact hX
  let E := Ambient n
  let C := {e : OpenPartialHomeomorph E E //
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, y ∈ X ↔ (e y).2 = 0}
  have localChart (x : E) (hx : x ∈ X) : ∃ e : C, x ∈ e.val.source := by
    obtain ⟨e,he,hf,hg,h⟩ := hX x hx
    exact ⟨⟨e,hf,hg,h⟩,he⟩
  let D (x : E) (hx : x ∈ X) : C := (localChart x hx).choose
  let U (x : E) : Set E := if hx : x ∈ X then (D x hx).val.source else Xᶜ
  let g (x y : E) : ℝ := if hx : x ∈ X then ((D x hx).val y).2 else 1
  have Uopen (i : E) : IsOpen (U i) := by
    by_cases h : i ∈ X
    · simpa only [U,dif_pos h] using (D i h).val.open_source
    · simpa only [U,dif_neg h,mem_compl_iff] using hcompact.isClosed.isOpen_compl
  have Uself (i : E) : i ∈ U i := by
    by_cases h : i ∈ X
    · simpa only [U,dif_pos h] using (localChart i h).choose_spec
    · simpa only [U,dif_neg h,mem_compl_iff] using h
  have gsmooth (i : E) : ContDiffOn ℝ ∞ (g i) (U i) := by
    by_cases h : i ∈ X
    · simpa only [g,U,dif_pos h] using (D i h).property.1.snd
    · simpa only [g,U,dif_neg h] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E => (1 : ℝ)) Xᶜ)
  have gzero (i y : E) (hy : y ∈ U i) : g i y = 0 ↔ y ∈ X := by
    by_cases h : i ∈ X
    · simp only [U,dif_pos h] at hy
      simpa only [g,dif_pos h] using ((D i h).property.2.2 y hy).symm
    · simp only [U,dif_neg h] at hy
      simp [g,h,show y ∉ X from hy]
  have hDense (x : E) : (𝓝[Xᶜ] x).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    by_cases h : x ∈ X
    · apply mem_closure_iff.mpr
      intro W hW hx
      let e := (D x h).val
      have he : x ∈ e.source := (localChart x h).choose_spec
      obtain ⟨⟨y,hy,hpos⟩,_⟩ :=
        mo_chart_both e (hW.inter e.open_source) inter_subset_right ⟨hx,he⟩
          (((D x h).property.2.2 x he).mp h)
      exact ⟨y,hy.1,fun hyX => (ne_of_gt hpos) (((D x h).property.2.2 y hy.2).mp hyX)⟩
    · exact subset_closure h
  have htr (i j x : E) (hi : x ∈ U i) (hj : x ∈ U j) :
      ∃ b : Bool, ∀ᶠ y in 𝓝[Xᶜ] x, moSign (g i y) = (moSign (g j y) ^^ b) := by
    by_cases hx : x ∈ X
    · have hix : i ∈ X := by
        by_contra h
        exact (show x ∉ X by simpa only [U,dif_neg h,mem_compl_iff] using hi) hx
      have hjx : j ∈ X := by
        by_contra h
        exact (show x ∉ X by simpa only [U,dif_neg h,mem_compl_iff] using hj) hx
      simp only [U,dif_pos hix,dif_pos hjx] at hi hj
      simpa only [g,dif_pos hix,dif_pos hjx] using
        mo_chart_transition (D i hix).val (D j hjx).val (D i hix).property.2.2
          (D j hjx).property.2.2 hx hi hj
    · have loc (k : E) (hk : x ∈ U k) :
          ∀ᶠ y in 𝓝 x, moSign (g k y) = moSign (g k x) := by
        have hcont := ((gsmooth k).contDiffAt ((Uopen k).mem_nhds hk)).continuousAt
        have hn : g k x ≠ 0 := fun h => hx ((gzero k x hk).mp h)
        rcases lt_or_gt_of_ne hn with hn | hn
        · filter_upwards [hcont.eventually_lt continuousAt_const hn] with y hy
          simp [moSign, not_lt_of_ge hn.le, not_lt_of_ge (show g k y < 0 from hy).le]
        · filter_upwards [continuousAt_const.eventually_lt hcont hn] with y hy
          simp [moSign, hn, show 0 < g k y from hy]
      refine ⟨moSign (g j x) ^^ moSign (g i x), ?_⟩
      filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (loc i hi),
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (loc j hj)] with y h1 h2
      rw [h1,h2]
      cases moSign (g i x) <;> cases moSign (g j x) <;> decide
  obtain ⟨a,ha⟩ := mo_orientation Xᶜ hcompact.isClosed.isOpen_compl hDense U Uopen Uself
    (fun i y => moSign (g i y)) htr
  have neighborhoods (i : E) : ∃ b : Bool, ∃ V : Set E, IsOpen V ∧ i ∈ V ∧
      V ⊆ U i ∧ ∀ y ∈ V, y ∉ X → a y = (moSign (g i y) ^^ b) := by
    obtain ⟨b,hb⟩ := ha i i (Uself i)
    obtain ⟨V,hV,hVo,hi⟩ := eventually_nhds_iff.mp hb
    exact ⟨b,V ∩ U i,hVo.inter (Uopen i),⟨hi,Uself i⟩,inter_subset_right,
      fun y hy => hV y hy.1⟩
  choose b V hVo hVi hVU hVa using neighborhoods
  let m (i : E) : ℝ := if b i then -1 else 1
  let G (i y : E) : ℝ := m i * g i y
  have mm (i : E) : m i * m i = 1 := by cases h : b i <;> norm_num [m,h]
  have mn (i : E) : m i ≠ 0 := by
    intro h
    simpa [h] using mm i
  have Gzero (i y : E) (hy : y ∈ V i) : G i y = 0 ↔ y ∈ X := by
    simp [G, mn, gzero i y (hVU i hy)]
  have Gsign (i y : E) (hy : y ∈ V i) (h : y ∉ X) : moSign (G i y) = a y := by
    have hn : g i y ≠ 0 := fun hh => h ((gzero i y (hVU i hy)).mp hh)
    rw [hVa i y hy h]
    rcases lt_or_gt_of_ne hn with hh | hh <;> cases hb : b i <;>
      simp [G,m,hb,moSign,hh,hh.le]
  have Gsmooth (i : E) : ContDiffOn ℝ ∞ (G i) (U i) := contDiffOn_const.mul (gsmooth i)
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E))
    isClosed_univ V hVo (fun x _ => mem_iUnion.mpr ⟨x,hVi x⟩)
  let f (y : E) : ℝ := ∑ᶠ i, w i y * G i y
  have hf : ContDiff ℝ ∞ f := by
    apply ContMDiff.contDiff
    exact w.contMDiff_finsum_smul (fun i y hy =>
      ((Gsmooth i).contDiffAt ((Uopen i).mem_nhds (hVU i (hw i hy)))).contMDiffAt)
  have fin (y : E) : {i | w i y ≠ 0}.Finite := w.locallyFinite.point_finite y
  have wV (i y : E) (h : w i y ≠ 0) : y ∈ V i := hw i (subset_closure h)
  have wpos (y : E) : ∃ i, 0 < w i y := by
    by_contra! h
    have hz : ∀ i, w i y = 0 := fun i => le_antisymm (h i) (w.nonneg i y)
    simpa [hz] using w.sum_eq_one (mem_univ y)
  have comp (y : E) (i : E) (hi : y ∈ V i) (q : ℝ) (hq : q = 1 ∨ q = -1)
      (hp : 0 < q * G i y) (hwi : w i y ≠ 0) : w i y * (q * G i y) ≤ q * f y := by
    have hy : y ∉ X := by
      intro h
      rw [(Gzero i y hi).mpr h,mul_zero] at hp
      exact lt_irrefl _ hp
    have nonneg (j : E) : 0 ≤ q * (w j y * G j y) := by
      by_cases hj : w j y = 0
      · simp [hj]
      have h := (Gsign j y (wV j y hj) hy).trans (Gsign i y hi hy).symm
      have hz : G j y ≠ 0 := fun h => hy ((Gzero j y (wV j y hj)).mp h)
      rw [mul_left_comm]
      apply mul_nonneg (w.nonneg j y)
      rcases hq with rfl | rfl
      · simp only [one_mul] at hp ⊢
        exact le_of_lt (by simpa [moSign,hp] using h)
      · simp only [neg_one_mul] at hp ⊢
        have hh : ¬ 0 < G j y := by simpa [moSign,not_lt_of_ge (neg_pos.mp hp).le] using h
        exact neg_nonneg.mpr (le_of_not_gt hh)
    let T := (fin y).toFinset
    have hT : i ∈ T := by simpa [T] using hwi
    have hh : f y = ∑ j ∈ T, w j y * G j y := by
      apply finsum_eq_sum_of_support_subset
      intro j hj
      have hh : w j y ≠ 0 := fun h => hj (by simp [h])
      simpa [T] using hh
    rw [hh, Finset.mul_sum, ← mul_left_comm]
    exact Finset.single_le_sum (fun j _ => nonneg j) hT
  have fzero (y : E) : f y = 0 ↔ y ∈ X := by
    constructor
    · intro hy
      by_contra h
      obtain ⟨i,hi⟩ := wpos y
      have hv := wV i y (ne_of_gt hi)
      have hz : G i y ≠ 0 := fun hh => h ((Gzero i y hv).mp hh)
      rcases lt_or_gt_of_ne hz with hp | hp
      · have hh := comp y i hv (-1) (Or.inr rfl) (by linarith) (ne_of_gt hi)
        rw [hy,mul_zero] at hh
        exact (not_le_of_gt (mul_pos hi (by linarith))) hh
      · have hh := comp y i hv 1 (Or.inl rfl) (by simpa using hp) (ne_of_gt hi)
        rw [hy,mul_zero] at hh
        exact (not_le_of_gt (mul_pos hi (by simpa using hp))) hh
    · intro hy
      apply finsum_eq_zero_of_forall_eq_zero
      intro i
      by_cases h : w i y = 0
      · simp [h]
      · simp [(Gzero i y (wV i y h)).mpr hy]
  refine ⟨f,hf,Set.ext (fun y => (fzero y).symm),?_⟩
  intro x hx
  have hxX := (fzero x).mp hx
  apply LinearMap.surjective_of_ne_zero (f := (fderiv ℝ f x).toLinearMap)
  intro hfd
  have hfd' : fderiv ℝ f x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun hfd v
  obtain ⟨i,hi⟩ := wpos x
  have hxi := wV i x (ne_of_gt hi)
  have hiX : i ∈ X := by
    by_contra h
    exact (show x ∉ X by simpa only [U,dif_neg h,mem_compl_iff] using hVU i hxi) hxX
  let e := (D i hiX).val
  have he : x ∈ e.source := by simpa only [U,dif_pos hiX] using hVU i hxi
  have hex : (e x).2 = 0 := ((D i hiX).property.2.2 x he).mp hxX
  let P (t : ℝ) : E := ((e x).1,m i * t)
  have hP0 : P 0 = e x := Prod.ext rfl (by simp [P,hex])
  have hPc : Continuous P :=
    continuous_const.prodMk (continuous_const.mul continuous_id)
  let γ (t : ℝ) := e.symm (P t)
  have hγ0 : γ 0 = x := by simp [γ,hP0,e.left_inv he]
  have hdE : DifferentiableAt ℝ e.symm (P 0) :=
    ((D i hiX).property.2.1.contDiffAt (e.open_target.mem_nhds (by rw [hP0]; exact e.map_source he))).differentiableAt (by simp)
  have hdP : DifferentiableAt ℝ P 0 :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).mul differentiableAt_id)
  have hdγ : DifferentiableAt ℝ γ 0 := hdE.comp 0 hdP
  have hfdγ : HasFDerivAt f (0 : E →L[ℝ] ℝ) (γ 0) := by
    rw [hγ0, ← hfd']
    exact (hf.differentiable (by simp) x).hasFDerivAt
  have hd : HasDerivAt (fun t => f (γ t)) 0 0 := by
    simpa [Function.comp_def] using hfdγ.comp_hasDerivAt 0 hdγ.hasDerivAt
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, P t ∈ e.target ∧ γ t ∈ V i ∧ 0 < w i (γ t) := by
    have hγc := hdγ.continuousAt
    have hcwi : ContinuousAt (fun y : E => w i y) x := (w i).property.contDiff.continuous.continuousAt
    have hc : ContinuousAt (fun t => w i (γ t)) 0 := by
      apply ContinuousAt.comp _ hγc
      simpa only [hγ0] using hcwi
    exact ((hPc.tendsto 0).eventually (e.open_target.mem_nhds (by rw [hP0]; exact e.map_source he))).and
      ((hγc.tendsto.eventually (mem_nhds_iff.mpr ⟨V i,subset_rfl,hVo i,hγ0.symm ▸ hxi⟩)).and
        (continuousAt_const.eventually_lt hc (by simpa only [hγ0] using hi)))
  have hb : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0,
      w i (γ t) ≤ t⁻¹ * (f (γ (0 + t)) - f (γ 0)) := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with t ht ht'
    have htpos : 0 < t := ht'
    have hG : G i (γ t) = t := by
      have heq : e (γ t) = P t := e.right_inv ht.1
      simp only [G,g,dif_pos hiX,show (D i hiX).val = e from rfl,heq,P]
      rw [← mul_assoc,mm,one_mul]
    have hb' := comp (γ t) i ht.2.1 1 (Or.inl rfl)
      (by simpa [hG] using htpos) (ne_of_gt ht.2.2)
    simp only [one_mul,hG] at hb'
    simpa [zero_add,hγ0,hx,div_eq_inv_mul] using (le_div_iff₀ htpos).mpr hb'
  have hwlim : Tendsto (fun t => w i (γ t)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (w i x)) := by
    have hc : ContinuousAt (fun t => w i (γ t)) 0 :=
      ((w i).property.contDiff.continuous.continuousAt).comp hdγ.continuousAt
    simpa only [hγ0] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝 0)
  haveI : (𝓝[Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim := hd.tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from
      fun t ht => ne_of_gt ht))
  exact (not_le_of_gt hi) (le_of_tendsto_of_tendsto hwlim hlim hb)
