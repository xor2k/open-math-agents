import OMAStatements.S_mo_419306

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open OMA.S_mo_419306

namespace OMA.Lift419306

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {m q : ℕ} {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace (E m) M] [ChartedSpace (E q) Q]

private structure Coordinates (p : M → Q) (x : M) where
  src : OpenPartialHomeomorph M (E m)
  dst : OpenPartialHomeomorph Q (E q)
  mem_src : x ∈ src.source
  src_atlas : src ∈ IsManifold.maximalAtlas (EuclideanModel m) ∞ M
  dst_atlas : dst ∈ IsManifold.maximalAtlas (EuclideanModel q) ∞ Q
  maps : MapsTo p src.source dst.source
  lin : E m →L[ℝ] E q
  right : E q →L[ℝ] E m
  lin_right : ∀ z, lin (right z) = z
  eqn : ∀ y ∈ src.source, dst (p y) = lin (src y)

private theorem coordinates {p : M → Q} {x : M}
    (h : IsSubmersionAt (EuclideanModel m) (EuclideanModel q) ∞ p x) :
    Nonempty (Coordinates (m := m) (q := q) p x) := by
  obtain ⟨F, h⟩ := h
  change ∃ (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F), _ at h
  obtain ⟨i, j, h⟩ := h
  let := i
  let := j
  change IsSubmersionAtOfComplement F (EuclideanModel m) (EuclideanModel q) ∞ p x at h
  refine ⟨⟨h.domChart, h.codChart, h.mem_domChart_source,
    h.domChart_mem_maximalAtlas, h.codChart_mem_maximalAtlas,
    h.source_subset_preimage_source,
    (ContinuousLinearMap.fst ℝ (E q) F).comp h.equiv.toContinuousLinearMap,
    h.equiv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (E q) F),
    ?_, ?_⟩⟩
  · intro z
    change (h.equiv (h.equiv.symm (z, 0))).1 = z
    rw [h.equiv.apply_symm_apply]
  · intro y hy
    have hyt : h.domChart y ∈ (h.domChart.extend (EuclideanModel m)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      change h.domChart y ∈ id ⁻¹' h.domChart.target ∩ range id
      exact ⟨h.domChart.map_source hy, ⟨h.domChart y, rfl⟩⟩
    have hh := h.writtenInCharts hyt
    change h.codChart (p (h.domChart.symm (h.domChart y))) = (h.equiv (h.domChart y)).1 at hh
    rw [h.domChart.left_inv hy] at hh
    exact hh

private def LiftsOn (p : M → Q) (γ : ℝ → Q) (s : Set ℝ) : Prop :=
  ∃ f : ℝ → M, ContMDiffOn 𝓘(ℝ) (EuclideanModel m) ∞ f s ∧ EqOn (p ∘ f) γ s

private theorem neighborhood_lift {p : M → Q} {γ : ℝ → Q} {s : Set ℝ} {c : ℝ}
    (hg : ContMDiffOn 𝓘(ℝ) (EuclideanModel q) ∞ γ s) (hc : c ∈ s)
    {x : M} (hx : p x = γ c) (D : Coordinates (m := m) (q := q) p x) :
    ∃ U : Set ℝ, IsOpen U ∧ c ∈ U ∧ LiftsOn (m := m) p γ (s ∩ U) := by
  let v : E q → E m := fun z => D.src x + D.right (z - D.dst (p x))
  have hv : ContDiff ℝ ∞ v := by
    dsimp [v]
    fun_prop
  have hvc : v (D.dst (γ c)) = D.src x := by simp [v, ← hx]
  have hdst : γ c ∈ D.dst.source := hx ▸ D.maps D.mem_src
  have hγ := (hg c hc).continuousWithinAt
  have he : ∀ᶠ t in 𝓝[s] c, γ t ∈ D.dst.source :=
    hγ.preimage_mem_nhdsWithin (D.dst.open_source.mem_nhds hdst)
  have hc' : ContinuousWithinAt (v ∘ D.dst ∘ γ) s c :=
    hv.continuous.continuousAt.comp_continuousWithinAt
      ((D.dst.continuousAt hdst).comp_continuousWithinAt hγ)
  have ht : ∀ᶠ t in 𝓝[s] c, v (D.dst (γ t)) ∈ D.src.target := by
    apply hc'.preimage_mem_nhdsWithin
    simpa [Function.comp_def, hvc] using D.src.open_target.mem_nhds (D.src.map_source D.mem_src)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (he.and ht)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  let U := Metric.ball c r
  have hgood : ∀ t ∈ s ∩ U, γ t ∈ D.dst.source ∧ v (D.dst (γ t)) ∈ D.src.target :=
    fun t ht => hsub ⟨hrV ht.2, ht.1⟩
  have hh : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E m) ∞ (v ∘ D.dst ∘ γ) (s ∩ U) :=
    hv.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas D.dst_atlas).comp (hg.mono inter_subset_left)
        (fun t ht => (hgood t ht).1))
  refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self hr, D.src.symm ∘ v ∘ D.dst ∘ γ,
    (contMDiffOn_symm_of_mem_maximalAtlas D.src_atlas).comp hh
      (fun t ht => (hgood t ht).2), ?_⟩
  intro t ht
  have hw := (hgood t ht).2
  have hsrc := D.src.mapsTo_symm hw
  change p (D.src.symm (v (D.dst (γ t)))) = γ t
  apply D.dst.injOn (D.maps hsrc) (hgood t ht).1
  rw [D.eqn _ hsrc, D.src.right_inv hw]
  simp [v, map_add, D.lin_right, ← D.eqn x D.mem_src]

private theorem interpolate {p : M → Q} {γ : ℝ → Q} {s U V : Set ℝ} {c : ℝ}
    (hc : c ∈ s) (hUc : U ∈ 𝓝 c) (hVc : V ∈ 𝓝 c)
    {f g : ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ) (EuclideanModel m) ∞ f (s ∩ U))
    (hg : ContMDiffOn 𝓘(ℝ) (EuclideanModel m) ∞ g (s ∩ V))
    (hfp : EqOn (p ∘ f) γ (s ∩ U)) (hgp : EqOn (p ∘ g) γ (s ∩ V))
    (hfg : f c = g c) (D : Coordinates (m := m) (q := q) p (f c)) :
    ∃ r > 0, ∃ k : ℝ → M,
      ContMDiffOn 𝓘(ℝ) (EuclideanModel m) ∞ k (s ∩ Metric.ball c r) ∧
      EqOn (p ∘ k) γ (s ∩ Metric.ball c r) ∧
      (∀ t ∈ s ∩ Metric.ball c r, t ≤ c - r / 3 → k t = f t) ∧
      (∀ t ∈ s ∩ Metric.ball c r, c + r / 3 ≤ t → k t = g t) := by
  obtain ⟨R, hR, hRsub⟩ :=
    Metric.mem_nhds_iff.mp (D.src.open_target.mem_nhds (D.src.map_source D.mem_src))
  let B := Metric.ball (D.src (f c)) R
  let T := D.src.source ∩ D.src ⁻¹' B
  have hT : T ∈ 𝓝 (f c) :=
    inter_mem (D.src.open_source.mem_nhds D.mem_src)
      ((D.src.continuousAt D.mem_src).preimage_mem_nhds (Metric.ball_mem_nhds _ hR))
  have hfT : f ⁻¹' T ∈ 𝓝[s] c :=
    ((hf c ⟨hc, mem_of_mem_nhds hUc⟩).continuousWithinAt.mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin s hUc)).preimage_mem_nhdsWithin hT
  have hgT : g ⁻¹' T ∈ 𝓝[s] c :=
    ((hg c ⟨hc, mem_of_mem_nhds hVc⟩).continuousWithinAt.mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin s hVc)).preimage_mem_nhdsWithin (hfg ▸ hT)
  obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem hfT hgT)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (inter_mem hUc hVc))
  let J := s ∩ Metric.ball c r
  have hU : J ⊆ s ∩ U := fun _ ht => ⟨ht.1, (hrsub ht.2).2.1⟩
  have hV : J ⊆ s ∩ V := fun _ ht => ⟨ht.1, (hrsub ht.2).2.2⟩
  have hb : ∀ t ∈ J, f t ∈ T ∧ g t ∈ T :=
    fun t ht => hWsub ⟨(hrsub ht.2).1, ht.1⟩
  let w : ℝ → ℝ := fun t => Real.smoothTransition ((t - (c - r / 3)) / (2 * r / 3))
  let z : ℝ → E m := fun t => (1 - w t) • D.src (f t) + w t • D.src (g t)
  have hw : ContDiff ℝ ∞ w := by
    apply Real.smoothTransition.contDiff.comp
    fun_prop
  have hf' : ContDiffOn ℝ ∞ (D.src ∘ f) J :=
    ((contMDiffOn_of_mem_maximalAtlas D.src_atlas).comp (hf.mono hU)
      (fun t ht => (hb t ht).1.1)).contDiffOn
  have hg' : ContDiffOn ℝ ∞ (D.src ∘ g) J :=
    ((contMDiffOn_of_mem_maximalAtlas D.src_atlas).comp (hg.mono hV)
      (fun t ht => (hb t ht).2.1)).contDiffOn
  have hz : ContDiffOn ℝ ∞ z J :=
    ((contDiffOn_const.sub hw.contDiffOn).smul hf').add (hw.contDiffOn.smul hg')
  have hzB : MapsTo z J B := by
    intro t ht
    exact (convex_ball _ _) (hb t ht).1.2 (hb t ht).2.2
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)
  have hzt : MapsTo z J D.src.target := fun t ht => hRsub (hzB ht)
  let k := D.src.symm ∘ z
  refine ⟨r, hr, k, (contMDiffOn_symm_of_mem_maximalAtlas D.src_atlas).comp hz.contMDiffOn hzt,
    ?_, ?_, ?_⟩
  · intro t ht
    have hks : k t ∈ D.src.source := D.src.mapsTo_symm (hzt ht)
    have hft := (hb t ht).1.1
    have hgt := (hb t ht).2.1
    have hpft : p (f t) = γ t := hfp (hU ht)
    have hpgt : p (g t) = γ t := hgp (hV ht)
    change p (k t) = γ t
    apply D.dst.injOn (D.maps hks) (hpft ▸ D.maps hft)
    rw [D.eqn _ hks, show D.src (k t) = z t from D.src.right_inv (hzt ht)]
    dsimp [z]
    rw [map_add, map_smul, map_smul, ← D.eqn _ hft, ← D.eqn _ hgt, hpft, hpgt,
      ← add_smul, sub_add_cancel, one_smul]
  · intro t ht hleft
    have hw0 : w t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hleft) (by positivity))
    have hz0 : z t = D.src (f t) := by simp [z, hw0]
    exact (congrArg D.src.symm hz0).trans (D.src.left_inv (hb t ht).1.1)
  · intro t ht hright
    have hw1 : w t = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity : 0 < 2 * r / 3)).2 (by linarith))
    have hz1 : z t = D.src (g t) := by simp [z, hw1]
    exact (congrArg D.src.symm hz1).trans (D.src.left_inv (hb t ht).2.1)

private theorem glue {p : M → Q} {γ : ℝ → Q} {s U V : Set ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hc : c ∈ s)
    (hU : IsOpen U) (hV : IsOpen V)
    (haU : Icc a c ⊆ U) (hbV : Icc c b ⊆ V)
    (hf : LiftsOn (m := m) p γ (s ∩ U)) (hg : LiftsOn (m := m) p γ (s ∩ V))
    (hcoord : ∀ x, Nonempty (Coordinates (m := m) (q := q) p x))
    (hmove : ∀ x y, p x = p y → ∃ A : M → M,
      ContMDiff (EuclideanModel m) (EuclideanModel m) ∞ A ∧
        (∀ z, p (A z) = p z) ∧ A y = x) :
    ∃ W : Set ℝ, IsOpen W ∧ Icc a b ⊆ W ∧ LiftsOn (m := m) p γ (s ∩ W) := by
  obtain ⟨f, hf, hfp⟩ := hf
  obtain ⟨g, hg, hgp⟩ := hg
  have hcU := haU ⟨hac, le_rfl⟩
  have hcV := hbV ⟨le_rfl, hcb⟩
  obtain ⟨A, hA, hAp, hAfg⟩ := hmove (f c) (g c) ((hfp ⟨hc, hcU⟩).trans (hgp ⟨hc, hcV⟩).symm)
  obtain ⟨D⟩ := hcoord (f c)
  obtain ⟨r, hr, k, hk, hkp, hkl, hkr⟩ :=
    interpolate hc (hU.mem_nhds hcU) (hV.mem_nhds hcV) hf (hA.comp_contMDiffOn hg)
      hfp (fun t ht => (hAp (g t)).trans (hgp ht)) hAfg.symm D
  let L := U ∩ Iio (c - r / 3)
  let R := V ∩ Ioi (c + r / 3)
  let B := Metric.ball c r
  let W := (L ∪ B) ∪ R
  let F : ℝ → M := fun t => if t < c - r / 3 then f t else
    if c + r / 3 < t then A (g t) else k t
  have hL : IsOpen L := hU.inter isOpen_Iio
  have hR : IsOpen R := hV.inter isOpen_Ioi
  have hB : IsOpen B := Metric.isOpen_ball
  have hFL : EqOn F f (s ∩ L) := fun t ht => if_pos ht.2.2
  have hFR : EqOn F (A ∘ g) (s ∩ R) := by
    intro t ht
    have ht' : c + r / 3 < t := ht.2.2
    have hn : ¬ t < c - r / 3 := by linarith
    simp [F, hn, ht']
  have hFB : EqOn F k (s ∩ B) := by
    intro t ht
    by_cases hl : t < c - r / 3
    · simpa only [F, if_pos hl] using (hkl t ht hl.le).symm
    · by_cases hr' : c + r / 3 < t
      · simpa only [F, if_neg hl, if_pos hr', Function.comp_apply] using (hkr t ht hr'.le).symm
      · simp [F, hl, hr']
  have hcover : Icc a b ⊆ W := by
    intro t ht
    by_cases hl : t < c - r / 3
    · exact Or.inl (Or.inl ⟨haU ⟨ht.1, by linarith⟩, hl⟩)
    by_cases hr' : c + r / 3 < t
    · exact Or.inr ⟨hbV ⟨by linarith, ht.2⟩, hr'⟩
    · left
      right
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hl' := le_of_not_gt hl
      have hr'' := le_of_not_gt hr'
      constructor <;> linarith
  refine ⟨W, (hL.union hB).union hR, hcover, F, ?_, ?_⟩
  · intro t ht
    have localize (O : Set ℝ) (ho : IsOpen O) (hto : t ∈ O)
        (hsmooth : ContMDiffOn 𝓘(ℝ) (EuclideanModel m) ∞ F (s ∩ O)) :
        ContMDiffWithinAt 𝓘(ℝ) (EuclideanModel m) ∞ F (s ∩ W) t :=
      (hsmooth t ⟨ht.1, hto⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (s ∩ W) (ho.mem_nhds hto))
          (fun _ hz => ⟨hz.1.1, hz.2⟩))
    rcases ht.2 with (htL | htB) | htR
    · exact localize L hL htL ((hf.mono (fun _ hz => ⟨hz.1, hz.2.1⟩)).congr hFL)
    · exact localize B hB htB (hk.congr hFB)
    · exact localize R hR htR (((hA.comp_contMDiffOn hg).mono
        (fun _ hz => ⟨hz.1, hz.2.1⟩)).congr hFR)
  · intro t ht
    change p (F t) = γ t
    rcases ht.2 with (htL | htB) | htR
    · rw [hFL ⟨ht.1, htL⟩]
      exact hfp ⟨ht.1, htL.1⟩
    · rw [hFB ⟨ht.1, htB⟩]
      exact hkp ⟨ht.1, htB⟩
    · rw [hFR ⟨ht.1, htR⟩]
      exact (hAp _).trans (hgp ⟨ht.1, htR.1⟩)

private theorem interval_lift {p : M → Q} {γ : ℝ → Q} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ) (EuclideanModel q) ∞ γ (Icc a b))
    (honto : Function.Surjective p)
    (hsub : ∀ x, IsSubmersionAt (EuclideanModel m) (EuclideanModel q) ∞ p x)
    (hmove : ∀ x y, p x = p y → ∃ A : M → M,
      ContMDiff (EuclideanModel m) (EuclideanModel m) ∞ A ∧
        (∀ z, p (A z) = p z) ∧ A y = x) :
    LiftsOn (m := m) p γ (Icc a b) := by
  have hloc (c : Icc a b) : ∃ U : Set ℝ,
      IsOpen U ∧ (c : ℝ) ∈ U ∧ LiftsOn (m := m) p γ (Icc a b ∩ U) := by
    obtain ⟨x, hx⟩ := honto (γ c)
    obtain ⟨D⟩ := coordinates (hsub x)
    exact neighborhood_lift hγ c.property hx D
  choose U hU hmem hlift using hloc
  let C : Icc a b → Set (Icc a b) := fun i => Subtype.val ⁻¹' U i
  have hC i : IsOpen (C i) := (hU i).preimage continuous_subtype_val
  have hcover : univ ⊆ ⋃ i, C i := fun t _ => mem_iUnion.mpr ⟨t, hmem t⟩
  obtain ⟨t, ht0, hmono, ⟨N, hN⟩, hseg⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hC hcover
  have hpartial (n : ℕ) : ∃ W : Set ℝ, IsOpen W ∧ Icc a (t n : ℝ) ⊆ W ∧
      LiftsOn (m := m) p γ (Icc a b ∩ W) := by
    induction n with
    | zero =>
      refine ⟨U (t 0), hU _, ?_, hlift _⟩
      intro x hx
      have he : x = (t 0 : ℝ) := le_antisymm hx.2 (by rw [ht0]; exact hx.1)
      exact he ▸ hmem (t 0)
    | succ n ih =>
      obtain ⟨W, hW, hWs, hWl⟩ := ih
      obtain ⟨i, hi⟩ := hseg n
      have htn : (t n : ℝ) ≤ t (n + 1) := hmono (Nat.le_succ n)
      have hUi : Icc (t n : ℝ) (t (n + 1) : ℝ) ⊆ U i := by
        intro x hx
        have hxab : x ∈ Icc a b :=
          ⟨(t n).property.1.trans hx.1, hx.2.trans (t (n + 1)).property.2⟩
        exact hi (show (⟨x, hxab⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from hx)
      exact glue (t n).property.1 htn (t n).property hW (hU i) hWs hUi hWl (hlift i)
        (fun x => coordinates (hsub x)) hmove
  obtain ⟨W, _, hWs, f, hf, hfp⟩ := hpartial N
  rw [hN N le_rfl] at hWs
  exact ⟨f, hf.mono (fun _ ht => ⟨ht, hWs ht⟩), fun _ ht => hfp ⟨ht, hWs ht⟩⟩

end OMA.Lift419306

theorem OMA.solution : type_of% @OMA.S_mo_419306.main := by
  intro dG dM dQ G M
  intro _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _
  intro _ _ _ _
  intro π hπ a b hab γ hγ
  classical
  have honto : Function.Surjective π := by
    intro z
    induction z using Quotient.inductionOn with
    | _ x => exact ⟨x, rfl⟩
  have hmove (x y : M) (hxy : π x = π y) : ∃ A : M → M,
      ContMDiff (EuclideanModel dM) (EuclideanModel dM) ∞ A ∧
        (∀ z, π (A z) = π z) ∧ A y = x := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact hxy))
    refine ⟨(g • ·), ContMDiffSMul.contMDiff_const_smul (I := EuclideanModel dG) g, ?_, hg⟩
    intro z
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
  obtain ⟨f, hf, hfp⟩ := OMA.Lift419306.interval_lift hab hγ honto hπ hmove
  refine ⟨fun t => f t, ?_, ?_⟩
  · exact hf.congr (fun t ht => by
      change f (projIcc a b hab t : ℝ) = f t
      rw [projIcc_of_mem hab ht])
  · funext t
    have hh := hfp t.property
    change π (f t) = γ (projIcc a b hab t) at hh
    rwa [projIcc_of_mem hab t.property] at hh
