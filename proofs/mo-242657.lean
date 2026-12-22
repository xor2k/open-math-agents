import OMAStatements.S_mo_242657
open Set TopologicalSpace Filter Function Metric
open scoped Manifold ContDiff lp Topology BigOperators Function
open OMA.S_mo_242657
namespace OMA_Helpers
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

lemma combine {S K W : Set M} (hS : IsOpen S) (hW : closure W ⊆ S)
    (hK : K ⊆ S) (a b : ℕ → M → ℝ)
    (ha : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (a i) S)
    (hb : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (b i) S)
    (hz : ∀ i x, x ∈ S → x ∉ W → a i x = 0)
    (ho : ∀ i x, x ∈ K → a i x + b i x = 1)
    (hc : ∀ x ∈ S, ∃ i, ∀ᶠ y in 𝓝 x, b i y = 0) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ support f ⊆ W ∧ EqOn f 1 K := by
  classical
  let p : ℕ → (M → ℝ) × (M → ℝ) := Nat.rec (0, 1)
    (fun i q => (fun x => q.1 x + q.2 x * a i x, fun x => q.2 x * b i x))
  have sm (i : ℕ) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (p i).1 S ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (p i).2 S := by
    induction i with
    | zero => exact ⟨contMDiffOn_const, contMDiffOn_const⟩
    | succ i ih => exact ⟨ih.1.add (ih.2.mul (ha i)), ih.2.mul (hb i)⟩
  let f := S.indicator (fun x => limUnder atTop fun n => (p n).1 x)
  have stop (x : M) (hx : x ∈ S) (i : ℕ) (hi : b i x = 0) :
      f x = (p (i+1)).1 x := by
    rw [show f x = _ from indicator_of_mem hx _]
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    suffices (p n).1 x = (p (i+1)).1 x ∧ (p n).2 x = 0 from this.1.symm
    induction n, hn using Nat.le_induction with
    | base => simp [p, hi]
    | succ n _ ih =>
      change (p n).1 x + (p n).2 x * a n x = _ ∧ (p n).2 x * b n x = 0
      rw [ih.1, ih.2]; simp
  have sub : support f ⊆ W := by
    intro x hx
    by_contra h
    apply hx
    by_cases hs : x ∈ S
    · obtain ⟨i, hi⟩ := hc x hs
      rw [stop x hs i hi.self_of_nhds]
      suffices ∀ n, (p n).1 x = 0 from this (i+1)
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change (p n).1 x + (p n).2 x * a n x = 0
        simp [ih, hz n x hs h]
    · exact indicator_of_notMem hs _
  refine ⟨f, fun x => ?_, sub, fun x hx => ?_⟩
  · by_cases hs : x ∈ S
    · obtain ⟨i, hi⟩ := hc x hs
      apply ((sm (i+1)).1.contMDiffAt (hS.mem_nhds hs)).congr_of_eventuallyEq
      filter_upwards [hS.mem_nhds hs, hi] with y hy hyi using stop y hy i hyi
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt (@hW x) hs)] with y hy
      exact notMem_support.mp (mt (fun h => subset_closure (sub h)) hy)
  · obtain ⟨i, hi⟩ := hc x (hK hx)
    have inv (n : ℕ) : (p n).1 x + (p n).2 x = 1 := by
      induction n with
      | zero => exact zero_add _
      | succ n ih =>
        change (p n).1 x + (p n).2 x * a n x + (p n).2 x * b n x = 1
        rw [add_assoc, ← mul_add, ho n x hx, mul_one, ih]
    rw [stop x (hK hx) i hi.self_of_nhds]
    change (p i).1 x + (p i).2 x * a i x = 1
    rw [show a i x = 1 by simpa [hi.self_of_nhds] using ho i x hx, mul_one, inv]

variable [SeparableSpace E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ParacompactSpace M]

lemma chartSep (z : M) {K V : Set M} (hK : IsClosed K) (hV : IsOpen V)
    (hkv : K ⊆ V) (hv : V ⊆ (chartAt E z).source) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ support f ⊆ V ∧ EqOn f 1 K := by
  classical
  let e := chartAt E z
  obtain ⟨W, hw, hkw, hwv⟩ := normal_exists_closure_subset hK hV hkv
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source := contMDiffOn_chart
  have step (x : e.source) :
      ∃ a b : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ a e.source ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ b e.source ∧
        (∀ y ∈ e.source, y ∉ W → a y = 0) ∧ (∀ y ∈ K, a y + b y = 1) ∧
        ∀ᶠ y in 𝓝 (x : M), b y = 0 := by
    let D := if (x : M) ∈ K then W else Kᶜ
    have hd : IsOpen D := by unfold D; split <;> [exact hw; exact hK.isOpen_compl]
    have xd : (x : M) ∈ D := by unfold D; split <;> grind
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (e.isOpen_image_of_subset_source (e.open_source.inter hd) inter_subset_left) (e x)
      (mem_image_of_mem e (show (x : M) ∈ e.source ∩ D from ⟨x.2, xd⟩))
    let g : ContDiffBump (e x) := ⟨r/2, r, by linarith, by linarith⟩
    let u := g ∘ e
    have hu : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ u e.source :=
      g.contDiff.contMDiff.comp_contMDiffOn hc
    have hu0 (y : M) (hy : y ∈ e.source) (hn : y ∉ D) : u y = 0 := by
      by_contra h
      have hh : e y ∈ support g := h
      rw [g.support_eq] at hh
      obtain ⟨w, hw', he⟩ := hball hh
      exact hn (e.injOn hw'.1 hy he ▸ hw'.2)
    have h1 : ∀ᶠ y in 𝓝 (x : M), 1 - u y = 0 := by
      filter_upwards [(e.continuousAt x.2).eventually g.eventuallyEq_one] with y hy
      exact sub_eq_zero.mpr hy.symm
    by_cases h : (x : M) ∈ K
    · refine ⟨u, fun y => 1 - u y, hu, contMDiffOn_const.sub hu, ?_, ?_, h1⟩
      · simpa [D, h] using hu0
      · intros; ring
    · refine ⟨0, fun y => 1 - u y, contMDiffOn_const, contMDiffOn_const.sub hu,
        fun _ _ _ => rfl, fun y hy => ?_, h1⟩
      simp [hu0 y (hv (hkv hy)) (by simp [D, h, hy])]
  choose a b ha hb hz ho he using step
  let U := fun i => interior {y | b i y = 0}
  have := e.secondCountableTopology_source
  have hl : IsLindelof e.source := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨s, hs, hcov⟩ := hl.elim_countable_subcover U (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (he ⟨x,hx⟩)⟩)
  obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hcov (mem_chart_source E z))
  obtain ⟨d, rfl⟩ := hs.exists_eq_range ⟨i, hi⟩
  have cover (x : M) (hx : x ∈ e.source) : ∃ n, ∀ᶠ y in 𝓝 x, b (d n) y = 0 := by
    obtain ⟨j, ⟨n, rfl⟩, hj⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨n, mem_interior_iff_mem_nhds.mp hj⟩
  obtain ⟨f, hf, hsub, hone⟩ := combine e.open_source (hwv.trans hv) (hkv.trans hv)
    (a ∘ d) (b ∘ d) (fun n => ha (d n)) (fun n => hb (d n))
    (fun n => hz (d n)) (fun n => ho (d n)) cover
  exact ⟨f, hf, hsub.trans (subset_closure.trans hwv), hone⟩

lemma sep (s t : Set M) (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : C(M, ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧ EqOn f 0 s ∧ EqOn f 1 t ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  classical
  let U := fun z : M => (chartAt E z).source ∩ sᶜ
  obtain ⟨V, hv, hcov, lf, hsub⟩ := precise_refinement_set ht U
    (fun z => (chartAt E z).open_source.inter hs.isOpen_compl)
    (fun x hx => mem_iUnion.mpr ⟨x, mem_chart_source E x, disjoint_right.mp hd hx⟩)
  obtain ⟨W, htw, _, hw⟩ := exists_subset_iUnion_closure_subset ht hv
    (fun x _ => lf.point_finite x) hcov
  choose f hf hsup hone using fun z => chartSep (E := E) z isClosed_closure (hv z)
    (hw z) (fun _ hx => (hsub z hx).1)
  let g := fun i x => f i x * f i x
  have lg : LocallyFinite (fun i => support (g i)) :=
    lf.subset fun i x hx => hsup i (fun h => hx (by simp [g, show f i x = 0 from h]))
  let F := fun x => ∑ᶠ i, g i x
  have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F :=
    contMDiff_finsum (fun i => (hf i).mul (hf i)) lg
  have h := (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp hF
  refine ⟨⟨_, h.continuous⟩, h, fun x hx => ?_, fun x hx => ?_,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · change Real.smoothTransition (F x) = 0
    have hz (i : M) : f i x = 0 := by
      by_contra hn
      exact (hsub i (hsup i hn)).2 hx
    simp [F, g, hz]
  · change Real.smoothTransition (F x) = 1
    apply Real.smoothTransition.one_of_one_le
    obtain ⟨i, hi⟩ := mem_iUnion.mp (htw hx)
    have he : f i x = 1 := hone i (subset_closure hi)
    have hp : (support (fun j => g j x)).Finite := lg.point_finite x
    unfold F
    rw [finsum_eq_sum_of_support_subset _ hp.coe_toFinset.ge]
    have hi' : i ∈ hp.toFinset := by simp [mem_support, g, he]
    exact le_trans (by simp [g, he] : 1 ≤ g i x)
      (Finset.single_le_sum (f := fun j => g j x) (fun j _ => mul_self_nonneg _) hi')

theorem big : ¬ SecondCountableTopology UncountableHilbert := by
  classical
  intro h
  let v : ℝ → UncountableHilbert := fun i => lp.single 2 i 1
  let U := fun i => ball (v i) (1/2)
  have hd : Pairwise (Disjoint on U) := by
    intro i j hij
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    refine le_trans ?_ (lp.norm_apply_le_norm (by norm_num) (v i - v j) i)
    simp [v, lp.single_apply, hij]
    norm_num
  have := hd.countable_of_isOpen_disjoint (fun _ => isOpen_ball)
    (fun _ => ⟨_, mem_ball_self (by norm_num)⟩)
  exact not_countable this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_242657.main := by
  refine ⟨inferInstance, inferInstance, ?_, OMA_Helpers.big, ?_⟩
  · intro h
    let := FiniteDimensional.proper ℝ UncountableHilbert
    exact OMA_Helpers.big inferInstance
  intro E M _ _ _ _ _ _ _ _ _ ι U ho hu
  obtain ⟨f, hf, hsub⟩ := BumpCovering.exists_isSubordinate_of_prop
    (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞) (OMA_Helpers.sep (E := E)) isClosed_univ U ho hu.ge
  exact ⟨f.toSmoothPartitionOfUnity hf, hsub.toSmoothPartitionOfUnity hf⟩
