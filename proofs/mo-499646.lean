import OMAStatements.S_mo_499646

open OMA.S_mo_499646
open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped BigOperators

namespace OMA.Mo499646

private theorem mass_mono {α : Type*} [MeasurableSpace α] (P : Charge α)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    P.mass s ≤ P.mass t := by
  have he : s ∪ (t \ s) = t := by ext x; grind
  rw [← he, P.additive _ _ hs (ht.diff hs) disjoint_sdiff_right]
  exact le_add_of_nonneg_right (P.nonnegative _ (ht.diff hs))

private theorem mass_compl {α : Type*} [MeasurableSpace α] (P : Charge α)
    {s : Set α} (hs : MeasurableSet s) : P.mass sᶜ = 1 - P.mass s := by
  have h := P.additive s sᶜ hs hs.compl disjoint_compl_right
  rw [union_compl_self, P.univ_mass] at h
  linarith

private theorem mass_union_add_inter {α : Type*} [MeasurableSpace α] (P : Charge α)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.mass (s ∪ t) + P.mass (s ∩ t) = P.mass s + P.mass t := by
  have h₁ := P.additive s (t \ s) hs (ht.diff hs) disjoint_sdiff_right
  rw [union_sdiff_self] at h₁
  have h₂ := P.additive (s ∩ t) (t \ s) (hs.inter ht) (ht.diff hs)
    (disjoint_sdiff_right.mono_left inter_subset_left)
  have he : (s ∩ t) ∪ (t \ s) = t := by ext x; grind
  rw [he] at h₂
  linarith

private theorem mass_tail_tendsto {α : Type*} [MeasurableSpace α] (P : Charge α)
    {Y : α → ℝ} (hY : Measurable Y)
    (h₂ : IntegrableOn (secondTail P Y) (Ioi 0) volume) :
    Tendsto (fun t : ℝ => P.mass (Y ⁻¹' {x | t < |x|})) atTop (𝓝 0) := by
  let T (t : ℝ) := P.mass (Y ⁻¹' {x | t < |x|})
  have hm (t : ℝ) : MeasurableSet (Y ⁻¹' {x | t < |x|}) :=
    measurableSet_lt measurable_const hY.abs
  have hn (t : ℝ) : 0 ≤ T t := P.nonnegative _ (hm t)
  have ha : Antitone T :=
    fun a b hab => mass_mono P (hm b) (hm a) fun _ hx => lt_of_le_of_lt hab hx
  apply tendsto_order.2
  refine ⟨fun a ha' => Eventually.of_forall fun t => ha'.trans_le (hn t), ?_⟩
  intro ε hε
  obtain ⟨b, hb⟩ : ∃ b : ℝ, T b < ε := by
    by_contra! h
    have hc : Integrable (fun _ : ℝ => ε) (volume.restrict (Ioi 1)) := by
      apply (h₂.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).mono'
        aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))]
        with t ht
      rw [Real.norm_eq_abs, abs_of_pos hε]
      change ε ≤ 2 * t * T t
      have ht' : 1 < t := ht
      nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith) (hn t), h t]
    rcases integrable_const_iff.mp hc with he | hf
    · exact (ne_of_gt hε) he
    · have hfin := hf.measure_univ_lt_top
      rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hfin
      exact lt_irrefl _ hfin
  exact (eventually_ge_atTop b).mono fun t ht => (ha ht).trans_lt hb

/-- Tightness makes the right limit of the charged distribution function a probability CDF. -/
private theorem marginal_exists {α : Type*} [MeasurableSpace α] (P : Charge α)
    {Y : α → ℝ} (hY : Measurable Y)
    (h₂ : IntegrableOn (secondTail P Y) (Ioi 0) volume) :
    ∃ (μ : Measure ℝ) (D : Set ℝ), IsProbabilityMeasure μ ∧ Dense D ∧
      ∀ a ∈ D, ∀ b ∈ D, P.mass (Y ⁻¹' Ioo a b) = μ.real (Ioo a b) := by
  let F (x : ℝ) := P.mass (Y ⁻¹' Iic x)
  have hF : Monotone F := fun _ _ hab =>
    mass_mono P (hY measurableSet_Iic) (hY measurableSet_Iic)
      (preimage_mono (Iic_subset_Iic.2 hab))
  have hFn (x : ℝ) : 0 ≤ F x := P.nonnegative _ (hY measurableSet_Iic)
  have hF1 (x : ℝ) : F x ≤ 1 := by
    rw [← P.univ_mass]
    exact mass_mono P (hY measurableSet_Iic) MeasurableSet.univ (subset_univ _)
  let T (t : ℝ) := P.mass (Y ⁻¹' {x | t < |x|})
  have hT : Tendsto T atTop (𝓝 0) := mass_tail_tendsto P hY h₂
  have hmT (t : ℝ) : MeasurableSet (Y ⁻¹' {x | t < |x|}) :=
    measurableSet_lt measurable_const hY.abs
  have htop : Tendsto F atTop (𝓝 1) := by
    have hlim : Tendsto (fun x => 1 - T x) atTop (𝓝 1) := by
      simpa only [sub_zero] using hT.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun x => ?_) hF1
    have hx : MeasurableSet (Y ⁻¹' Iic x) := hY measurableSet_Iic
    have hc := mass_compl P hx
    have hm := mass_mono P hx.compl (hmT x)
      (fun y hy => show x < |Y y| from
        (not_le.mp (show ¬ Y y ≤ x from hy)).trans_le (le_abs_self (Y y)))
    change 1 - T x ≤ F x
    linarith
  have hbot : Tendsto F atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hT.comp (show Tendsto (fun x : ℝ => -x - 1) atBot atTop by
        simpa only [sub_eq_add_neg] using
          tendsto_atTop_add_const_right atBot (-1 : ℝ) tendsto_neg_atBot_atTop)) hFn ?_
    intro x
    exact mass_mono P (hY measurableSet_Iic) (hmT (-x - 1))
      (fun y hy => show -x - 1 < |Y y| by
        have : Y y ≤ x := hy
        linarith [neg_le_abs (Y y)])
  let G : StieltjesFunction ℝ :=
    ⟨F.rightLim, hF.rightLim, fun x => continuousWithinAt_rightLim_Ici (hF.tendsto_rightLim x)⟩
  have hGbot : Tendsto G atBot (𝓝 0) := tendsto_rightLim_atBot_of_tendsto hbot
  have hGtop : Tendsto G atTop (𝓝 1) := tendsto_rightLim_atTop_of_tendsto htop
  refine ⟨G.measure, {x | ContinuousAt F x}, G.isProbabilityMeasure hGbot hGtop,
    by simpa only [compl_ofPred, not_not] using hF.countable_not_continuousAt.dense_compl ℝ, ?_⟩
  intro a ha b hb
  change ContinuousAt F a at ha
  change ContinuousAt F b at hb
  have hGa : G a = F a := ha.continuousWithinAt.rightLim_eq
  have hGb : Function.leftLim (G : ℝ → ℝ) b = F b :=
    (leftLim_rightLim (hF.tendsto_leftLim b)).trans hb.continuousWithinAt.leftLim_eq
  have hFb : P.mass (Y ⁻¹' Iio b) = F b := by
    apply le_antisymm
      (mass_mono P (hY measurableSet_Iio) (hY measurableSet_Iic)
        (preimage_mono Iio_subset_Iic_self))
    apply le_of_tendsto (f := F) (x := 𝓝[<] b) hb.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin (a := b) (s := Iio b)] with t ht
    exact mass_mono P (hY measurableSet_Iic) (hY measurableSet_Iio)
      (preimage_mono (Iic_subset_Iio.2 ht))
  rw [Measure.real, G.measure_Ioo, hGa, hGb]
  by_cases hab : a < b
  · have he : Iic a ∪ Ioo a b = Iio b := by ext x; simp; grind
    have hd : Disjoint (Y ⁻¹' Iic a) (Y ⁻¹' Ioo a b) := by
      rw [Set.disjoint_left]
      exact fun _ hx hy => not_lt_of_ge hx hy.1
    have hadd := P.additive _ _ (hY measurableSet_Iic) (hY measurableSet_Ioo) hd
    rw [← preimage_union, he, hFb] at hadd
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hF hab.le))]
    linarith
  · rw [Ioo_eq_empty_of_le (le_of_not_gt hab), preimage_empty, P.empty_mass,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (hF (le_of_not_gt hab)))]
    simp

private def mapCharge {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Charge α) {f : α → β} (hf : Measurable f) : Charge β where
  mass s := P.mass (f ⁻¹' s)
  empty_mass := P.empty_mass
  univ_mass := P.univ_mass
  nonnegative _ hs := P.nonnegative _ (hf hs)
  additive _ _ hs ht hd := P.additive _ _ (hf hs) (hf ht) (hd.preimage f)

/-- Agreement on an intersection-closed basis bounds the charge of every open set from below. -/
private theorem open_le_mass {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (Q : Charge α)
    (μ : Measure α) [IsProbabilityMeasure μ]
    {B : Set (Set α)} (hB : IsTopologicalBasis B)
    (hI : ∀ s ∈ B, ∀ t ∈ B, s ∩ t ∈ B)
    (hEq : ∀ s ∈ B, Q.mass s = μ.real s)
    {G : Set α} (hG : IsOpen G) : μ.real G ≤ Q.mass G := by
  classical
  obtain ⟨S, hSB, hSc, hGS⟩ := hB.exists_countable_biUnion_of_isOpen hG
  have hfin (A : Finset S) (V : S → Set α) :
      (∀ i ∈ A, V i ∈ B) → Q.mass (⋃ i ∈ A, V i) = μ.real (⋃ i ∈ A, V i) := by
    induction A using Finset.induction_on generalizing V with
    | empty => simp [Q.empty_mass]
    | @insert i A hi ih =>
      intro hV
      have hm (j) (hj : j ∈ A) := hV j (Finset.mem_insert_of_mem hj)
      have hVi := hV i (Finset.mem_insert_self i A)
      have hs := (hB.isOpen hVi).measurableSet
      have ht := A.measurableSet_biUnion (fun j hj => (hB.isOpen (hm j hj)).measurableSet)
      have h₁ := mass_union_add_inter Q hs ht
      have h₂ := measureReal_union_add_inter (μ := μ) (s := V i) ht
        (measure_ne_top μ _) (measure_ne_top μ _)
      have h₃ : Q.mass (V i ∩ ⋃ j ∈ A, V j) = μ.real (V i ∩ ⋃ j ∈ A, V j) := by
        rw [inter_iUnion₂]
        exact ih (fun j => V i ∩ V j) (fun j hj => hI _ hVi _ (hm j hj))
      change Q.mass (⋃ j ∈ (↑(insert i A) : Set S), V j) =
        μ.real (⋃ j ∈ (↑(insert i A) : Set S), V j)
      rw [Finset.coe_insert, biUnion_insert]
      change Q.mass (V i ∪ ⋃ j ∈ A, V j) = μ.real (V i ∪ ⋃ j ∈ A, V j)
      linarith only [h₁, h₂, h₃, hEq _ hVi, ih V hm]
  let : Countable S := hSc.to_subtype
  let U (A : Finset S) : Set α := ⋃ i ∈ A, (i : Set α)
  have hUG : (⋃ A, U A) = G := by
    rw [hGS]
    ext x
    simp only [U, mem_iUnion]
    exact ⟨fun ⟨A, i, _, hx⟩ => ⟨i, i.property, hx⟩,
      fun ⟨s, hs, hx⟩ => ⟨{⟨s, hs⟩}, ⟨s, hs⟩, Finset.mem_singleton_self _, hx⟩⟩
  have hmono : Monotone U := fun _ _ hab => iUnion₂_mono' (fun i hi => ⟨i, hab hi, Subset.rfl⟩)
  have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hUG] at htend
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ G)).comp htend)
  refine Eventually.of_forall fun A => ?_
  change μ.real (U A) ≤ Q.mass G
  rw [← hfin A (fun i => (i : Set α)) (fun i _ => hSB i.property)]
  exact mass_mono Q
    (A.measurableSet_biUnion fun i _ => (hB.isOpen (hSB i.property)).measurableSet)
    hG.measurableSet (hUG ▸ subset_iUnion U A)

private def intervals (D : Set ℝ) : Set (Set ℝ) :=
  {s | ∃ a ∈ D, ∃ b ∈ D, s = Ioo a b}

private theorem intervals_basis {D : Set ℝ} (hD : Dense D) : IsTopologicalBasis (intervals D) := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨a, _, b, _, rfl⟩
    exact isOpen_Ioo
  · intro x u hx hu
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := (nhds_basis_Ioo x).mem_iff.1 (hu.mem_nhds hx)
    obtain ⟨c, hc, hcD⟩ := hD.inter_open_nonempty (Ioo a x) isOpen_Ioo (nonempty_Ioo.2 ha)
    obtain ⟨d, hd, hdD⟩ := hD.inter_open_nonempty (Ioo x b) isOpen_Ioo (nonempty_Ioo.2 hb)
    exact ⟨Ioo c d, ⟨c, hcD, d, hdD, rfl⟩, ⟨hc.2, hd.1⟩,
      (Ioo_subset_Ioo hc.1.le hd.2.le).trans hab⟩

private def boxes (D : Set ℝ) : Set (Set (ℕ → ℝ)) :=
  {s | ∃ (V : ℕ → Set ℝ) (A : Finset ℕ),
      (∀ i ∈ A, V i ∈ intervals D) ∧ s = (A : Set ℕ).pi V}

private theorem intervals_inter {D : Set ℝ} {s t : Set ℝ}
    (hs : s ∈ intervals D) (ht : t ∈ intervals D) : s ∩ t ∈ intervals D := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hs
  obtain ⟨c, hc, d, hd, rfl⟩ := ht
  have hmax : max a c ∈ D := (max_choice a c).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hc)
  have hmin : min b d ∈ D := (min_choice b d).elim (fun h => h.symm ▸ hb) (fun h => h.symm ▸ hd)
  exact ⟨max a c, hmax, min b d, hmin, Ioo_inter_Ioo⟩

private theorem boxes_inter {D : Set ℝ} {s t : Set (ℕ → ℝ)}
    (hs : s ∈ boxes D) (ht : t ∈ boxes D) : s ∩ t ∈ boxes D := by
  classical
  obtain ⟨V, A, hV, rfl⟩ := hs
  obtain ⟨W, B, hW, rfl⟩ := ht
  let V' (i : ℕ) := if i ∈ A then V i else univ
  let W' (i : ℕ) := if i ∈ B then W i else univ
  have hV' : (A : Set ℕ).pi V' = (A : Set ℕ).pi V :=
    pi_congr rfl fun i hi => if_pos hi
  have hW' : (B : Set ℕ).pi W' = (B : Set ℕ).pi W :=
    pi_congr rfl fun i hi => if_pos hi
  refine ⟨fun i => V' i ∩ W' i, A ∪ B, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.1 hi with ha | hb
    · by_cases hb : i ∈ B
      · simpa only [V', W', if_pos ha, if_pos hb] using intervals_inter (hV i ha) (hW i hb)
      · simpa only [V', W', if_pos ha, if_neg hb, inter_univ] using hV i ha
    · by_cases ha : i ∈ A
      · simpa only [V', W', if_pos ha, if_pos hb] using intervals_inter (hV i ha) (hW i hb)
      · simpa only [V', W', if_neg ha, if_pos hb, univ_inter] using hW i hb
  · have hVoff : ∀ i ∉ (A : Set ℕ), V' i = univ := fun i hi => if_neg hi
    have hWoff : ∀ i ∉ (B : Set ℕ), W' i = univ := fun i hi => if_neg hi
    rw [Finset.coe_union, union_pi_inter hVoff hWoff, hV', hW']

/-- Independence identifies the masses of finite coordinate boxes with product probabilities. -/
private theorem product_bounds {α : Type*} [MeasurableSpace α] (P : Charge α)
    {X : ℕ → α → ℝ} (hX : IsIID P X)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : Set ℝ} (hD : Dense D)
    (hEq : ∀ a ∈ D, ∀ b ∈ D, P.mass (X 0 ⁻¹' Ioo a b) = μ.real (Ioo a b)) :
    let M := Measure.infinitePi (fun _ : ℕ => μ)
    let f := fun ω i => X i ω
    (∀ G : Set (ℕ → ℝ), IsOpen G → M.real G ≤ P.mass (f ⁻¹' G)) ∧
    (∀ F : Set (ℕ → ℝ), IsClosed F → P.mass (f ⁻¹' F) ≤ M.real F) := by
  dsimp only
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  let f (ω : α) (i : ℕ) := X i ω
  have hf : Measurable f := measurable_pi_iff.2 hX.1
  let Q := mapCharge P hf
  have he : ∀ s ∈ boxes D, Q.mass s = M.real s := by
    rintro _ ⟨V, A, hV, rfl⟩
    have hm (i) (hi : i ∈ A) : MeasurableSet (V i) := by
      obtain ⟨a, _, b, _, he⟩ := hV i hi
      rw [he]
      exact measurableSet_Ioo
    have hset : f ⁻¹' (A : Set ℕ).pi V = ⋂ i ∈ A, X i ⁻¹' V i := by
      ext w
      simp [f]
    change P.mass (f ⁻¹' (A : Set ℕ).pi V) = M.real ((A : Set ℕ).pi V)
    rw [hset, hX.2.2 A V hm, Measure.real, Measure.infinitePi_pi _ hm, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hX.2.1 i (V i) (hm i hi)]
    obtain ⟨a, ha, b, hb, h⟩ := hV i hi
    rw [h]
    exact hEq a ha b hb
  have hopen : ∀ G : Set (ℕ → ℝ), IsOpen G → M.real G ≤ Q.mass G :=
    fun G hG => open_le_mass Q M (isTopologicalBasis_pi fun _ => intervals_basis hD)
      (fun _ hs _ ht => boxes_inter hs ht) he hG
  refine ⟨hopen, fun F hF => ?_⟩
  have h := hopen Fᶜ hF.isOpen_compl
  rw [mass_compl Q hF.measurableSet, measureReal_compl hF.measurableSet, probReal_univ] at h
  change Q.mass F ≤ M.real F
  linarith

private theorem tail_ae {α : Type*} [MeasurableSpace α] (P : Charge α)
    {Y : α → ℝ} (hY : Measurable Y) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hopen : ∀ G : Set ℝ, IsOpen G → μ.real G ≤ P.mass (Y ⁻¹' G))
    (hclosed : ∀ F : Set ℝ, IsClosed F → P.mass (Y ⁻¹' F) ≤ μ.real F)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (fun t => P.mass (Y ⁻¹' {x | t < g x})) =ᵐ[volume.restrict (Ioi 0)]
      fun t => μ.real {x | t < g x} := by
  filter_upwards [meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi 0)) g] with t ht
  have hG : IsOpen {x | t < g x} := isOpen_lt continuous_const hg
  have hF : IsClosed {x | t ≤ g x} := isClosed_le continuous_const hg
  refine le_antisymm ?_ (hopen _ hG)
  calc
    _ ≤ P.mass (Y ⁻¹' {x | t ≤ g x}) :=
      mass_mono P (hY hG.measurableSet) (hY hF.measurableSet)
        (preimage_mono fun x hx => show t ≤ g x from le_of_lt hx)
    _ ≤ μ.real {x | t ≤ g x} := hclosed _ hF
    _ = _ := congrArg ENNReal.toReal ht

/-- Layer cake transfers the second moment and the positive and negative first moments. -/
private theorem marginal_moments {α : Type*} [MeasurableSpace α] (P : Charge α)
    {Y : α → ℝ} (hY : Measurable Y) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hopen : ∀ G : Set ℝ, IsOpen G → μ.real G ≤ P.mass (Y ⁻¹' G))
    (hclosed : ∀ F : Set ℝ, IsClosed F → P.mass (Y ⁻¹' F) ≤ μ.real F)
    (h₂ : IntegrableOn (secondTail P Y) (Ioi 0) volume) :
    (∫ x, x ∂μ) = mean P Y ∧
      (∫ x, x ^ 2 ∂μ) = ∫ t in Ioi 0, secondTail P Y t := by
  have htail := tail_ae P hY μ hopen hclosed continuous_abs
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi 0)] secondTail P Y := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
      with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt ht))
      (P.nonnegative _ (measurableSet_lt measurable_const hY.abs))
  have hlayer : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (secondTail P Y t) := by
    have hg : ∀ (t : ℝ), 0 < t → IntervalIntegrable (fun s : ℝ => 2 * s) volume 0 t :=
      fun t _ => (show Continuous (fun s : ℝ => 2 * s) by fun_prop).intervalIntegrable 0 t
    have hgn : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0 ≤ 2 * t := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
        with t ht
      exact mul_nonneg (by norm_num) (le_of_lt ht)
    have h := lintegral_comp_eq_lintegral_meas_lt_mul μ
      (ae_of_all _ abs_nonneg) continuous_abs.measurable.aemeasurable hg hgn
    have he (x : ℝ) : (∫ t in (0 : ℝ)..|x|, 2 * t) = x ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id, sq_abs]
      ring
    simp_rw [he] at h
    rw [h]
    apply lintegral_congr_ae
    filter_upwards [htail, hgn] with t ht hn
    rw [secondTail, ENNReal.ofReal_mul hn]
    change _ = ENNReal.ofReal (2 * t) * ENNReal.ofReal (P.mass (Y ⁻¹' {x | t < |x|}))
    rw [ht, ofReal_measureReal, mul_comm]
  have hi₂ : Integrable (fun x : ℝ => x ^ 2) μ :=
    ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x : ℝ => sq_nonneg x)).2
      (hlayer ▸ h₂.lintegral_lt_top)⟩
  have hi : Integrable (fun x : ℝ => x) μ := by
    apply ((integrable_const (1 : ℝ)).add hi₂).mono' (by fun_prop)
    apply ae_of_all
    intro x
    change ‖x‖ ≤ 1 + x ^ 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hfirst {g : ℝ → ℝ} (hg : Continuous g) (hi' : Integrable g μ) :
      ∫ x, max (g x) 0 ∂μ = ∫ t in Ioi 0, P.mass (Y ⁻¹' {x | t < g x}) := by
    have hmax : Integrable (fun x => max (g x) 0) μ := hi'.sup (integrable_const 0)
    rw [hmax.integral_eq_integral_meas_lt (ae_of_all _ fun x => le_max_right (g x) 0)]
    apply integral_congr_ae
    filter_upwards [tail_ae P hY μ hopen hclosed hg,
      ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht ht0
    have he : {x | t < max (g x) 0} = {x | t < g x} := by
      ext x
      simp only [mem_ofPred_eq, lt_max_iff]
      exact or_iff_left (not_lt_of_ge (le_of_lt ht0))
    rw [he, ht]
  constructor
  · have hpos := hfirst continuous_id hi
    have hneg := hfirst continuous_neg hi.neg
    have hid : (fun x : ℝ => x) = fun x => max x 0 - max (-x) 0 := by
      funext x
      by_cases hx : 0 ≤ x
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · simp [max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]
    calc
      (∫ x, x ∂μ) = (∫ x, max x 0 ∂μ) - ∫ x, max (-x) 0 ∂μ := by
        conv_lhs => rw [hid]
        exact integral_sub (hi.sup (integrable_const 0)) (hi.neg.sup (integrable_const 0))
      _ = mean P Y := by
        rw [show (∫ x, max x 0 ∂μ) = _ from hpos,
          show (∫ x, max (-x) 0 ∂μ) = _ from hneg]
        unfold mean
        congr 1
        apply congrArg (fun f : ℝ → ℝ => ∫ t in Ioi 0, f t)
        funext t
        congr 1
        ext ω
        change (t < -Y ω) ↔ (Y ω < -t)
        constructor <;> intro h <;> linarith
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun x : ℝ => sq_nonneg x)
      hi₂.aestronglyMeasurable, hlayer,
      integral_eq_lintegral_of_nonneg_ae hnon h₂.aestronglyMeasurable]

private theorem gaussian_measure_cdf (r : ℝ) :
    (gaussianReal 0 1).real (Iic r) = gaussianCDF r := by
  have he (x : ℝ) : gaussianPDFReal 0 1 x = gaussianDensity x := by
    simp [gaussianPDFReal, gaussianDensity, div_eq_mul_inv, mul_comm]
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianCDF, he]

private noncomputable def normalizedSum (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  partialSum (fun i w => w i) n v / Real.sqrt n

private theorem continuous_normalizedSum (n : ℕ) : Continuous (normalizedSum n) := by
  unfold normalizedSum partialSum
  exact (continuous_finsetSum _ fun i _ => continuous_apply i).div_const _

/-- The two half-lines have the same limiting Gaussian mass. -/
private theorem product_clt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₁ : ∫ x, x ∂μ = 0) (h₂ : ∫ x, x ^ 2 ∂μ = 1) (r : ℝ) :
    let M := Measure.infinitePi (fun _ : ℕ => μ)
    Tendsto (fun n => M.real (normalizedSum n ⁻¹' Iio r)) atTop (𝓝 (gaussianCDF r)) ∧
    Tendsto (fun n => M.real (normalizedSum n ⁻¹' Iic r)) atTop (𝓝 (gaussianCDF r)) := by
  dsimp only
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  let Y (i : ℕ) (v : ℕ → ℝ) := v i
  have hm (i : ℕ) : Measurable (Y i) := measurable_pi_apply i
  have hmmap (i : ℕ) : M.map (Y i) = μ := Measure.infinitePi_map_eval _ _
  have hindep : iIndepFun Y M :=
    iIndepFun_infinitePi (X := fun _ : ℕ => id) (fun _ => measurable_id)
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) M M :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hmmap i).trans (hmmap 0).symm⟩
  have h₁' : ∫ v, Y 0 v ∂M = 0 := by
    have h := integral_map (μ := M) (hm 0).aemeasurable (f := id) (by fun_prop)
    rw [hmmap] at h
    exact h.symm.trans h₁
  have h₂' : ∫ v, (Y 0 ^ 2) v ∂M = 1 := by
    simp only [Pi.pow_apply]
    rw [← integral_map (hm 0).aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop), hmmap]
    exact h₂
  have hclt : TendstoInDistribution normalizedSum atTop id (fun _ => M) (gaussianReal 0 1) := by
    have he : normalizedSum = fun (n : ℕ) v =>
        (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i v := by
      funext n v
      simp only [normalizedSum, partialSum, Y, div_eq_mul_inv, mul_comm]
    rw [he]
    exact tendstoInDistribution_inv_sqrt_mul_sum (HasLaw.id (μ := gaussianReal 0 1))
      h₁' h₂' hindep hid
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hhalf (s : Set ℝ) (hs : MeasurableSet s) (hfront : frontier s = {r})
      (hs' : (gaussianReal 0 1).real s = gaussianCDF r) :
      Tendsto (fun n => M.real (normalizedSum n ⁻¹' s)) atTop (𝓝 (gaussianCDF r)) := by
    have hbdry : (Measure.map id (gaussianReal 0 1)) (frontier s) = 0 := by
      rw [hfront, Measure.map_id, measure_singleton]
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hclt.tendsto hbdry
    have ht' := (ENNReal.tendsto_toReal
      (measure_ne_top (Measure.map id (gaussianReal 0 1)) s)).comp ht
    change Tendsto (fun n => (M.map (normalizedSum n)).real s) atTop
      (𝓝 ((Measure.map id (gaussianReal 0 1)).real s)) at ht'
    simpa only [map_measureReal_apply (continuous_normalizedSum _).measurable hs,
      Measure.map_id, hs'] using ht'
  refine ⟨hhalf _ measurableSet_Iio frontier_Iio ?_,
    hhalf _ measurableSet_Iic frontier_Iic (gaussian_measure_cdf r)⟩
  rw [measureReal_congr Iio_ae_eq_Iic, gaussian_measure_cdf]

private theorem density_not_monotone {α : Type*} [MeasurableSpace α] (P : Charge α)
    {Z : ℕ → α → ℝ} (hZ : ∀ n, Measurable (Z n)) :
    ¬ ∀ r : ℝ, Tendsto (fun n => P.mass {ω | Z n ω ≤ r}) atTop (𝓝 (gaussianDensity r)) := by
  intro h
  have hmono : gaussianDensity 0 ≤ gaussianDensity 1 := by
    apply le_of_tendsto_of_tendsto (h 0) (h 1)
    exact Eventually.of_forall fun n => mass_mono P
      (measurableSet_le (hZ n) measurable_const) (measurableSet_le (hZ n) measurable_const)
      fun ω hω => (show Z n ω ≤ 0 from hω).trans zero_le_one
  have hlt : gaussianDensity 1 < gaussianDensity 0 := by
    unfold gaussianDensity
    apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 (by positivity))
    exact Real.exp_lt_exp.mpr (by norm_num)
  exact (not_lt_of_ge hmono) hlt

end OMA.Mo499646

open OMA.Mo499646 in
theorem OMA.solution : type_of% @OMA.S_mo_499646.main := by
  intro Ω _ P X hX hi h₂ h₁
  obtain ⟨μ, D, hμ, hD, hEq⟩ := marginal_exists P (hX.1 0) hi
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  let f (ω : Ω) (i : ℕ) := X i ω
  obtain ⟨hopen, hclosed⟩ := product_bounds P hX hD hEq
  have heval : M.map (Function.eval 0) = μ := Measure.infinitePi_map_eval _ 0
  have hmarg (s : Set ℝ) (hs : MeasurableSet s) :
      M.real (Function.eval 0 ⁻¹' s) = μ.real s := by
    rw [← map_measureReal_apply (measurable_pi_apply 0) hs, heval]
  have hGo (s : Set ℝ) (hs : IsOpen s) : μ.real s ≤ P.mass (X 0 ⁻¹' s) := by
    rw [← hmarg s hs.measurableSet]
    exact hopen _ (hs.preimage (continuous_apply 0))
  have hFc (s : Set ℝ) (hs : IsClosed s) : P.mass (X 0 ⁻¹' s) ≤ μ.real s := by
    rw [← hmarg s hs.measurableSet]
    exact hclosed _ (hs.preimage (continuous_apply 0))
  obtain ⟨hm₁, hm₂⟩ := marginal_moments P (hX.1 0) μ hGo hFc hi
  constructor
  · intro r
    obtain ⟨hl, hu⟩ := product_clt μ (hm₁.trans h₁) (hm₂.trans h₂) r
    refine hl.squeeze hu (fun n => ?_) (fun n => ?_)
    · refine (hopen _ (isOpen_Iio.preimage (continuous_normalizedSum n))).trans ?_
      apply mass_mono P
      · exact measurableSet_lt ((continuous_normalizedSum n).measurable.comp
          (measurable_pi_iff.2 hX.1)) measurable_const
      · exact measurableSet_le ((continuous_normalizedSum n).measurable.comp
          (measurable_pi_iff.2 hX.1)) measurable_const
      · intro ω hω
        exact le_of_lt (show normalizedSum n (f ω) < r from hω)
    · exact hclosed _ (isClosed_Iic.preimage (continuous_normalizedSum n))
  · apply density_not_monotone P
    intro n
    exact (Finset.measurable_sum _ fun i _ => hX.1 i).const_mul _
