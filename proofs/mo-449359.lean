import OMAStatements.S_mo_449359
open OMA.S_mo_449359
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal MeasureTheory ProbabilityTheory

namespace OMA.Mo449359

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

lemma sample {F : Filtration ℝ m} {X : ℝ → Ω → ℝ} (h : Submartingale X F μ)
    (t : ℕ → ℚ) (ht : Monotone t) :
    Submartingale (fun i => X (t i)) (⟨fun i => F (t i),
      fun _ _ hij => F.mono (by exact_mod_cast ht hij), fun i => F.le _⟩ : Filtration ℕ m) μ := by
  exact ⟨fun i => h.1 _, fun i j hij => h.2.1 _ _ (by exact_mod_cast ht hij), fun i => h.2.2 _⟩

lemma grid (s : Finset ℚ) {l r : ℚ} (hlr : l ≤ r) :
    ∃ (t : ℕ → ℚ) (N : ℕ), Monotone t ∧ t 0 = l ∧ t N = r ∧
      ∀ q ∈ s, q ∈ Icc l r → ∃ i ≤ N, t i = q := by
  classical
  let S := insert l (insert r (s.filter fun q => q ∈ Icc l r))
  have hl : l ∈ S := Finset.mem_insert_self _ _
  have hr : r ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hS : ∀ q ∈ S, q ∈ Icc l r := by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_filter] at hq
    rcases hq with rfl | rfl | hq
    · exact ⟨le_rfl, hlr⟩
    · exact ⟨hlr, le_rfl⟩
    · exact hq.2
  have hs : 0 < S.card := Finset.card_pos.mpr ⟨l, hl⟩
  let N := S.card - 1
  let e := S.orderEmbOfFin rfl
  let t (i : ℕ) := e ⟨min i N, by dsimp [N]; omega⟩
  have ht : Monotone t := fun i j hij => e.monotone (min_le_min_right N hij)
  have hmem (i : ℕ) : t i ∈ S := Finset.orderEmbOfFin_mem _ _ _
  have hget (q : ℚ) (hq : q ∈ S) : ∃ i ≤ N, t i = q := by
    have hh : q ∈ Set.range e := by simpa [e] using hq
    obtain ⟨i, rfl⟩ := hh
    have hi : (i : ℕ) ≤ N := by have := i.isLt; dsimp [N]; omega
    exact ⟨i, hi, by simp [t, min_eq_left hi]⟩
  refine ⟨t, N, ht, ?_, ?_, fun q hq hqr => hget q ?_⟩
  · obtain ⟨i, hi, he⟩ := hget l hl
    exact le_antisymm (he ▸ ht (Nat.zero_le i)) (hS _ (hmem 0)).1
  · obtain ⟨i, hi, he⟩ := hget r hr
    exact le_antisymm (hS _ (hmem N)).2 (he ▸ ht hi)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, hqr⟩))

lemma event_bound [IsFiniteMeasure μ] {A : Set Ω} {Y : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hA : MeasurableSet A) (hY : Integrable Y μ) (hn : ∀ ω, 0 ≤ Y ω) (h : ∀ ω ∈ A, a ≤ Y ω) :
    ENNReal.ofReal a * μ A ≤ ENNReal.ofReal (∫ ω, Y ω ∂μ) := by
  have hi : (∫ ω in A, a ∂μ) ≤ ∫ ω in A, Y ω ∂μ :=
    setIntegral_mono_on (integrable_const a).integrableOn hY.integrableOn hA h
  rw [setIntegral_const, smul_eq_mul] at hi
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_mul ha, mul_comm]
  exact ENNReal.ofReal_le_ofReal (hi.trans (setIntegral_le_integral hY (ae_of_all _ hn)))

lemma vanishes {A : ℕ → Set Ω} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ n : ℕ, (n : ℝ≥0∞) * μ (A n) ≤ C) :
    ∀ᵐ ω ∂μ, ∃ n, ω ∉ A n := by
  rw [ae_iff]
  have hb (n : ℕ) : (n : ℝ≥0∞) * μ {ω | ¬ ∃ n, ω ∉ A n} ≤ C :=
    calc
      _ ≤ (n : ℝ≥0∞) * μ (A n) := by
        gcongr
        intro ω hw
        by_contra hn
        exact hw ⟨n, hn⟩
      _ ≤ C := h n
  by_contra hn
  have he : (⨆ n : ℕ, (n : ℝ≥0∞) * μ {ω | ¬ ∃ n, ω ∉ A n}) ≤ C := iSup_le hb
  rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hn] at he
  exact hC (top_unique he)

def Cross (f : ℚ → ℝ) (a b : ℝ) (s : Set ℚ) : ℕ → ℚ → Prop
  | 0, _ => True
  | n + 1, t => ∃ u v, u ∈ s ∧ v ∈ s ∧ u < v ∧ v < t ∧
      f u < a ∧ b < f v ∧ Cross f a b s n u

lemma cross_mono {f : ℚ → ℝ} {a b : ℝ} {s s' : Set ℚ} (hs : s ⊆ s')
    {n : ℕ} {t t' : ℚ} (ht : t ≤ t') (h : Cross f a b s n t) :
    Cross f a b s' n t' := by
  induction n generalizing t t' with
  | zero => trivial
  | succ n ih =>
    obtain ⟨u, v, hu, hv, huv, hvt, ha, hb, h⟩ := h
    exact ⟨u, v, hs hu, hs hv, huv, hvt.trans_le ht, ha, hb, ih le_rfl h⟩

lemma cross_finite {f : ℚ → ℝ} {a b : ℝ} {l r : ℚ} {n : ℕ} {t : ℚ}
    (h : Cross f a b (Icc l r) n t) :
    ∃ S : Finset ℚ, Cross f a b ((S : Set ℚ) ∩ Icc l r) n t := by
  classical
  induction n generalizing t with
  | zero => exact ⟨∅, trivial⟩
  | succ n ih =>
    obtain ⟨u, v, hu, hv, huv, hvt, ha, hb, h⟩ := h
    obtain ⟨S, hS⟩ := ih h
    refine ⟨insert u (insert v S), u, v, ⟨by simp, hu⟩, ⟨by simp, hv⟩,
      huv, hvt, ha, hb, cross_mono ?_ le_rfl hS⟩
    exact fun q hq => ⟨by simp [hq.1], hq.2⟩

lemma cross_measurable {X : ℝ → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (a b : ℝ) (s : Set ℚ) (n : ℕ) (t : ℚ) :
    MeasurableSet {ω | Cross (fun q => X q ω) a b s n t} := by
  induction n generalizing t with
  | zero => simp [Cross]
  | succ n ih =>
    let A (u v : ℚ) : Set Ω := {ω | u ∈ s ∧ v ∈ s ∧ u < v ∧ v < t} ∩
      ({ω | X u ω < a} ∩ ({ω | b < X v ω} ∩ {ω | Cross (fun q => X q ω) a b s n u}))
    have hA : {ω | Cross (fun q => X q ω) a b s (n + 1) t} = ⋃ u, ⋃ v, A u v := by
      ext ω
      simp only [Cross, A, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      simp only [and_assoc]
    rw [hA]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
      (by measurability : MeasurableSet {ω : Ω | u ∈ s ∧ v ∈ s ∧ u < v ∧ v < t}).inter
        ((measurableSet_lt (hX _) measurable_const).inter
          ((measurableSet_lt measurable_const (hX _)).inter (ih u)))

lemma cross_upcrossings {Ω : Type*} {t : ℕ → ℚ} (ht : Monotone t) {s : Set ℚ}
    (hs : ∀ q ∈ s, q ∈ Set.range t) {X : ℝ → Ω → ℝ} {ω : Ω}
    {a b : ℝ} (hab : a < b) {n N : ℕ}
    (h : Cross (fun q => X q ω) a b s n (t N)) :
    n ≤ upcrossingsBefore a b (fun i => X (t i)) N ω := by
  induction n generalizing N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨u, v, hu, hv, huv, hvN, ha, hb, hc⟩ := h
    obtain ⟨i, rfl⟩ := hs u hu
    obtain ⟨j, rfl⟩ := hs v hv
    have hij : i ≤ j := le_of_not_ge fun hji => huv.not_ge (ht hji)
    have hjN : j + 1 ≤ N := Nat.succ_le_of_lt (lt_of_not_ge fun hNj => hvN.not_ge (ht hNj))
    exact (Nat.succ_le_of_lt ((ih hc).trans_lt
      (upcrossingsBefore_lt_of_exists_upcrossing hab le_rfl ha hij hb))).trans
      (upcrossingsBefore_mono hab hjN ω)

lemma weighted_union {A : Finset ℚ → Set Ω} (hA : Monotone A) {d C : ℝ≥0∞}
    (h : ∀ s, d * μ (A s) ≤ C) :
    d * μ (⋃ s, A s) ≤ C := by
  rw [hA.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le h

lemma hit_bound [IsFiniteMeasure μ] {F : Filtration ℕ m} {f : ℕ → Ω → ℝ} (h : Submartingale f F μ)
    (N : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal d * μ {ω | ∃ i ≤ N, d ≤ |f i ω|} ≤
      ENNReal.ofReal (2 * (∫ ω, (f N ω)⁺ ∂μ) - ∫ ω, f 0 ω ∂μ) := by
  let S : Set ℝ := {x | d ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_id.abs
  let τ : Ω → WithTop ℕ := fun ω => (hittingBtwn f S 0 N ω : ℕ)
  have hτ : IsStoppingTime F τ := h.stronglyAdapted.adapted.isStoppingTime_hittingBtwn hS
  have hτN (ω : Ω) : τ ω ≤ (N : WithTop ℕ) := by
    change (↑(hittingBtwn f S 0 N ω) : WithTop ℕ) ≤ ↑N
    exact_mod_cast (hittingBtwn_le (u := f) (s := S) (n := 0) (m := N) ω)
  have h0τ : (fun _ : Ω => (0 : WithTop ℕ)) ≤ τ := by
    intro ω
    change (↑(0 : ℕ) : WithTop ℕ) ≤ ↑(hittingBtwn f S 0 N ω)
    exact_mod_cast Nat.zero_le _
  have hleft := h.expected_stoppedValue_mono (isStoppingTime_const F 0) hτ h0τ hτN
  have hright := h.pos.expected_stoppedValue_mono hτ (isStoppingTime_const F N) hτN
    (fun _ => le_rfl (a := (N : WithTop ℕ)))
  rw [stoppedValue_const] at hleft hright
  let Y := stoppedValue f τ
  have hY : Integrable Y μ := h.integrable_stoppedValue hτ hτN
  have hP : (fun ω => (Y ω)⁺) = stoppedValue (f⁺) τ := rfl
  have hQ : (f⁺) N = fun ω => (f N ω)⁺ := rfl
  rw [← hP, hQ] at hright
  have hm : MeasurableSet {ω | ∃ i ≤ N, d ≤ |f i ω|} := by
    have he : {ω | ∃ i ≤ N, d ≤ |f i ω|} = ⋃ i : ℕ, ⋃ _ : i ≤ N, (f i) ⁻¹' S := by
      ext ω
      simp [S]
    rw [he]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      ((h.stronglyMeasurable i).measurable.le (F.le i)) hS
  refine (event_bound hd hm hY.abs (fun _ => abs_nonneg _) ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rintro ω ⟨i, hi, hdi⟩
    have hhit := hittingBtwn_mem_set (u := f) (s := S) (n := 0) (m := N)
      ⟨i, ⟨Nat.zero_le _, hi⟩, hdi⟩
    change d ≤ |f (hittingBtwn f S 0 N ω) ω|
    exact hhit
  · have he : (fun ω => |Y ω|) = fun ω => 2 * (Y ω)⁺ - Y ω := by
      funext ω
      by_cases hw : 0 ≤ Y ω
      · rw [abs_of_nonneg hw, posPart_eq_self.mpr hw]
        ring
      · rw [abs_of_neg (lt_of_not_ge hw), posPart_eq_zero.mpr (le_of_not_ge hw)]
        ring
    have hpint : Integrable (fun ω => 2 * (Y ω)⁺) μ := (hY.sup (integrable_const 0)).const_mul 2
    rw [he, integral_sub hpint hY, integral_const_mul]
    change (∫ ω, f 0 ω ∂μ) ≤ ∫ ω, Y ω ∂μ at hleft
    linarith

lemma ae_bound [IsFiniteMeasure μ] {F : Filtration ℝ m} {X : ℝ → Ω → ℝ} (h : Submartingale X F μ)
    {l r : ℚ} (hlr : l ≤ r) :
    ∀ᵐ ω ∂μ, ∃ d : ℕ, ∀ q ∈ Icc l r, |X q ω| < d := by
  let A (d : ℕ) : Set Ω := {ω | ∃ q ∈ Icc l r, (d : ℝ) ≤ |X q ω|}
  let B (d : ℕ) (s : Finset ℚ) : Set Ω :=
    {ω | ∃ q ∈ s, q ∈ Icc l r ∧ (d : ℝ) ≤ |X q ω|}
  let C := ENNReal.ofReal (2 * (∫ ω, (X r ω)⁺ ∂μ) - ∫ ω, X l ω ∂μ)
  have hh : ∀ᵐ ω ∂μ, ∃ d, ω ∉ A d := vanishes (μ := μ) (C := C) ENNReal.ofReal_ne_top (by
    intro d
    have he : A d = ⋃ s, B d s := by
      ext ω
      simp only [A, B, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨q, hq, hd⟩
        exact ⟨{q}, q, by simp, hq, hd⟩
      · rintro ⟨s, q, _, hq, hd⟩
        exact ⟨q, hq, hd⟩
    rw [he]
    refine weighted_union (A := B d) ?_ (fun s => ?_)
    · intro s t hst ω hw
      obtain ⟨q, hq, hr, hd⟩ := hw
      exact ⟨q, hst hq, hr, hd⟩
    obtain ⟨t, N, ht, h0, hN, hget⟩ := grid s hlr
    have hb := hit_bound (sample h t ht) N (d := (d : ℝ)) (by positivity)
    rw [h0, hN] at hb
    rw [← ENNReal.ofReal_natCast]
    refine le_trans ?_ hb
    gcongr
    rintro ω ⟨q, hq, hqr, hd⟩
    obtain ⟨i, hi, rfl⟩ := hget q hq hqr
    exact ⟨i, hi, hd⟩)
  filter_upwards [hh] with ω ⟨d, hd⟩
  exact ⟨d, fun q hq => lt_of_not_ge fun hge => hd ⟨q, hq, hge⟩⟩

lemma ae_cross [IsFiniteMeasure μ] {F : Filtration ℝ m} {X : ℝ → Ω → ℝ} (h : Submartingale X F μ)
    {l r : ℚ} (hlr : l ≤ r) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂μ, ∃ n, ¬ Cross (fun q => X q ω) a b (Icc l r) n r := by
  let A (n : ℕ) : Set Ω := {ω | Cross (fun q => X q ω) a b (Icc l r) n r}
  let B (n : ℕ) (s : Finset ℚ) : Set Ω :=
    {ω | Cross (fun q => X q ω) a b ((s : Set ℚ) ∩ Icc l r) n r}
  let C := ENNReal.ofReal ((∫ ω, (X r ω - a)⁺ ∂μ) / (b - a))
  apply vanishes (μ := μ) (A := A) (C := C) ENNReal.ofReal_ne_top
  intro n
  have he : A n = ⋃ s, B n s := by
    ext ω
    simp only [A, B, mem_ofPred_eq, mem_iUnion]
    exact ⟨cross_finite, fun ⟨s, hs⟩ => cross_mono inter_subset_right le_rfl hs⟩
  rw [he]
  refine weighted_union (A := B n) ?_ (fun s => ?_)
  · intro s t hst ω hw
    exact cross_mono (s := (s : Set ℚ) ∩ Icc l r) (s' := (t : Set ℚ) ∩ Icc l r)
      (fun q hq => ⟨hst hq.1, hq.2⟩) le_rfl hw
  obtain ⟨t, N, ht, h0, hN, hget⟩ := grid s hlr
  let g (i : ℕ) := X (t i)
  have hg := sample h t ht
  let Y (ω : Ω) : ℝ := upcrossingsBefore a b g N ω
  have hY : Integrable Y μ := hg.stronglyAdapted.integrable_upcrossingsBefore hab
  have hμ : ∀ t, Measurable (X t) := fun t => (h.stronglyMeasurable t).measurable.le (F.le t)
  have hB : MeasurableSet (B n s) := cross_measurable hμ a b _ n r
  rw [← ENNReal.ofReal_natCast]
  refine (event_bound (Nat.cast_nonneg n) hB hY (fun ω => Nat.cast_nonneg _) ?_).trans ?_
  · intro ω hw
    change Cross (fun q => X q ω) a b ((s : Set ℚ) ∩ Icc l r) n r at hw
    have hw' : Cross (fun q => X q ω) a b ((s : Set ℚ) ∩ Icc l r) n (t N) := by
      rwa [hN]
    change (n : ℝ) ≤ (upcrossingsBefore a b g N ω : ℝ)
    exact_mod_cast (cross_upcrossings ht
      (fun q hq => by
        obtain ⟨i, _, hi⟩ := hget q hq.1 hq.2
        exact ⟨i, hi⟩) hab hw')
  · apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
    rw [mul_comm]
    have hb := hg.mul_integral_upcrossingsBefore_le_integral_pos_part a b N
    simpa [Y, g, hN] using hb

lemma eventually_interval {u : ℚ} {v : ℝ} (hu : (u : ℝ) < v) :
    ∀ᶠ q : ℚ in comap ((↑) : ℚ → ℝ) (𝓝[<] v), u < q ∧ (q : ℝ) < v := by
  rw [eventually_comap]
  filter_upwards [Ioo_mem_nhdsLT hu] with x hx q hq
  exact ⟨by exact_mod_cast (hq.symm ▸ hx.1 : (u : ℝ) < q), hq.symm ▸ hx.2⟩

lemma left_limit {f : ℚ → ℝ} {l r : ℚ} {v : ℝ} (hl : (l : ℝ) < v) (hr : v < (r : ℝ))
    {d : ℕ} (hbound : ∀ q ∈ Icc l r, |f q| < d)
    (hcross : ∀ a b : ℚ, a < b → ∃ n, ¬ Cross f a b (Icc l r) n r) :
    ∃ c : ℝ, Tendsto f (comap ((↑) : ℚ → ℝ) (𝓝[<] v)) (𝓝 c) := by
  let L := comap ((↑) : ℚ → ℝ) (𝓝[<] v)
  have he : ∀ᶠ q in L, |f q| < (d : ℝ) := by
    filter_upwards [eventually_interval hl] with q hq
    exact hbound q ⟨hq.1.le, by exact_mod_cast (hq.2.trans hr).le⟩
  have hb₁ : IsBoundedUnder (· ≤ ·) L f :=
    ⟨(d : ℝ), he.mono fun q hq => (le_abs_self _).trans hq.le⟩
  have hb₂ : IsBoundedUnder (· ≥ ·) L f :=
    ⟨-(d : ℝ), he.mono fun q hq => (abs_lt.mp hq).1.le⟩
  refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ hb₁ hb₂
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
  obtain ⟨n, hn⟩ := hcross a b (by exact_mod_cast hab)
  have hchain (k : ℕ) : ∃ t : ℚ, l ≤ t ∧ (t : ℝ) < v ∧ Cross f a b (Icc l r) k t := by
    induction k with
    | zero => exact ⟨l, le_rfl, hl, trivial⟩
    | succ k ih =>
      obtain ⟨t, hlt, htv, ht⟩ := ih
      obtain ⟨x, hxa, htx, hxv⟩ := (ha.and_eventually (eventually_interval htv)).exists
      obtain ⟨y, hyb, hxy, hyv⟩ := (hb.and_eventually (eventually_interval hxv)).exists
      obtain ⟨z, hyz, hzv⟩ := exists_rat_btwn hyv
      have hyz' : y < z := by exact_mod_cast hyz
      have hxl := hlt.trans htx.le
      have hyl := hxl.trans hxy.le
      exact ⟨z, hyl.trans hyz'.le, hzv, x, y,
        ⟨hxl, by exact_mod_cast (hxv.trans hr).le⟩,
        ⟨hyl, by exact_mod_cast (hyv.trans hr).le⟩,
        hxy, hyz', hxa, hyb, cross_mono Subset.rfl htx.le ht⟩
  obtain ⟨t, _, htv, ht⟩ := hchain n
  exact hn (cross_mono Subset.rfl (by exact_mod_cast (htv.trans hr).le) ht)

end OMA.Mo449359

theorem OMA.solution : type_of% @OMA.S_mo_449359.main := by
  intro Ω m μ hμ F X hX
  have hb (k : ℕ) := OMA.Mo449359.ae_bound hX
    (l := -(k : ℚ)) (r := (k : ℚ)) (by have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k; linarith)
  have hc (k : ℕ) (a b : ℚ) :
      ∀ᵐ ω ∂μ, a < b → ∃ n, ¬ OMA.Mo449359.Cross (fun q => X q ω) a b
        (Icc (-(k : ℚ)) (k : ℚ)) n (k : ℚ) := by
    by_cases hab : a < b
    · filter_upwards [OMA.Mo449359.ae_cross hX (l := -(k : ℚ)) (r := (k : ℚ))
        (by have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k; linarith) (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast hab)] with ω hw
      exact fun _ => hw
    · exact ae_of_all _ fun _ ha => (hab ha).elim
  have hb' := ae_all_iff.mpr hb
  have hc' := ae_all_iff.mpr fun k => ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => hc k a b
  filter_upwards [hb', hc'] with ω hbw hcw v
  obtain ⟨k, hk⟩ := exists_nat_gt |v|
  obtain ⟨d, hd⟩ := hbw k
  apply OMA.Mo449359.left_limit (l := -(k : ℚ)) (r := (k : ℚ)) (d := d)
  · simpa using (abs_lt.mp hk).1
  · simpa using (abs_lt.mp hk).2
  · exact hd
  · exact hcw k
