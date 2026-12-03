import OMAStatements.S_mo_395349

open OMA.S_mo_395349
open Set Filter Topology MeasureTheory

private def mo395349Rationals : Set ℝ :=
  Set.range (fun q : ℚ => (q : ℝ))

private lemma mo395349Rationals_dense : Dense mo395349Rationals :=
  Rat.denseRange_cast

private lemma mo395349Rationals_countable : mo395349Rationals.Countable :=
  Set.countable_range (fun q : ℚ => (q : ℝ))

private structure Mo395349Patch where
  carrier : Set ℝ
  closed : IsClosed carrier
  avoids : ∀ ⦃x : ℝ⦄, x ∈ carrier → x ∉ mo395349Rationals

private def Mo395349Patch.empty : Mo395349Patch where
  carrier := ∅
  closed := isClosed_empty
  avoids := by simp

private def Mo395349Patch.union (P Q : Mo395349Patch) : Mo395349Patch where
  carrier := P.carrier ∪ Q.carrier
  closed := P.closed.union Q.closed
  avoids := by
    intro x hx hq
    rcases hx with hx | hx
    · exact P.avoids hx hq
    · exact Q.avoids hx hq

private lemma mo395349_existsPatch (U : Set ℝ) (hU : IsOpen U) :
    ∃ P : Mo395349Patch, P.carrier ⊆ U ∧
      (U.Nonempty → 0 < volume P.carrier) := by
  classical
  by_cases hne : U.Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    let C := Metric.closedBall x (r / 2)
    have hCclosed : IsClosed C := Metric.isClosed_closedBall
    have hCU : C ⊆ U :=
      (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hball
    have hCpos : 0 < volume C := by
      change 0 < volume (Metric.closedBall x (r / 2))
      rw [Real.volume_closedBall]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hsmall : volume mo395349Rationals < volume C := by
      rw [mo395349Rationals_countable.measure_zero volume]
      exact hCpos
    obtain ⟨V, hQV, hV, hVC⟩ :=
      Set.exists_isOpen_lt_of_lt (μ := (volume : Measure ℝ))
        mo395349Rationals (volume C) hsmall
    have hcover : C ⊆ (C \ V) ∪ V := by
      intro y hy
      by_cases hyV : y ∈ V
      · exact Or.inr hyV
      · exact Or.inl ⟨hy, hyV⟩
    have hpos : 0 < volume (C \ V) := by
      by_contra h
      have hz : volume (C \ V) = 0 :=
        le_antisymm (le_of_not_gt h) zero_le
      have hle : volume C ≤ volume (C \ V) + volume V :=
        (measure_mono (μ := (volume : Measure ℝ)) hcover).trans
          (measure_union_le (C \ V) V)
      rw [hz, zero_add] at hle
      exact (not_lt_of_ge hle) hVC
    let P : Mo395349Patch :=
      ⟨C \ V, hCclosed.inter hV.isClosed_compl, by
        intro y hy hq
        exact hy.2 (hQV hq)⟩
    exact ⟨P, (fun _ hy => hCU hy.1), fun _ => hpos⟩
  · refine ⟨Mo395349Patch.empty, ?_, fun h => (hne h).elim⟩
    simp [Mo395349Patch.empty]

private lemma mo395349_diff_nonempty {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) (P : Mo395349Patch) :
    (U \ P.carrier).Nonempty := by
  obtain ⟨x, hxQ, hxU⟩ := mo395349Rationals_dense.exists_mem_open hU hne
  exact ⟨x, hxU, fun hxP => P.avoids hxP hxQ⟩

set_option maxHeartbeats 2000000 in
private lemma mo395349_patchFamilies (U : ℕ → Set ℝ) (hU : ∀ n, IsOpen (U n)) :
    ∃ A B : ℕ → Mo395349Patch,
      (∀ n, (A n).carrier ⊆ U n ∧ (B n).carrier ⊆ U n) ∧
      (∀ n, (U n).Nonempty → 0 < volume (A n).carrier ∧ 0 < volume (B n).carrier) ∧
      (∀ i j x, x ∈ (A i).carrier → x ∈ (A j).carrier → i = j) ∧
      (∀ i j x, x ∈ (A i).carrier → x ∈ (B j).carrier → False) := by
  classical
  have hex (n : ℕ) (P : Mo395349Patch) :
      ∃ K : Mo395349Patch, K.carrier ⊆ U n \ P.carrier ∧
        ((U n \ P.carrier).Nonempty → 0 < volume K.carrier) :=
    mo395349_existsPatch (U n \ P.carrier) ((hU n).inter P.closed.isOpen_compl)
  let pick (n : ℕ) (P : Mo395349Patch) := Classical.choose (hex n P)
  have hPick (n : ℕ) (P : Mo395349Patch) :
      (pick n P).carrier ⊆ U n \ P.carrier ∧
        ((U n).Nonempty → 0 < volume (pick n P).carrier) := by
    have h := Classical.choose_spec (hex n P)
    exact ⟨h.1, fun hne => h.2 (mo395349_diff_nonempty (hU n) hne P)⟩
  let T : ℕ → Mo395349Patch :=
    Nat.rec (motive := fun _ => Mo395349Patch) Mo395349Patch.empty
      (fun n P =>
        let Q := P.union (pick n P)
        Q.union (pick n Q))
  let A (n : ℕ) := pick n (T n)
  let B (n : ℕ) := pick n ((T n).union (A n))
  have hA (n : ℕ) : (A n).carrier ⊆ U n \ (T n).carrier :=
    (hPick n (T n)).1
  have hB (n : ℕ) : (B n).carrier ⊆ U n \ ((T n).union (A n)).carrier :=
    (hPick n ((T n).union (A n))).1
  have hstep (n : ℕ) :
      (T (n + 1)).carrier = ((T n).carrier ∪ (A n).carrier) ∪ (B n).carrier := rfl
  have hmono : Monotone (fun n => (T n).carrier) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    rw [hstep n]
    exact Or.inl (Or.inl hx)
  have hAold {i j : ℕ} (hij : i < j) : (A i).carrier ⊆ (T j).carrier := by
    intro x hx
    have hx' : x ∈ (T (i + 1)).carrier := by
      rw [hstep i]
      exact Or.inl (Or.inr hx)
    exact hmono (Nat.succ_le_of_lt hij) hx'
  have hBold {i j : ℕ} (hij : i < j) : (B i).carrier ⊆ (T j).carrier := by
    intro x hx
    have hx' : x ∈ (T (i + 1)).carrier := by
      rw [hstep i]
      exact Or.inr hx
    exact hmono (Nat.succ_le_of_lt hij) hx'
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(fun _ hx => (hA n hx).1), (fun _ hx => (hB n hx).1)⟩
  · intro n hne
    exact ⟨(hPick n (T n)).2 hne, (hPick n ((T n).union (A n))).2 hne⟩
  · intro i j x hx hy
    rcases lt_trichotomy i j with hij | hij | hji
    · exact ((hA j hy).2 (hAold hij hx)).elim
    · exact hij
    · exact ((hA i hx).2 (hAold hji hy)).elim
  · intro i j x hx hy
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hB j hy).2 (Or.inl (hAold hij hx))
    · subst j
      exact (hB i hy).2 (Or.inr hx)
    · exact (hA i hx).2 (hBold hji hy)

private noncomputable def mo395349Height (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

private lemma mo395349Height_pos (n : ℕ) : 0 < mo395349Height n := by
  unfold mo395349Height
  positivity

private noncomputable def mo395349Spikes (D : ℕ → Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n, x ∈ D n then mo395349Height (Classical.choose h) else 0

private lemma mo395349Spikes_zero (D : ℕ → Set ℝ) {x : ℝ}
    (h : ¬ ∃ n, x ∈ D n) : mo395349Spikes D x = 0 := by
  classical
  rw [mo395349Spikes, dif_neg h]

private lemma mo395349Spikes_value {D : ℕ → Set ℝ}
    (hunique : ∀ i j x, x ∈ D i → x ∈ D j → i = j)
    {n : ℕ} {x : ℝ} (hx : x ∈ D n) :
    mo395349Spikes D x = mo395349Height n := by
  classical
  have hex : ∃ i, x ∈ D i := ⟨n, hx⟩
  have hi : Classical.choose hex = n :=
    hunique _ _ _ (Classical.choose_spec hex) hx
  rw [mo395349Spikes, dif_pos hex, hi]

private lemma mo395349Spikes_continuous {A : ℕ → Mo395349Patch} {D : ℕ → Set ℝ}
    (hD : ∀ n, D n ⊆ (A n).carrier) {x : ℝ}
    (hx : ¬ ∃ n, x ∈ (A n).carrier) : ContinuousAt (mo395349Spikes D) x := by
  classical
  have havoid (N : ℕ) : ∀ᶠ y in 𝓝 x, ∀ n : ℕ, n < N → y ∉ (A n).carrier := by
    induction N with
    | zero =>
      exact Filter.Eventually.of_forall (fun _ n hn => (Nat.not_lt_zero n hn).elim)
    | succ N ih =>
      have hxN : x ∈ (A N).carrierᶜ := fun h => hx ⟨N, h⟩
      have he : ∀ᶠ y in 𝓝 x, y ∉ (A N).carrier :=
        (A N).closed.isOpen_compl.mem_nhds hxN
      filter_upwards [ih, he] with y hy hyN
      intro n hn
      by_cases h : n < N
      · exact hy n h
      · have heq : n = N := by omega
        rw [heq]
        exact hyN
  have hz : mo395349Spikes D x = 0 :=
    mo395349Spikes_zero D (by
      rintro ⟨n, hn⟩
      exact hx ⟨n, hD n hn⟩)
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [havoid N] with y hy
  rw [hz]
  by_cases hex : ∃ n, y ∈ D n
  · have hj : N ≤ Classical.choose hex := by
      apply le_of_not_gt
      intro hlt
      exact hy _ hlt (hD _ (Classical.choose_spec hex))
    have hjR : (N : ℝ) ≤ (↑(Classical.choose hex) : ℝ) := by
      exact_mod_cast hj
    have hle : mo395349Height (Classical.choose hex) ≤ mo395349Height N := by
      unfold mo395349Height
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [hjR])
    rw [mo395349Spikes, dif_pos hex, Real.dist_eq, sub_zero,
      abs_of_nonneg (mo395349Height_pos _).le]
    exact lt_of_le_of_lt hle hN
  · rw [mo395349Spikes_zero D hex, dist_self]
    exact hε

private lemma mo395349_Ioo_subset_Icc : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := by
  intro x hx
  exact ⟨hx.1.le, hx.2.le⟩

private lemma mo395349Spikes_discontinuous {A : ℕ → Mo395349Patch} {D : ℕ → Set ℝ}
    (hD : ∀ n, D n ⊆ (A n).carrier)
    (hcl : ∀ n, (A n).carrier ⊆ closure (D n))
    (hinside : ∀ n, (A n).carrier ⊆ Ioo (0 : ℝ) 1)
    (hunique : ∀ i j x, x ∈ D i → x ∈ D j → i = j)
    {n : ℕ} {x : ℝ} (hx : x ∈ (A n).carrier) :
    ¬ ContinuousWithinAt (mo395349Spikes D) (Icc 0 1) x := by
  intro hc
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hinside n hx)) mo395349_Ioo_subset_Icc
  obtain ⟨δ, hδ, hdist⟩ :=
    Metric.continuousAt_iff.mp (hc.continuousAt hnhds) (mo395349Height n / 2)
      (half_pos (mo395349Height_pos n))
  obtain ⟨z, hzQ, hzB⟩ := mo395349Rationals_dense.exists_mem_open
    Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
  have hzf : mo395349Spikes D z = 0 := mo395349Spikes_zero D (by
    rintro ⟨i, hi⟩
    exact (A i).avoids (hD i hi) hzQ)
  obtain ⟨y, hyD, hyd⟩ := Metric.mem_closure_iff.mp (hcl n hx) δ hδ
  have hyclose : dist y x < δ := by
    simpa only [dist_comm] using hyd
  have hz' := hdist (Metric.mem_ball.mp hzB)
  have hy' := hdist hyclose
  rw [hzf, Real.dist_eq] at hz'
  rw [mo395349Spikes_value hunique hyD, Real.dist_eq] at hy'
  have hzlt := (abs_lt.mp hz').1
  have hylt := (abs_lt.mp hy').2
  linarith only [hzlt, hylt]

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_395349.main := by
  classical
  obtain ⟨q, hq⟩ := exists_surjective_nat (ℚ × ℚ)
  let U (n : ℕ) : Set ℝ :=
    Ioo ((q n).1 : ℝ) ((q n).2 : ℝ) ∩ Ioo 0 1
  have hU (n : ℕ) : IsOpen (U n) := isOpen_Ioo.inter isOpen_Ioo
  obtain ⟨A, B, hsub, hpos, hunique, hdisjoint⟩ := mo395349_patchFamilies U hU
  have hAinside (n : ℕ) : (A n).carrier ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ((hsub n).1 hx).2
  have hds (n : ℕ) :
      ∃ s ⊆ (A n).carrier, s.Countable ∧ (A n).carrier ⊆ closure s :=
    (TopologicalSpace.IsSeparable.of_separableSpace (A n).carrier).exists_countable_dense_subset
  choose D hD hcount hcl using hds
  have hDunique : ∀ i j x, x ∈ D i → x ∈ D j → i = j := by
    intro i j x hi hj
    exact hunique i j x (hD i hi) (hD j hj)
  let f := mo395349Spikes D
  let c : ℝ → ℝ := fun _ => 0
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hzero : AEMeasurable c μ := measurable_const.aemeasurable
  have hce (x : ℝ) : ContinuousWithinAt c (Icc 0 1) x :=
    continuous_const.continuousWithinAt
  have heq : c =ᵐ[μ] f := by
    have hv : volume (⋃ n, D n) = 0 :=
      (Set.countable_iUnion hcount).measure_zero volume
    have hle : μ (⋃ n, D n) ≤ volume (⋃ n, D n) :=
      Measure.restrict_apply_le (μ := (volume : Measure ℝ)) _ _
    have hnull : μ (⋃ n, D n) = 0 := by
      rw [hv] at hle
      exact le_antisymm hle zero_le
    have hsupport : {x : ℝ | ¬ (0 : ℝ) = f x} ⊆ ⋃ n, D n := by
      intro x hx
      by_contra hn
      have hf : f x = 0 := mo395349Spikes_zero D (by
        rintro ⟨n, hnD⟩
        exact hn (Set.mem_iUnion.mpr ⟨n, hnD⟩))
      exact hx hf.symm
    change ∀ᵐ x ∂μ, (0 : ℝ) = f x
    exact ae_iff.mpr (measure_mono_null hsupport hnull)
  have hcon {x : ℝ} (hx : ¬ ∃ n, x ∈ (A n).carrier) :
      ContinuousWithinAt f (Icc 0 1) x :=
    (mo395349Spikes_continuous (A := A) hD hx).continuousWithinAt
  have hdisc (n : ℕ) {x : ℝ} (hx : x ∈ (A n).carrier) :
      ¬ ContinuousWithinAt f (Icc 0 1) x :=
    mo395349Spikes_discontinuous (A := A) (n := n) hD hcl hAinside hDunique hx
  refine ⟨f, hzero.congr heq, ?_, ?_⟩
  · apply Set.ext
    intro x
    constructor
    · intro hx
      by_cases hn : ∃ n, x ∈ (A n).carrier
      · obtain ⟨n, hn⟩ := hn
        exact Or.inl ⟨hx, hdisc n hn, c, hzero, heq, hce x⟩
      · exact Or.inr ⟨hx, hcon hn⟩
    · rintro (hr | hc)
      · exact hr.1
      · exact hc.1
  · intro a b ha hab hb
    obtain ⟨p, hap, hpm⟩ := exists_rat_btwn (show a < (a + b) / 2 by linarith)
    obtain ⟨r, hmr, hrb⟩ := exists_rat_btwn (show (a + b) / 2 < b by linarith)
    obtain ⟨n, hn⟩ := hq (p, r)
    have hUn : U n = Ioo (p : ℝ) (r : ℝ) ∩ Ioo (0 : ℝ) 1 := by
      dsimp only [U]
      rw [hn]
    have hne : (U n).Nonempty := by
      rw [hUn]
      exact ⟨(a + b) / 2, ⟨hpm, hmr⟩,
        ⟨lt_of_le_of_lt ha (lt_trans hap hpm), lt_of_lt_of_le (lt_trans hmr hrb) hb⟩⟩
    have hsmall : U n ⊆ Ioo a b := by
      rw [hUn]
      intro x hx
      exact ⟨lt_trans hap hx.1.1, lt_trans hx.1.2 hrb⟩
    constructor
    · refine lt_of_lt_of_le (hpos n hne).1
        (measure_mono (μ := (volume : Measure ℝ)) ?_)
      intro x hx
      have hxU := (hsub n).1 hx
      exact ⟨hsmall hxU,
        ⟨mo395349_Ioo_subset_Icc hxU.2, hdisc n hx, c, hzero, heq, hce x⟩⟩
    · refine lt_of_lt_of_le (hpos n hne).2
        (measure_mono (μ := (volume : Measure ℝ)) ?_)
      intro x hx
      have hxU := (hsub n).2 hx
      have hxA : ¬ ∃ i, x ∈ (A i).carrier := by
        rintro ⟨i, hi⟩
        exact hdisjoint i n x hi hx
      exact ⟨hsmall hxU, ⟨mo395349_Ioo_subset_Icc hxU.2, hcon hxA⟩⟩
