import OMAReductions.R_opg_obstacle_number_of_planar_graphs_R1

namespace OpGObstacleH1

open OMA.S_opg_obstacle_number_of_planar_graphs
open Set

/-! ### Section 1: Basic geometry of axis-aligned segments in the plane -/

lemma mem_segment_iff_prod (a b q : Point) :
    q ∈ segment ℝ a b ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        q.1 = (1 - t) * a.1 + t * b.1 ∧ q.2 = (1 - t) * a.2 + t * b.2 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t, ht0, ht1, ?_, ?_⟩
    · simp [Prod.smul_fst, Prod.fst_add]
      ring
    · simp [Prod.smul_snd, Prod.snd_add]
      ring
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    ext
    · simp [Prod.smul_fst, Prod.fst_add, h1]
      ring
    · simp [Prod.smul_snd, Prod.snd_add, h2]
      ring

lemma mem_horiz_segment {a b q : Point} (hy : a.2 = b.2) (hx : a.1 ≤ b.1) :
    q ∈ segment ℝ a b ↔ a.1 ≤ q.1 ∧ q.1 ≤ b.1 ∧ q.2 = a.2 := by
  rw [mem_segment_iff_prod]
  constructor
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · rw [← hy] at h2; linarith
  · rintro ⟨h1, h2, h3⟩
    by_cases heq : a.1 = b.1
    · refine ⟨0, le_refl 0, zero_le_one, ?_, ?_⟩ <;> linarith
    · have hlt : a.1 < b.1 := lt_of_le_of_ne hx heq
      have hpos : 0 < b.1 - a.1 := sub_pos.mpr hlt
      refine ⟨(q.1 - a.1) / (b.1 - a.1), ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (sub_nonneg.mpr h1) hpos.le
      · rw [div_le_one hpos]; linarith
      · field_simp [hpos.ne']; ring
      · rw [← hy]; field_simp [hpos.ne']; rw [h3]; ring

lemma mem_vert_segment {a b q : Point} (hx : a.1 = b.1) (hy : a.2 ≤ b.2) :
    q ∈ segment ℝ a b ↔ q.1 = a.1 ∧ a.2 ≤ q.2 ∧ q.2 ≤ b.2 := by
  rw [mem_segment_iff_prod]
  constructor
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hx] at h1; linarith
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h2, h3⟩
    by_cases heq : a.2 = b.2
    · refine ⟨0, le_refl 0, zero_le_one, ?_, ?_⟩ <;> linarith
    · have hlt : a.2 < b.2 := lt_of_le_of_ne hy heq
      have hpos : 0 < b.2 - a.2 := sub_pos.mpr hlt
      refine ⟨(q.2 - a.2) / (b.2 - a.2), ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (sub_nonneg.mpr h2) hpos.le
      · rw [div_le_one hpos]; linarith
      · rw [← hx]; field_simp [hpos.ne']; rw [h1]; ring
      · field_simp [hpos.ne']; ring

lemma isCompact_segment (a b : Point) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

lemma isPathConnected_segment (a b : Point) : IsPathConnected (segment ℝ a b) :=
  (convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩

lemma isConnected_segment (a b : Point) : IsConnected (segment ℝ a b) :=
  (isPathConnected_segment a b).isConnected

lemma joinedIn_of_segment_subset {s : Set Point} {a b : Point} (h : segment ℝ a b ⊆ s) :
    JoinedIn s a b :=
  ((isPathConnected_segment a b).joinedIn a (left_mem_segment ℝ a b)
    b (right_mem_segment ℝ a b)).mono h

/-! ### Section 2: Path-connectedness of complements -/

lemma isPathConnected_compl_singleton (p : Point) : IsPathConnected ({p}ᶜ : Set Point) := by
  refine ⟨(p.1 + 1, p.2), ?_, ?_⟩
  · intro h; linarith [congrArg Prod.fst h]
  · intro y hy
    let x : Point := (p.1 + 1, p.2)
    have hpx : x ≠ p := fun h => by linarith [congrArg Prod.fst h]
    have hpy : y ≠ p := hy
    let M : ℝ := max (|x.1| + |y.1| + |p.1| + 1) (|x.2| + |y.2| + |p.2| + 1)
    have hMx : p.1 < M := by
      have h1 : |p.1| < |x.1| + |y.1| + |p.1| + 1 := by
        have := abs_nonneg x.1; have := abs_nonneg y.1; linarith
      exact lt_of_le_of_lt (le_abs_self p.1) (lt_of_lt_of_le h1 (le_max_left _ _))
    have hMy : p.2 < M := by
      have h1 : |p.2| < |x.2| + |y.2| + |p.2| + 1 := by
        have := abs_nonneg x.2; have := abs_nonneg y.2; linarith
      exact lt_of_le_of_lt (le_abs_self p.2) (lt_of_lt_of_le h1 (le_max_right _ _))
    have join_to_M : ∀ z : Point, z ≠ p → JoinedIn ({p}ᶜ : Set Point) z (M, M) := by
      intro z hz
      by_cases hzx : z.1 = p.1
      · have hzy : z.2 ≠ p.2 := fun h => hz (Prod.ext hzx h)
        have h1 : segment ℝ z (M, z.2) ⊆ ({p}ᶜ : Set Point) := by
          intro q hq hp
          subst hp
          rw [mem_segment_iff_prod] at hq
          rcases hq with ⟨t, _, _, _, hq2⟩
          apply hzy; linarith
        have h2 : segment ℝ (M, z.2) (M, M) ⊆ ({p}ᶜ : Set Point) := by
          intro q hq hp
          subst hp
          rw [mem_segment_iff_prod] at hq
          rcases hq with ⟨t, _, _, hq1, _⟩
          linarith
        exact (joinedIn_of_segment_subset h1).trans (joinedIn_of_segment_subset h2)
      · have h1 : segment ℝ z (z.1, M) ⊆ ({p}ᶜ : Set Point) := by
          intro q hq hp
          subst hp
          rw [mem_segment_iff_prod] at hq
          rcases hq with ⟨t, _, _, hq1, _⟩
          apply hzx; linarith
        have h2 : segment ℝ (z.1, M) (M, M) ⊆ ({p}ᶜ : Set Point) := by
          intro q hq hp
          subst hp
          rw [mem_segment_iff_prod] at hq
          rcases hq with ⟨t, _, _, _, hq2⟩
          linarith
        exact (joinedIn_of_segment_subset h1).trans (joinedIn_of_segment_subset h2)
    exact (join_to_M x hpx).trans (join_to_M y hpy).symm

/-- Attaching a horizontal rightward leaf segment `[x0, x1] x {y0}` to a compact set `K`
meeting it only at `(x0, y0)` preserves path-connectedness of the complement. -/
lemma isPathConnected_compl_union_horiz {K : Set Point} {x0 x1 y0 : ℝ}
    (hK_comp : IsCompact K) (hK_conn : IsPathConnected Kᶜ)
    (hx : x0 < x1)
    (hinter : K ∩ segment ℝ (x0, y0) (x1, y0) = {(x0, y0)}) :
    IsPathConnected (K ∪ segment ℝ (x0, y0) (x1, y0))ᶜ := by
  let L : Set Point := segment ℝ (x0, y0) (x1, y0)
  have hKL_comp : IsCompact (K ∪ L) := hK_comp.union (isCompact_segment _ _)
  have hnonempty : (K ∪ L)ᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hKL_comp.isBounded.subset_ball (0 : Point)
    refine ⟨(R + 1, 0), fun hmem => ?_⟩
    have hlt := hR hmem
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hlt
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, abs_zero] at hlt
    have h1 : R + 1 ≤ |R + 1| := le_abs_self _
    have h2 : |R + 1| ≤ max |R + 1| 0 := le_max_left _ _
    linarith
  refine ⟨hnonempty.some, hnonempty.some_mem, ?_⟩
  let p : Point := hnonempty.some
  have hp : p ∈ (K ∪ L)ᶜ := hnonempty.some_mem
  intro q hq
  have hpK : p ∈ Kᶜ := fun h => hp (Or.inl h)
  have hqK : q ∈ Kᶜ := fun h => hq (Or.inl h)
  have hpL : p ∉ L := fun h => hp (Or.inr h)
  have hqL : q ∉ L := fun h => hq (Or.inr h)
  obtain ⟨γ, hγ⟩ := hK_conn.joinedIn p hpK q hqK
  have huK : (x0, y0) ∈ K := by
    have hmem : (x0, y0) ∈ K ∩ L := by rw [hinter]; exact Set.mem_singleton _
    exact hmem.1
  -- Step 1: Uniform positive distance from γ to (x0, y0)
  let f : unitInterval → ℝ := fun t => dist (γ t) (x0, y0)
  have hf_cont : Continuous f := γ.continuous.dist continuous_const
  obtain ⟨t0, _, ht0_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hd_pos : 0 < f t0 := by
    refine dist_pos.mpr fun h => hγ t0 ?_
    rw [h]; exact huK
  let δ : ℝ := min (f t0 / 2) ((x1 - x0) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_d : δ < f t0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lt_len : x0 + δ < x1 := by
    have : δ ≤ (x1 - x0) / 2 := min_le_right _ _
    linarith
  have hγ_away : ∀ t : unitInterval, δ < dist (γ t) (x0, y0) := fun t =>
    lt_of_lt_of_le hδ_lt_d (ht0_min (Set.mem_univ t))
  -- Step 2: Closed rectangle R around L' = [x0 + δ, x1] x {y0} disjoint from F = K ∪ {p, q}
  let L' : Set Point := segment ℝ (x0 + δ, y0) (x1, y0)
  let F : Set Point := K ∪ {p, q}
  have hF_closed : IsClosed F := hK_comp.isClosed.union ((isClosed_singleton).union isClosed_singleton)
  have hL'_disj : Disjoint L' F := by
    rw [Set.disjoint_left]
    intro z hzL' hzF
    have hzL : z ∈ L := by
      rw [show L' = segment ℝ (x0 + δ, y0) (x1, y0) from rfl,
          mem_horiz_segment (a := (x0 + δ, y0)) (b := (x1, y0)) rfl hδ_lt_len.le] at hzL'
      rw [show L = segment ℝ (x0, y0) (x1, y0) from rfl,
          mem_horiz_segment (a := (x0, y0)) (b := (x1, y0)) rfl hx.le]
      exact ⟨by linarith, hzL'.2.1, hzL'.2.2⟩
    rcases hzF with hzK | rfl | rfl
    · have : z ∈ K ∩ L := ⟨hzK, hzL⟩
      rw [hinter, Set.mem_singleton_iff] at this
      rw [show L' = segment ℝ (x0 + δ, y0) (x1, y0) from rfl,
          mem_horiz_segment (a := (x0 + δ, y0)) (b := (x1, y0)) rfl hδ_lt_len.le] at hzL'
      have hx_eq : z.1 = x0 := by rw [this]
      linarith
    · exact hpL hzL
    · exact hqL hzL
  have hball_ex : ∀ z ∈ L', ∃ r > 0, Metric.ball z r ⊆ Fᶜ := by
    intro z hz
    have hzF : z ∈ Fᶜ := Set.disjoint_left.mp hL'_disj hz
    exact Metric.isOpen_iff.mp hF_closed.isOpen_compl z hzF
  choose r hr_pos hr_sub using hball_ex
  -- Cover L' by half-radius balls
  have hL'_comp : IsCompact L' := isCompact_segment _ _
  have hcover : L' ⊆ ⋃ z : L', Metric.ball z.1 (r z.1 z.2 / 2) := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    exact Metric.mem_ball_self (half_pos (hr_pos z hz))
  obtain ⟨T, hT_cov⟩ := hL'_comp.elim_finite_subcover
    (fun z : L' => Metric.ball z.1 (r z.1 z.2 / 2))
    (fun _ => Metric.isOpen_ball) hcover
  let ε : ℝ := min (δ / 2) (T.inf' (by
      by_contra hT_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
      have hmem : (x1, y0) ∈ L' := right_mem_segment ℝ _ _
      have := hT_cov hmem
      simp [hT_empty] at this)
    (fun z => r z.1 z.2 / 4))
  have hε_pos : 0 < ε := by
    refine lt_min (by linarith) ?_
    rw [Finset.lt_inf'_iff]
    intro z _
    linarith [hr_pos z.1 z.2]
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_r : ∀ z ∈ T, ε < r z.1 z.2 / 2 := by
    intro z hz
    have h1 : ε ≤ r z.1 z.2 / 4 := le_trans (min_le_right _ _) (Finset.inf'_le _ hz)
    linarith [hr_pos z.1 z.2]
  let R : Set Point := Set.Icc (x0 + δ) (x1 + ε) ×ˢ Set.Icc (y0 - ε) (y0 + ε)
  have hR_closed : IsClosed R := isClosed_Icc.prod isClosed_Icc
  have hR_disj_F : Disjoint R F := by
    rw [Set.disjoint_left]
    intro w hwR hwF
    let w' : Point := (min w.1 x1, y0)
    have hw'_L' : w' ∈ L' := by
      rw [show L' = segment ℝ (x0 + δ, y0) (x1, y0) from rfl,
          mem_horiz_segment (a := (x0 + δ, y0)) (b := (x1, y0)) rfl hδ_lt_len.le]
      exact ⟨le_min hwR.1.1 hδ_lt_len.le, min_le_right _ _, rfl⟩
    have hcov_w' := hT_cov hw'_L'
    simp only [Set.mem_iUnion] at hcov_w'
    rcases hcov_w' with ⟨z, hzT, hw'_ball⟩
    have hdist_ww' : dist w w' ≤ ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · rw [abs_le]
        have h1 : w.1 ≤ x1 + ε := hwR.1.2
        have h2 : min w.1 x1 ≤ w.1 := min_le_left _ _
        have h3 : w.1 - min w.1 x1 ≤ ε := by
          rcases le_total w.1 x1 with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]; linarith
        exact ⟨by linarith, h3⟩
      · rw [abs_le]
        exact ⟨by linarith [hwR.2.1], by linarith [hwR.2.2]⟩
    have hdist_wz : dist w z.1 < r z.1 z.2 := by
      calc dist w z.1 ≤ dist w w' + dist w' z.1 := dist_triangle w w' z.1
        _ < ε + r z.1 z.2 / 2 := add_lt_add_of_le_of_lt hdist_ww' (Metric.mem_ball.mp hw'_ball)
        _ < r z.1 z.2 / 2 + r z.1 z.2 / 2 := by linarith [hε_lt_r z hzT]
        _ = r z.1 z.2 := add_halves _
    exact hr_sub z.1 z.2 hdist_wz hwF
  have hpR : p ∉ R := fun h => Set.disjoint_left.mp hR_disj_F h (Or.inr (Or.inl rfl))
  have hqR : q ∉ R := fun h => Set.disjoint_left.mp hR_disj_F h (Or.inr (Or.inr rfl))
  have hR_disj_K : Disjoint R K := hR_disj_F.mono_right Set.subset_union_left
  -- Any point on γ outside R is outside K ∪ L
  have hγ_outside_R : ∀ t : unitInterval, γ t ∉ R → γ t ∈ (K ∪ L)ᶜ := by
    intro t htR hmem
    rcases hmem with hK | hL
    · exact hγ t hK
    · rw [show L = segment ℝ (x0, y0) (x1, y0) from rfl,
          mem_horiz_segment (a := (x0, y0)) (b := (x1, y0)) rfl hx.le] at hL
      by_cases hle : (γ t).1 < x0 + δ
      · have hdist : dist (γ t) (x0, y0) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hL.2.2, sub_self, abs_zero]
          refine max_lt ?_ hδ_pos
          rw [abs_lt]; constructor <;> linarith
        linarith [hγ_away t]
      · apply htR
        exact ⟨⟨by linarith, by linarith [hL.2.1]⟩, ⟨by linarith [hL.2.2], by linarith [hL.2.2]⟩⟩
  -- Step 3: Three-sided detour arc C = top ∪ right ∪ bottom of R
  let Ctop : Set Point := segment ℝ (x0 + δ, y0 + ε) (x1 + ε, y0 + ε)
  let Cright : Set Point := segment ℝ (x1 + ε, y0 + ε) (x1 + ε, y0 - ε)
  let Cbot : Set Point := segment ℝ (x0 + δ, y0 - ε) (x1 + ε, y0 - ε)
  let C : Set Point := (Ctop ∪ Cright) ∪ Cbot
  have hC_sub_R : C ⊆ R := by
    intro w hw
    rcases hw with (h | h) | h
    · rw [show Ctop = segment ℝ (x0 + δ, y0 + ε) (x1 + ε, y0 + ε) from rfl,
          mem_horiz_segment (a := (x0 + δ, y0 + ε)) (b := (x1 + ε, y0 + ε)) rfl (by linarith)] at h
      exact ⟨⟨h.1, h.2.1⟩, ⟨by linarith [h.2.2], by linarith [h.2.2]⟩⟩
    · rw [show Cright = segment ℝ (x1 + ε, y0 + ε) (x1 + ε, y0 - ε) from rfl,
          segment_symm, mem_vert_segment (a := (x1 + ε, y0 - ε)) (b := (x1 + ε, y0 + ε)) rfl (by linarith)] at h
      exact ⟨⟨by linarith [h.1], by linarith [h.1]⟩, ⟨h.2.1, h.2.2⟩⟩
    · rw [show Cbot = segment ℝ (x0 + δ, y0 - ε) (x1 + ε, y0 - ε) from rfl,
          mem_horiz_segment (a := (x0 + δ, y0 - ε)) (b := (x1 + ε, y0 - ε)) rfl (by linarith)] at h
      exact ⟨⟨h.1, h.2.1⟩, ⟨by linarith [h.2.2], by linarith [h.2.2]⟩⟩
  have hC_sub_compl : C ⊆ (K ∪ L)ᶜ := by
    intro w hw hmem
    rcases hmem with hK | hL
    · exact Set.disjoint_left.mp hR_disj_K (hC_sub_R hw) hK
    · rw [show L = segment ℝ (x0, y0) (x1, y0) from rfl,
          mem_horiz_segment (a := (x0, y0)) (b := (x1, y0)) rfl hx.le] at hL
      rcases hw with (h | h) | h
      · rw [show Ctop = segment ℝ (x0 + δ, y0 + ε) (x1 + ε, y0 + ε) from rfl,
            mem_horiz_segment (a := (x0 + δ, y0 + ε)) (b := (x1 + ε, y0 + ε)) rfl (by linarith)] at h; linarith [h.2.2, hL.2.2]
      · rw [show Cright = segment ℝ (x1 + ε, y0 + ε) (x1 + ε, y0 - ε) from rfl,
            segment_symm, mem_vert_segment (a := (x1 + ε, y0 - ε)) (b := (x1 + ε, y0 + ε)) rfl (by linarith)] at h; linarith [h.1, hL.2.1]
      · rw [show Cbot = segment ℝ (x0 + δ, y0 - ε) (x1 + ε, y0 - ε) from rfl,
            mem_horiz_segment (a := (x0 + δ, y0 - ε)) (b := (x1 + ε, y0 - ε)) rfl (by linarith)] at h; linarith [h.2.2, hL.2.2]
  have hC_conn : IsPathConnected C := by
    refine ⟨(x1 + ε, y0 + ε), Or.inl (Or.inl (right_mem_segment ℝ _ _)), ?_⟩
    intro w hw
    rcases hw with (h | h) | h
    · exact ((isPathConnected_segment _ _).joinedIn _ (right_mem_segment ℝ _ _) w h).mono
        (fun _ hz => Or.inl (Or.inl hz))
    · exact ((isPathConnected_segment _ _).joinedIn _ (left_mem_segment ℝ _ _) w h).mono
        (fun _ hz => Or.inl (Or.inr hz))
    · have j1 : JoinedIn C (x1 + ε, y0 + ε) (x1 + ε, y0 - ε) :=
        ((isPathConnected_segment _ _).joinedIn _ (left_mem_segment ℝ _ _)
          _ (right_mem_segment ℝ _ _)).mono (fun _ hz => Or.inl (Or.inr hz))
      have j2 : JoinedIn C (x1 + ε, y0 - ε) w :=
        ((isPathConnected_segment _ _).joinedIn _ (right_mem_segment ℝ _ _) w h).mono
          (fun _ hz => Or.inr hz)
      exact j1.trans j2
  -- Any point on γ ∩ R that is not in the open interior box of R must lie on C
  let Rint : Set Point := Set.Ioo (x0 + δ) (x1 + ε) ×ˢ Set.Ioo (y0 - ε) (y0 + ε)
  have hRint_open : IsOpen Rint := isOpen_Ioo.prod isOpen_Ioo
  have hRint_sub_R : Rint ⊆ R := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hbdry_C : ∀ t : unitInterval, γ t ∈ R → γ t ∉ Rint → γ t ∈ C := by
    intro t htR htNotInt
    have hnot_left : (γ t).1 ≠ x0 + δ := by
      intro heq
      have hdist : dist (γ t) (x0, y0) ≤ δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, heq]
        refine max_le ?_ ?_
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith [htR.2.1, htR.2.2]
      linarith [hγ_away t]
    have hx_gt : x0 + δ < (γ t).1 := lt_of_le_of_ne htR.1.1 (Ne.symm hnot_left)
    by_cases hx_eq : (γ t).1 = x1 + ε
    · exact Or.inl (Or.inr (by
        rw [show Cright = segment ℝ (x1 + ε, y0 + ε) (x1 + ε, y0 - ε) from rfl,
            segment_symm, mem_vert_segment (a := (x1 + ε, y0 - ε)) (b := (x1 + ε, y0 + ε)) rfl (by linarith)]
        exact ⟨hx_eq, htR.2.1, htR.2.2⟩))
    · have hx_lt : (γ t).1 < x1 + ε := lt_of_le_of_ne htR.1.2 hx_eq
      by_cases hy_top : (γ t).2 = y0 + ε
      · exact Or.inl (Or.inl (by
          rw [show Ctop = segment ℝ (x0 + δ, y0 + ε) (x1 + ε, y0 + ε) from rfl,
              mem_horiz_segment (a := (x0 + δ, y0 + ε)) (b := (x1 + ε, y0 + ε)) rfl (by linarith)]
          exact ⟨htR.1.1, htR.1.2, hy_top⟩))
      · have hy_lt : (γ t).2 < y0 + ε := lt_of_le_of_ne htR.2.2 hy_top
        by_cases hy_bot : (γ t).2 = y0 - ε
        · exact Or.inr (by
            rw [show Cbot = segment ℝ (x0 + δ, y0 - ε) (x1 + ε, y0 - ε) from rfl,
                mem_horiz_segment (a := (x0 + δ, y0 - ε)) (b := (x1 + ε, y0 - ε)) rfl (by linarith)]
            exact ⟨htR.1.1, htR.1.2, hy_bot⟩)
        · have hy_gt : y0 - ε < (γ t).2 := lt_of_le_of_ne htR.2.1 (Ne.symm hy_bot)
          exact absurd ⟨⟨hx_gt, hx_lt⟩, ⟨hy_gt, hy_lt⟩⟩ htNotInt
  -- Step 4: Either γ avoids R completely, or detour between first and last hit of R
  by_cases hhit : ∃ t : unitInterval, γ t ∈ R
  · let A : Set unitInterval := {t | γ t ∈ R}
    have hA_closed : IsClosed A := hR_closed.preimage γ.continuous
    have hA_comp : IsCompact A := hA_closed.isCompact
    obtain ⟨t1, ht1_A, ht1_min⟩ := hA_comp.exists_isMinOn hhit continuous_id.continuousOn
    obtain ⟨t2, ht2_A, ht2_max⟩ := hA_comp.exists_isMaxOn hhit continuous_id.continuousOn
    have ht1_pos : (0 : ℝ) < t1.1 := by
      refine lt_of_le_of_ne t1.2.1 ?_
      intro h0
      have : t1 = 0 := Subtype.ext h0.symm
      have ht1_R : γ t1 ∈ R := ht1_A
      rw [this, γ.source] at ht1_R
      exact hpR ht1_R
    have ht2_lt_one : t2.1 < (1 : ℝ) := by
      refine lt_of_le_of_ne t2.2.2 ?_
      intro h1
      have : t2 = 1 := Subtype.ext h1
      have ht2_R : γ t2 ∈ R := ht2_A
      rw [this, γ.target] at ht2_R
      exact hqR ht2_R
    have ht1_C : γ t1 ∈ C := by
      refine hbdry_C t1 ht1_A fun ht1_int => ?_
      have hopen : IsOpen (γ ⁻¹' Rint) := hRint_open.preimage γ.continuous
      obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hopen t1 ht1_int
      let s1_val : ℝ := t1.1 - min (r1 / 2) (t1.1 / 2)
      have hs1_mem : s1_val ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · have : min (r1 / 2) (t1.1 / 2) ≤ t1.1 / 2 := min_le_right _ _
          linarith
        · have : 0 < min (r1 / 2) (t1.1 / 2) := lt_min (by linarith) (by linarith)
          linarith [t1.2.2]
      let s1 : unitInterval := ⟨s1_val, hs1_mem⟩
      have hs1_ball : s1 ∈ Metric.ball t1 r1 := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have h1 : 0 < min (r1 / 2) (t1.1 / 2) := lt_min (by linarith) (by linarith)
        have h2 : min (r1 / 2) (t1.1 / 2) ≤ r1 / 2 := min_le_left _ _
        rw [abs_lt]; constructor <;> linarith
      have hs1_A : s1 ∈ A := hRint_sub_R (hr1_sub hs1_ball)
      have hle : t1 ≤ s1 := ht1_min hs1_A
      have hle' : t1.1 ≤ s1_val := hle
      have : 0 < min (r1 / 2) (t1.1 / 2) := lt_min (by linarith) (by linarith)
      linarith
    have ht2_C : γ t2 ∈ C := by
      refine hbdry_C t2 ht2_A fun ht2_int => ?_
      have hopen : IsOpen (γ ⁻¹' Rint) := hRint_open.preimage γ.continuous
      obtain ⟨r2, hr2_pos, hr2_sub⟩ := Metric.isOpen_iff.mp hopen t2 ht2_int
      let s2_val : ℝ := t2.1 + min (r2 / 2) ((1 - t2.1) / 2)
      have hs2_mem : s2_val ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · have : 0 < min (r2 / 2) ((1 - t2.1) / 2) := lt_min (by linarith) (by linarith)
          linarith [t2.2.1]
        · have : min (r2 / 2) ((1 - t2.1) / 2) ≤ (1 - t2.1) / 2 := min_le_right _ _
          linarith
      let s2 : unitInterval := ⟨s2_val, hs2_mem⟩
      have hs2_ball : s2 ∈ Metric.ball t2 r2 := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have h1 : 0 < min (r2 / 2) ((1 - t2.1) / 2) := lt_min (by linarith) (by linarith)
        have h2 : min (r2 / 2) ((1 - t2.1) / 2) ≤ r2 / 2 := min_le_left _ _
        rw [abs_lt]; constructor <;> linarith
      have hs2_A : s2 ∈ A := hRint_sub_R (hr2_sub hs2_ball)
      have hle : s2 ≤ t2 := ht2_max hs2_A
      have hle' : s2_val ≤ t2.1 := hle
      have : 0 < min (r2 / 2) ((1 - t2.1) / 2) := lt_min (by linarith) (by linarith)
      linarith
    -- Build prefix path p -> γ t1 in (K ∪ L)ᶜ
    have hjoin1 : JoinedIn (K ∪ L)ᶜ p (γ t1) := by
      let φ1 : unitInterval → unitInterval := fun s =>
        ⟨s.1 * t1.1, ⟨mul_nonneg s.2.1 t1.2.1, mul_le_one₀ s.2.2 t1.2.1 t1.2.2⟩⟩
      have hφ1_cont : Continuous φ1 :=
        (continuous_subtype_val.mul continuous_const).subtype_mk _
      refine ⟨{ toFun := fun s => γ (φ1 s)
                continuous_toFun := γ.continuous.comp hφ1_cont
                source' := by
                  have : φ1 0 = 0 := Subtype.ext (by simp [φ1])
                  rw [this, γ.source]
                target' := by
                  have : φ1 1 = t1 := Subtype.ext (by simp [φ1])
                  rw [this] }, ?_⟩
      intro s
      by_cases hs1 : s.1 = 1
      · change γ (φ1 s) ∈ (K ∪ L)ᶜ
        have : φ1 s = t1 := Subtype.ext (by simp [φ1, hs1])
        rw [this]
        exact hC_sub_compl ht1_C
      · have hs_lt : s.1 < 1 := lt_of_le_of_ne s.2.2 hs1
        have hφ_lt : (φ1 s).1 < t1.1 := by
          dsimp [φ1]; nlinarith
        refine hγ_outside_R (φ1 s) fun hmem => ?_
        have hle : t1.1 ≤ (φ1 s).1 := ht1_min hmem
        linarith
    -- Build middle path γ t1 -> γ t2 inside C ⊆ (K ∪ L)ᶜ
    have hjoin2 : JoinedIn (K ∪ L)ᶜ (γ t1) (γ t2) :=
      (hC_conn.joinedIn (γ t1) ht1_C (γ t2) ht2_C).mono hC_sub_compl
    -- Build suffix path γ t2 -> q in (K ∪ L)ᶜ
    have hjoin3 : JoinedIn (K ∪ L)ᶜ (γ t2) q := by
      let φ2 : unitInterval → unitInterval := fun s =>
        ⟨t2.1 + s.1 * (1 - t2.1), by
          constructor
          · nlinarith [t2.2.1, s.2.1, t2.2.2]
          · nlinarith [t2.2.1, s.2.2, t2.2.2]⟩
      have hφ2_cont : Continuous φ2 :=
        (continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _
      refine ⟨{ toFun := fun s => γ (φ2 s)
                continuous_toFun := γ.continuous.comp hφ2_cont
                source' := by
                  have : φ2 0 = t2 := Subtype.ext (by simp [φ2])
                  rw [this]
                target' := by
                  have : φ2 1 = 1 := Subtype.ext (by simp [φ2])
                  rw [this, γ.target] }, ?_⟩
      intro s
      by_cases hs0 : s.1 = 0
      · change γ (φ2 s) ∈ (K ∪ L)ᶜ
        have : φ2 s = t2 := Subtype.ext (by simp [φ2, hs0])
        rw [this]
        exact hC_sub_compl ht2_C
      · have hs_pos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        have hφ_gt : t2.1 < (φ2 s).1 := by
          dsimp [φ2]; nlinarith
        refine hγ_outside_R (φ2 s) fun hmem => ?_
        have hle : (φ2 s).1 ≤ t2.1 := ht2_max hmem
        linarith
    exact (hjoin1.trans hjoin2).trans hjoin3
  · push Not at hhit
    exact ⟨γ, fun t => hγ_outside_R t (hhit t)⟩

/-- Helper to transport `isPathConnected_compl_union_horiz` along an affine homeomorphism. -/
lemma isPathConnected_compl_union_of_equiv (e : Point ≃ₜ Point)
    (he_lin : ∀ (t : ℝ) (a b : Point), e (a + t • (b - a)) = e a + t • (e b - e a))
    {K : Set Point} {u v : Point}
    (hK_comp : IsCompact K) (hK_conn : IsPathConnected Kᶜ)
    (hinter : K ∩ segment ℝ u v = {u})
    (h_horiz : (e u).2 = (e v).2 ∧ (e u).1 < (e v).1) :
    IsPathConnected (K ∪ segment ℝ u v)ᶜ := by
  have he_seg : e '' segment ℝ u v = segment ℝ (e u) (e v) := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [segment_eq_image'] at hw ⊢
      rcases hw with ⟨t, ht, rfl⟩
      exact ⟨t, ht, (he_lin t u v).symm⟩
    · intro hq
      rw [segment_eq_image'] at hq
      rcases hq with ⟨t, ht, rfl⟩
      refine ⟨u + t • (v - u), ?_, he_lin t u v⟩
      rw [segment_eq_image']
      exact ⟨t, ht, rfl⟩
  have hK'_comp : IsCompact (e '' K) := hK_comp.image e.continuous
  have hK'_compl : (e '' K)ᶜ = e '' Kᶜ := by
    ext q
    constructor
    · intro hq
      refine ⟨e.symm q, fun h => hq ⟨e.symm q, h, e.apply_symm_apply q⟩, e.apply_symm_apply q⟩
    · rintro ⟨w, hw, rfl⟩ ⟨w', hw', heq⟩
      exact hw (e.injective heq ▸ hw')
  have hK'_conn : IsPathConnected (e '' K)ᶜ := by
    rw [hK'_compl]
    exact hK_conn.image e.continuous
  have hinter' : (e '' K) ∩ segment ℝ (e u) (e v) = {(e u)} := by
    rw [← he_seg, ← Set.image_inter e.injective, hinter, Set.image_singleton]
  have hev_eq : (e v) = ((e v).1, (e u).2) := Prod.ext rfl h_horiz.1.symm
  have heu_eq : (e u) = ((e u).1, (e u).2) := Prod.ext rfl rfl
  have hres : IsPathConnected ((e '' K) ∪ segment ℝ (e u) (e v))ᶜ := by
    rw [heu_eq, hev_eq]
    exact isPathConnected_compl_union_horiz hK'_comp hK'_conn h_horiz.2 (by rwa [← heu_eq, ← hev_eq])
  have hback : (K ∪ segment ℝ u v)ᶜ = e.symm '' ((e '' K) ∪ segment ℝ (e u) (e v))ᶜ := by
    ext w
    constructor
    · intro hw
      refine ⟨e w, ?_, e.symm_apply_apply w⟩
      rintro (⟨a, ha, heq⟩ | hseg)
      · exact hw (Or.inl (e.injective heq ▸ ha))
      · rw [← he_seg] at hseg
        rcases hseg with ⟨a, ha, heq⟩
        exact hw (Or.inr (e.injective heq ▸ ha))
    · rintro ⟨z, hz, rfl⟩ hmem
      apply hz
      rcases hmem with hK | hL
      · exact Or.inl ⟨e.symm z, hK, e.apply_symm_apply z⟩
      · rw [← he_seg]
        exact Or.inr ⟨e.symm z, hL, e.apply_symm_apply z⟩
  rw [hback]
  exact hres.image e.symm.continuous

lemma isPathConnected_compl_union_axis {K : Set Point} {u v : Point}
    (hK_comp : IsCompact K) (hK_conn : IsPathConnected Kᶜ)
    (hinter : K ∩ segment ℝ u v = {u})
    (haxis : (u.2 = v.2 ∧ u.1 ≠ v.1) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)) :
    IsPathConnected (K ∪ segment ℝ u v)ᶜ := by
  rcases haxis with ⟨hy, hx⟩ | ⟨hx, hy⟩
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact isPathConnected_compl_union_of_equiv (Homeomorph.refl Point)
        (fun _ _ _ => rfl) hK_comp hK_conn hinter ⟨hy, hlt⟩
    · let e : Point ≃ₜ Point := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
      exact isPathConnected_compl_union_of_equiv e
        (fun t a b => by ext <;> (simp [e, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]; try ring))
        hK_comp hK_conn hinter ⟨by simp [e, hy], by simp [e]; linarith⟩
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · let e : Point ≃ₜ Point := Homeomorph.prodComm ℝ ℝ
      exact isPathConnected_compl_union_of_equiv e
        (fun t a b => by ext <;> simp [e, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub])
        hK_comp hK_conn hinter ⟨by simp [e, hx], by simp [e, hlt]⟩
    · let e : Point ≃ₜ Point :=
        (Homeomorph.prodComm ℝ ℝ).trans ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))
      exact isPathConnected_compl_union_of_equiv e
        (fun t a b => by ext <;> (simp [e, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]; try ring))
        hK_comp hK_conn hinter ⟨by simp [e, hx], by simp [e]; linarith⟩

/-! ### Section 3: Axis-aligned reachability in open connected sets -/

def AxisStep (U : Set Point) (a b : Point) : Prop :=
  (a.1 = b.1 ∨ a.2 = b.2) ∧ segment ℝ a b ⊆ U

def AxisReach (U : Set Point) : Point → Point → Prop :=
  Relation.ReflTransGen (AxisStep U)

lemma axisStep_symm {U : Set Point} {a b : Point} (h : AxisStep U a b) : AxisStep U b a :=
  ⟨h.1.imp Eq.symm Eq.symm, by rw [segment_symm]; exact h.2⟩

lemma axisReach_symm {U : Set Point} {a b : Point} (h : AxisReach U a b) : AxisReach U b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (axisStep_symm hstep) ih

lemma axisReach_of_ball {U : Set Point} {x y : Point} {r : ℝ}
    (hball : Metric.ball x r ⊆ U) (hy : y ∈ Metric.ball x r) :
    AxisReach U x y := by
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self (by
    have := Metric.mem_ball.mp hy
    exact lt_of_le_of_lt dist_nonneg this)
  let m : Point := (y.1, x.2)
  have hm : m ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hy ⊢
    simp only [m, sub_self, abs_zero]
    exact max_lt (lt_of_le_of_lt (le_max_left _ _) hy)
      (lt_of_le_of_lt (abs_nonneg _) (lt_of_le_of_lt (le_max_left _ _) hy))
  have hconv : Convex ℝ (Metric.ball x r) := convex_ball x r
  have h1 : AxisStep U x m := ⟨Or.inr rfl, (hconv.segment_subset hx hm).trans hball⟩
  have h2 : AxisStep U m y := ⟨Or.inl rfl, (hconv.segment_subset hm hy).trans hball⟩
  exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)

lemma axisReach_all {U : Set Point} {s0 : Point}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hs0 : s0 ∈ U) :
    ∀ x ∈ U, AxisReach U s0 x := by
  let A : Set Point := {x ∈ U | AxisReach U s0 x}
  let B : Set Point := {x ∈ U | ¬ AxisReach U s0 x}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxU, hxR⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
    refine ⟨r, hr_pos, fun y hy => ⟨hr_sub hy, hxR.trans (axisReach_of_ball hr_sub hy)⟩⟩
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro x ⟨hxU, hxNR⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
    refine ⟨r, hr_pos, fun y hy => ⟨hr_sub hy, fun hyR =>
      hxNR (hyR.trans (axisReach_symm (axisReach_of_ball hr_sub hy)))⟩⟩
  have hsub : U ⊆ A ∪ B := fun x hx => by
    by_cases h : AxisReach U s0 x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB => hB.2 hA.2
  have hne : (U ∩ A).Nonempty := ⟨s0, hs0, hs0, Relation.ReflTransGen.refl⟩
  have hUA : U ⊆ A := by
    have hpre := hU_conn.isPreconnected
    have hcontra : ¬ (U ∩ B).Nonempty := by
      intro hneB
      obtain ⟨z, hzU, hzA, hzB⟩ := hpre A B hA_open hB_open hsub hne hneB
      exact hzB.2 hzA.2
    intro x hx
    rcases hsub hx with hA | hB
    · exact hA
    · exact absurd ⟨x, hx, hB⟩ hcontra
  intro x hx
  exact (hUA hx).2

/-- Extract a finite list of vertices witnessing `AxisReach U a b`. -/
lemma exists_axis_chain {U : Set Point} {a b : Point} (h : AxisReach U a b) :
    ∃ L : List Point, a ∈ L ∧ b ∈ L ∧
      (∀ i (hi : i + 1 < L.length), AxisStep U L[i] L[i + 1]) ∧
      L.head? = some a ∧ L.getLast? = some b := by
  induction h with
  | refl =>
    exact ⟨[a], by simp, by simp, fun i hi => by simp at hi, by simp, by simp⟩
  | @tail c d _ hstep ih =>
    rcases ih with ⟨L, haL, hcL, hsteps, hhead, hlast⟩
    refine ⟨L ++ [d], List.mem_append_left _ haL, by simp, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hsteps i hlt
      · have hi_eq : i + 1 = L.length := by omega
        have hi_lt : i < L.length := by omega
        rw [List.getElem_append_left hi_lt]
        have hright : (L ++ [d])[i + 1] = d := by
          rw [List.getElem_append_right (by omega)]
          simp [hi_eq]
        rw [hright]
        have hlast_eq : L[i] = c := by
          have hne : L ≠ [] := by intro h; simp [h] at hi_lt
          have hgl := List.getLast?_eq_some_getLast hne
          rw [hlast] at hgl
          have hceq : L.getLast hne = c := Option.some.inj hgl.symm
          rw [← hceq, List.getLast_eq_getElem]
          congr 1; omega
        rw [hlast_eq]
        exact hstep
    · cases L with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · simp

/-! ### Section 4: Finite Grid and Greedy Spanning Tree -/

section Grid

variable {nx ny : ℕ} (xs : Fin nx ↪o ℝ) (ys : Fin ny ↪o ℝ) (U : Set Point)

def pt (v : Fin nx × Fin ny) : Point := (xs v.1, ys v.2)

lemma pt_injective : Function.Injective (pt xs ys) := by
  intro a b h
  have h1 : xs a.1 = xs b.1 := congrArg Prod.fst h
  have h2 : ys a.2 = ys b.2 := congrArg Prod.snd h
  exact Prod.ext (xs.injective h1) (ys.injective h2)

def GridAdj (u v : Fin nx × Fin ny) : Prop :=
  (((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
   (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))) ∧
  segment ℝ (pt xs ys u) (pt xs ys v) ⊆ U

lemma gridAdj_symm {u v : Fin nx × Fin ny} (h : GridAdj xs ys U u v) : GridAdj xs ys U v u := by
  refine ⟨?_, by rw [segment_symm]; exact h.2⟩
  rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

lemma gridAdj_ne {u v : Fin nx × Fin ny} (h : GridAdj xs ys U u v) : u ≠ v := by
  intro heq; subst heq
  rcases h.1 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega

lemma gridAdj_axis {u v : Fin nx × Fin ny} (h : GridAdj xs ys U u v) :
    ((pt xs ys u).2 = (pt xs ys v).2 ∧ (pt xs ys u).1 ≠ (pt xs ys v).1) ∨
    ((pt xs ys u).1 = (pt xs ys v).1 ∧ (pt xs ys u).2 ≠ (pt xs ys v).2) := by
  rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨by simp [pt, h2], fun heq => ?_⟩
    have := xs.injective heq
    have : u.1.val = v.1.val := congrArg Fin.val this
    omega
  · right
    refine ⟨by simp [pt, h1], fun heq => ?_⟩
    have := ys.injective heq
    have : u.2.val = v.2.val := congrArg Fin.val this
    omega

lemma gridReach_horiz {i1 i2 : Fin nx} {j : Fin ny} (hle : i1.val ≤ i2.val)
    (hseg : segment ℝ (pt xs ys (i1, j)) (pt xs ys (i2, j)) ⊆ U) :
    Relation.ReflTransGen (GridAdj xs ys U) (i1, j) (i2, j) := by
  suffices ∀ d : ℕ, ∀ i1 i2 : Fin nx, i1.val + d = i2.val →
      segment ℝ (pt xs ys (i1, j)) (pt xs ys (i2, j)) ⊆ U →
      Relation.ReflTransGen (GridAdj xs ys U) (i1, j) (i2, j) by
    exact this (i2.val - i1.val) i1 i2 (by omega) hseg
  intro d
  induction d with
  | zero =>
    intro i1 i2 h _
    have : i1 = i2 := Fin.ext (by omega)
    subst this
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro i1 i2 h hsub
    let im : Fin nx := ⟨i1.val + 1, by omega⟩
    have hstep_sub : segment ℝ (pt xs ys (i1, j)) (pt xs ys (im, j)) ⊆
        segment ℝ (pt xs ys (i1, j)) (pt xs ys (i2, j)) := by
      intro q hq
      have h1 : xs i1 ≤ xs im := xs.monotone (show i1 ≤ im by change i1.val ≤ i1.val + 1; omega)
      have h2 : xs im ≤ xs i2 := xs.monotone (show im ≤ i2 by change i1.val + 1 ≤ i2.val; omega)
      rw [mem_horiz_segment (a := pt xs ys (i1, j)) (b := pt xs ys (im, j)) rfl h1] at hq
      rw [mem_horiz_segment (a := pt xs ys (i1, j)) (b := pt xs ys (i2, j)) rfl (le_trans h1 h2)]
      exact ⟨hq.1, le_trans hq.2.1 h2, hq.2.2⟩
    have hrest_sub : segment ℝ (pt xs ys (im, j)) (pt xs ys (i2, j)) ⊆
        segment ℝ (pt xs ys (i1, j)) (pt xs ys (i2, j)) := by
      intro q hq
      have h1 : xs i1 ≤ xs im := xs.monotone (show i1 ≤ im by change i1.val ≤ i1.val + 1; omega)
      have h2 : xs im ≤ xs i2 := xs.monotone (show im ≤ i2 by change i1.val + 1 ≤ i2.val; omega)
      rw [mem_horiz_segment (a := pt xs ys (im, j)) (b := pt xs ys (i2, j)) rfl h2] at hq
      rw [mem_horiz_segment (a := pt xs ys (i1, j)) (b := pt xs ys (i2, j)) rfl (le_trans h1 h2)]
      exact ⟨le_trans h1 hq.1, hq.2.1, hq.2.2⟩
    have hadj : GridAdj xs ys U (i1, j) (im, j) :=
      ⟨Or.inl ⟨Or.inl rfl, rfl⟩, hstep_sub.trans hsub⟩
    exact Relation.ReflTransGen.head hadj (ih im i2 (by simp [im]; omega) (hrest_sub.trans hsub))

lemma gridReach_vert {i : Fin nx} {j1 j2 : Fin ny} (hle : j1.val ≤ j2.val)
    (hseg : segment ℝ (pt xs ys (i, j1)) (pt xs ys (i, j2)) ⊆ U) :
    Relation.ReflTransGen (GridAdj xs ys U) (i, j1) (i, j2) := by
  suffices ∀ d : ℕ, ∀ j1 j2 : Fin ny, j1.val + d = j2.val →
      segment ℝ (pt xs ys (i, j1)) (pt xs ys (i, j2)) ⊆ U →
      Relation.ReflTransGen (GridAdj xs ys U) (i, j1) (i, j2) by
    exact this (j2.val - j1.val) j1 j2 (by omega) hseg
  intro d
  induction d with
  | zero =>
    intro j1 j2 h _
    have : j1 = j2 := Fin.ext (by omega)
    subst this
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro j1 j2 h hsub
    let jm : Fin ny := ⟨j1.val + 1, by omega⟩
    have hstep_sub : segment ℝ (pt xs ys (i, j1)) (pt xs ys (i, jm)) ⊆
        segment ℝ (pt xs ys (i, j1)) (pt xs ys (i, j2)) := by
      intro q hq
      have h1 : ys j1 ≤ ys jm := ys.monotone (show j1 ≤ jm by change j1.val ≤ j1.val + 1; omega)
      have h2 : ys jm ≤ ys j2 := ys.monotone (show jm ≤ j2 by change j1.val + 1 ≤ j2.val; omega)
      rw [mem_vert_segment (a := pt xs ys (i, j1)) (b := pt xs ys (i, jm)) rfl h1] at hq
      rw [mem_vert_segment (a := pt xs ys (i, j1)) (b := pt xs ys (i, j2)) rfl (le_trans h1 h2)]
      exact ⟨hq.1, hq.2.1, le_trans hq.2.2 h2⟩
    have hrest_sub : segment ℝ (pt xs ys (i, jm)) (pt xs ys (i, j2)) ⊆
        segment ℝ (pt xs ys (i, j1)) (pt xs ys (i, j2)) := by
      intro q hq
      have h1 : ys j1 ≤ ys jm := ys.monotone (show j1 ≤ jm by change j1.val ≤ j1.val + 1; omega)
      have h2 : ys jm ≤ ys j2 := ys.monotone (show jm ≤ j2 by change j1.val + 1 ≤ j2.val; omega)
      rw [mem_vert_segment (a := pt xs ys (i, jm)) (b := pt xs ys (i, j2)) rfl h2] at hq
      rw [mem_vert_segment (a := pt xs ys (i, j1)) (b := pt xs ys (i, j2)) rfl (le_trans h1 h2)]
      exact ⟨hq.1, le_trans h1 hq.2.1, hq.2.2⟩
    have hadj : GridAdj xs ys U (i, j1) (i, jm) :=
      ⟨Or.inr ⟨rfl, Or.inl rfl⟩, hstep_sub.trans hsub⟩
    exact Relation.ReflTransGen.head hadj (ih jm j2 (by simp [jm]; omega) (hrest_sub.trans hsub))

lemma gridReach_symm {u v : Fin nx × Fin ny}
    (h : Relation.ReflTransGen (GridAdj xs ys U) u v) :
    Relation.ReflTransGen (GridAdj xs ys U) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head (gridAdj_symm xs ys U hs) ih

lemma gridReach_of_axisStep {u v : Fin nx × Fin ny}
    (h : AxisStep U (pt xs ys u) (pt xs ys v)) :
    Relation.ReflTransGen (GridAdj xs ys U) u v := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  rcases h.1 with hx | hy
  · have hu1 : u1 = v1 := xs.injective hx
    subst hu1
    rcases le_total u2.val v2.val with hle | hle
    · exact gridReach_vert xs ys U hle h.2
    · exact gridReach_symm xs ys U (gridReach_vert xs ys U hle (by rw [segment_symm]; exact h.2))
  · have hu2 : u2 = v2 := ys.injective hy
    subst hu2
    rcases le_total u1.val v1.val with hle | hle
    · exact gridReach_horiz xs ys U hle h.2
    · exact gridReach_symm xs ys U (gridReach_horiz xs ys U hle (by rw [segment_symm]; exact h.2))

/-- Any grid point lying on an elementary grid edge must be one of its two endpoints. -/
lemma grid_point_on_grid_edge {u v w : Fin nx × Fin ny}
    (huv : GridAdj xs ys U u v) (hw : pt xs ys w ∈ segment ℝ (pt xs ys u) (pt xs ys v)) :
    w = u ∨ w = v := by
  rcases huv.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h1 with hlt | hgt
    · have hle : xs u.1 ≤ xs v.1 := xs.monotone (show u.1 ≤ v.1 by change u.1.val ≤ v.1.val; omega)
      rw [mem_horiz_segment (by simp [pt, h2]) hle] at hw
      have hw1_ge : u.1 ≤ w.1 := xs.le_iff_le.mp hw.1
      have hw1_le : w.1 ≤ v.1 := xs.le_iff_le.mp hw.2.1
      have hw2 : w.2 = u.2 := ys.injective hw.2.2
      have hcases : w.1.val = u.1.val ∨ w.1.val = v.1.val := by
        have : u.1.val ≤ w.1.val := hw1_ge
        have : w.1.val ≤ v.1.val := hw1_le
        omega
      rcases hcases with heq | heq
      · exact Or.inl (Prod.ext (Fin.ext heq) hw2)
      · exact Or.inr (Prod.ext (Fin.ext heq) (hw2.trans h2))
    · rw [segment_symm] at hw
      have hle : xs v.1 ≤ xs u.1 := xs.monotone (show v.1 ≤ u.1 by change v.1.val ≤ u.1.val; omega)
      rw [mem_horiz_segment (by simp [pt, h2]) hle] at hw
      have hw1_ge : v.1 ≤ w.1 := xs.le_iff_le.mp hw.1
      have hw1_le : w.1 ≤ u.1 := xs.le_iff_le.mp hw.2.1
      have hw2 : w.2 = v.2 := ys.injective hw.2.2
      have hcases : w.1.val = v.1.val ∨ w.1.val = u.1.val := by
        have : v.1.val ≤ w.1.val := hw1_ge
        have : w.1.val ≤ u.1.val := hw1_le
        omega
      rcases hcases with heq | heq
      · exact Or.inr (Prod.ext (Fin.ext heq) hw2)
      · exact Or.inl (Prod.ext (Fin.ext heq) (hw2.trans h2.symm))
  · rcases h2 with hlt | hgt
    · have hle : ys u.2 ≤ ys v.2 := ys.monotone (show u.2 ≤ v.2 by change u.2.val ≤ v.2.val; omega)
      rw [mem_vert_segment (by simp [pt, h1]) hle] at hw
      have hw2_ge : u.2 ≤ w.2 := ys.le_iff_le.mp hw.2.1
      have hw2_le : w.2 ≤ v.2 := ys.le_iff_le.mp hw.2.2
      have hw1 : w.1 = u.1 := xs.injective hw.1
      have hcases : w.2.val = u.2.val ∨ w.2.val = v.2.val := by
        have : u.2.val ≤ w.2.val := hw2_ge
        have : w.2.val ≤ v.2.val := hw2_le
        omega
      rcases hcases with heq | heq
      · exact Or.inl (Prod.ext hw1 (Fin.ext heq))
      · exact Or.inr (Prod.ext (hw1.trans h1) (Fin.ext heq))
    · rw [segment_symm] at hw
      have hle : ys v.2 ≤ ys u.2 := ys.monotone (show v.2 ≤ u.2 by change v.2.val ≤ u.2.val; omega)
      rw [mem_vert_segment (by simp [pt, h1]) hle] at hw
      have hw2_ge : v.2 ≤ w.2 := ys.le_iff_le.mp hw.2.1
      have hw2_le : w.2 ≤ u.2 := ys.le_iff_le.mp hw.2.2
      have hw1 : w.1 = v.1 := xs.injective hw.1
      have hcases : w.2.val = v.2.val ∨ w.2.val = u.2.val := by
        have : v.2.val ≤ w.2.val := hw2_ge
        have : w.2.val ≤ u.2.val := hw2_le
        omega
      rcases hcases with heq | heq
      · exact Or.inr (Prod.ext hw1 (Fin.ext heq))
      · exact Or.inl (Prod.ext (hw1.trans h1.symm) (Fin.ext heq))

/-- Two elementary grid edges with disjoint endpoint sets or sharing at most one endpoint
intersect only at a shared endpoint (specifically, if `v ∉ {a, b}`, any intersection point is `pt u`). -/
lemma grid_edges_inter {a b u v : Fin nx × Fin ny} {q : Point}
    (hab : GridAdj xs ys U a b) (huv : GridAdj xs ys U u v)
    (hva : v ≠ a) (hvb : v ≠ b)
    (hq1 : q ∈ segment ℝ (pt xs ys a) (pt xs ys b))
    (hq2 : q ∈ segment ℝ (pt xs ys u) (pt xs ys v)) :
    q = pt xs ys u := by
  have hgrid_case : ∀ w : Fin nx × Fin ny, q = pt xs ys w → q = pt xs ys u := by
    intro w hqw
    rw [hqw] at hq1 hq2
    rcases grid_point_on_grid_edge xs ys U huv hq2 with rfl | rfl
    · exact hqw
    · rcases grid_point_on_grid_edge xs ys U hab hq1 with h | h
      · exact absurd h hva
      · exact absurd h hvb
  -- Helper for two overlapping elementary 1D intervals
  have h1d_x : ∀ (i1 i2 j1 j2 : Fin nx),
      i1.val + 1 = i2.val → j1.val + 1 = j2.val →
      xs i1 ≤ q.1 → q.1 ≤ xs i2 → xs j1 ≤ q.1 → q.1 ≤ xs j2 →
      (i1 = j1 ∧ i2 = j2) ∨ q.1 = xs j1 ∨ q.1 = xs j2 := by
    intro i1 i2 j1 j2 hi hj h1 h2 h3 h4
    by_cases hlt : i2.val ≤ j1.val
    · have : xs i2 ≤ xs j1 := xs.monotone hlt
      exact Or.inr (Or.inl (le_antisymm (le_trans h2 this) h3))
    · by_cases hgt : j2.val ≤ i1.val
      · have : xs j2 ≤ xs i1 := xs.monotone hgt
        exact Or.inr (Or.inr (le_antisymm h4 (le_trans this h1)))
      · left
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have h1d_y : ∀ (i1 i2 j1 j2 : Fin ny),
      i1.val + 1 = i2.val → j1.val + 1 = j2.val →
      ys i1 ≤ q.2 → q.2 ≤ ys i2 → ys j1 ≤ q.2 → q.2 ≤ ys j2 →
      (i1 = j1 ∧ i2 = j2) ∨ q.2 = ys j1 ∨ q.2 = ys j2 := by
    intro i1 i2 j1 j2 hi hj h1 h2 h3 h4
    by_cases hlt : i2.val ≤ j1.val
    · have : ys i2 ≤ ys j1 := ys.monotone hlt
      exact Or.inr (Or.inl (le_antisymm (le_trans h2 this) h3))
    · by_cases hgt : j2.val ≤ i1.val
      · have : ys j2 ≤ ys i1 := ys.monotone hgt
        exact Or.inr (Or.inr (le_antisymm h4 (le_trans this h1)))
      · left
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rcases hab.1 with ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ <;> rcases huv.1 with ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩
  · -- Both horizontal
    have hq1' : (a.1.val + 1 = b.1.val → xs a.1 ≤ q.1 ∧ q.1 ≤ xs b.1 ∧ q.2 = ys a.2) ∧
                (b.1.val + 1 = a.1.val → xs b.1 ≤ q.1 ∧ q.1 ≤ xs a.1 ∧ q.2 = ys b.2) := by
      constructor
      · intro h; exact (mem_horiz_segment (by simp [pt, hab2])
          (xs.monotone (show a.1 ≤ b.1 by change a.1.val ≤ b.1.val; omega))).mp hq1
      · intro h; rw [segment_symm] at hq1
        exact (mem_horiz_segment (by simp [pt, hab2])
          (xs.monotone (show b.1 ≤ a.1 by change b.1.val ≤ a.1.val; omega))).mp hq1
    have hq2' : (u.1.val + 1 = v.1.val → xs u.1 ≤ q.1 ∧ q.1 ≤ xs v.1 ∧ q.2 = ys u.2) ∧
                (v.1.val + 1 = u.1.val → xs v.1 ≤ q.1 ∧ q.1 ≤ xs u.1 ∧ q.2 = ys v.2) := by
      constructor
      · intro h; exact (mem_horiz_segment (by simp [pt, huv2])
          (xs.monotone (show u.1 ≤ v.1 by change u.1.val ≤ v.1.val; omega))).mp hq2
      · intro h; rw [segment_symm] at hq2
        exact (mem_horiz_segment (by simp [pt, huv2])
          (xs.monotone (show v.1 ≤ u.1 by change v.1.val ≤ u.1.val; omega))).mp hq2
    rcases hab1 with hab1 | hab1 <;> rcases huv1 with huv1 | huv1
    · obtain ⟨h1, h2, hy1⟩ := hq1'.1 hab1
      obtain ⟨h3, h4, hy2⟩ := hq2'.1 huv1
      have hy_eq : a.2 = u.2 := ys.injective (hy1.symm.trans hy2)
      rcases h1d_x a.1 b.1 u.1 v.1 hab1 huv1 h1 h2 h3 h4 with ⟨_, heq2⟩ | hq1x | hq1x
      · exact absurd (Prod.ext heq2.symm (huv2.symm.trans (hy_eq.symm.trans hab2))) hvb
      · exact hgrid_case u (Prod.ext hq1x hy2)
      · exact hgrid_case v (Prod.ext hq1x (hy2.trans (congrArg ys huv2)))
    · obtain ⟨h1, h2, hy1⟩ := hq1'.1 hab1
      obtain ⟨h3, h4, hy2⟩ := hq2'.2 huv1
      have hy_eq : a.2 = v.2 := ys.injective (hy1.symm.trans hy2)
      rcases h1d_x a.1 b.1 v.1 u.1 hab1 huv1 h1 h2 h3 h4 with ⟨heq1, _⟩ | hq1x | hq1x
      · exact absurd (Prod.ext heq1.symm hy_eq.symm) hva
      · exact hgrid_case v (Prod.ext hq1x hy2)
      · exact hgrid_case u (Prod.ext hq1x (hy2.trans (congrArg ys huv2.symm)))
    · obtain ⟨h1, h2, hy1⟩ := hq1'.2 hab1
      obtain ⟨h3, h4, hy2⟩ := hq2'.1 huv1
      have hy_eq : b.2 = u.2 := ys.injective (hy1.symm.trans hy2)
      rcases h1d_x b.1 a.1 u.1 v.1 hab1 huv1 h1 h2 h3 h4 with ⟨_, heq2⟩ | hq1x | hq1x
      · exact absurd (Prod.ext heq2.symm (huv2.symm.trans (hy_eq.symm.trans hab2.symm))) hva
      · exact hgrid_case u (Prod.ext hq1x hy2)
      · exact hgrid_case v (Prod.ext hq1x (hy2.trans (congrArg ys huv2)))
    · obtain ⟨h1, h2, hy1⟩ := hq1'.2 hab1
      obtain ⟨h3, h4, hy2⟩ := hq2'.2 huv1
      have hy_eq : b.2 = v.2 := ys.injective (hy1.symm.trans hy2)
      rcases h1d_x b.1 a.1 v.1 u.1 hab1 huv1 h1 h2 h3 h4 with ⟨heq1, _⟩ | hq1x | hq1x
      · exact absurd (Prod.ext heq1.symm hy_eq.symm) hvb
      · exact hgrid_case v (Prod.ext hq1x hy2)
      · exact hgrid_case u (Prod.ext hq1x (hy2.trans (congrArg ys huv2.symm)))
  · -- First horizontal, second vertical
    have hq2y : q.2 = ys a.2 := by
      rcases hab1 with h | h
      · exact ((mem_horiz_segment (by simp [pt, hab2])
          (xs.monotone (show a.1 ≤ b.1 by change a.1.val ≤ b.1.val; omega))).mp hq1).2.2
      · rw [segment_symm] at hq1
        have := ((mem_horiz_segment (by simp [pt, hab2])
          (xs.monotone (show b.1 ≤ a.1 by change b.1.val ≤ a.1.val; omega))).mp hq1).2.2
        simp [pt, this, hab2]
    have hq1x : q.1 = xs u.1 := by
      rcases huv2 with h | h
      · exact ((mem_vert_segment (by simp [pt, huv1])
          (ys.monotone (show u.2 ≤ v.2 by change u.2.val ≤ v.2.val; omega))).mp hq2).1
      · rw [segment_symm] at hq2
        have := ((mem_vert_segment (by simp [pt, huv1])
          (ys.monotone (show v.2 ≤ u.2 by change v.2.val ≤ u.2.val; omega))).mp hq2).1
        simp [pt, this, huv1]
    exact hgrid_case (u.1, a.2) (Prod.ext hq1x hq2y)
  · -- First vertical, second horizontal
    have hq1x : q.1 = xs a.1 := by
      rcases hab2 with h | h
      · exact ((mem_vert_segment (by simp [pt, hab1])
          (ys.monotone (show a.2 ≤ b.2 by change a.2.val ≤ b.2.val; omega))).mp hq1).1
      · rw [segment_symm] at hq1
        have := ((mem_vert_segment (by simp [pt, hab1])
          (ys.monotone (show b.2 ≤ a.2 by change b.2.val ≤ a.2.val; omega))).mp hq1).1
        simp [pt, this, hab1]
    have hq2y : q.2 = ys u.2 := by
      rcases huv1 with h | h
      · exact ((mem_horiz_segment (by simp [pt, huv2])
          (xs.monotone (show u.1 ≤ v.1 by change u.1.val ≤ v.1.val; omega))).mp hq2).2.2
      · rw [segment_symm] at hq2
        have := ((mem_horiz_segment (by simp [pt, huv2])
          (xs.monotone (show v.1 ≤ u.1 by change v.1.val ≤ u.1.val; omega))).mp hq2).2.2
        simp [pt, this, huv2]
    exact hgrid_case (a.1, u.2) (Prod.ext hq1x hq2y)
  · -- Both vertical
    have hq1' : (a.2.val + 1 = b.2.val → q.1 = xs a.1 ∧ ys a.2 ≤ q.2 ∧ q.2 ≤ ys b.2) ∧
                (b.2.val + 1 = a.2.val → q.1 = xs b.1 ∧ ys b.2 ≤ q.2 ∧ q.2 ≤ ys a.2) := by
      constructor
      · intro h; exact (mem_vert_segment (by simp [pt, hab1])
          (ys.monotone (show a.2 ≤ b.2 by change a.2.val ≤ b.2.val; omega))).mp hq1
      · intro h; rw [segment_symm] at hq1
        exact (mem_vert_segment (by simp [pt, hab1])
          (ys.monotone (show b.2 ≤ a.2 by change b.2.val ≤ a.2.val; omega))).mp hq1
    have hq2' : (u.2.val + 1 = v.2.val → q.1 = xs u.1 ∧ ys u.2 ≤ q.2 ∧ q.2 ≤ ys v.2) ∧
                (v.2.val + 1 = u.2.val → q.1 = xs v.1 ∧ ys v.2 ≤ q.2 ∧ q.2 ≤ ys u.2) := by
      constructor
      · intro h; exact (mem_vert_segment (by simp [pt, huv1])
          (ys.monotone (show u.2 ≤ v.2 by change u.2.val ≤ v.2.val; omega))).mp hq2
      · intro h; rw [segment_symm] at hq2
        exact (mem_vert_segment (by simp [pt, huv1])
          (ys.monotone (show v.2 ≤ u.2 by change v.2.val ≤ u.2.val; omega))).mp hq2
    rcases hab2 with hab2 | hab2 <;> rcases huv2 with huv2 | huv2
    · obtain ⟨hx1, h1, h2⟩ := hq1'.1 hab2
      obtain ⟨hx2, h3, h4⟩ := hq2'.1 huv2
      have hx_eq : a.1 = u.1 := xs.injective (hx1.symm.trans hx2)
      rcases h1d_y a.2 b.2 u.2 v.2 hab2 huv2 h1 h2 h3 h4 with ⟨_, heq2⟩ | hq2y | hq2y
      · exact absurd (Prod.ext (huv1.symm.trans (hx_eq.symm.trans hab1)) heq2.symm) hvb
      · exact hgrid_case u (Prod.ext hx2 hq2y)
      · exact hgrid_case v (Prod.ext (hx2.trans (congrArg xs huv1)) hq2y)
    · obtain ⟨hx1, h1, h2⟩ := hq1'.1 hab2
      obtain ⟨hx2, h3, h4⟩ := hq2'.2 huv2
      have hx_eq : a.1 = v.1 := xs.injective (hx1.symm.trans hx2)
      rcases h1d_y a.2 b.2 v.2 u.2 hab2 huv2 h1 h2 h3 h4 with ⟨heq1, _⟩ | hq2y | hq2y
      · exact absurd (Prod.ext hx_eq.symm heq1.symm) hva
      · exact hgrid_case v (Prod.ext hx2 hq2y)
      · exact hgrid_case u (Prod.ext (hx2.trans (congrArg xs huv1.symm)) hq2y)
    · obtain ⟨hx1, h1, h2⟩ := hq1'.2 hab2
      obtain ⟨hx2, h3, h4⟩ := hq2'.1 huv2
      have hx_eq : b.1 = u.1 := xs.injective (hx1.symm.trans hx2)
      rcases h1d_y b.2 a.2 u.2 v.2 hab2 huv2 h1 h2 h3 h4 with ⟨_, heq2⟩ | hq2y | hq2y
      · exact absurd (Prod.ext (huv1.symm.trans (hx_eq.symm.trans hab1.symm)) heq2.symm) hva
      · exact hgrid_case u (Prod.ext hx2 hq2y)
      · exact hgrid_case v (Prod.ext (hx2.trans (congrArg xs huv1)) hq2y)
    · obtain ⟨hx1, h1, h2⟩ := hq1'.2 hab2
      obtain ⟨hx2, h3, h4⟩ := hq2'.2 huv2
      have hx_eq : b.1 = v.1 := xs.injective (hx1.symm.trans hx2)
      rcases h1d_y b.2 a.2 v.2 u.2 hab2 huv2 h1 h2 h3 h4 with ⟨heq1, _⟩ | hq2y | hq2y
      · exact absurd (Prod.ext hx_eq.symm heq1.symm) hvb
      · exact hgrid_case v (Prod.ext hx2 hq2y)
      · exact hgrid_case u (Prod.ext (hx2.trans (congrArg xs huv1.symm)) hq2y)

def treeSet (v0 : Fin nx × Fin ny)
    (E : Finset ((Fin nx × Fin ny) × (Fin nx × Fin ny))) : Set Point :=
  {pt xs ys v0} ∪ ⋃ e ∈ E, segment ℝ (pt xs ys e.1) (pt xs ys e.2)

structure TreeInv (v0 : Fin nx × Fin ny)
    (V : Finset (Fin nx × Fin ny))
    (E : Finset ((Fin nx × Fin ny) × (Fin nx × Fin ny))) : Prop where
  hv0 : v0 ∈ V
  hedges : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ GridAdj xs ys U e.1 e.2
  hverts : ∀ w ∈ V, pt xs ys w ∈ treeSet xs ys v0 E
  hcomp : IsCompact (treeSet xs ys v0 E)
  hconn : IsConnected (treeSet xs ys v0 E)
  hcompl : IsPathConnected (treeSet xs ys v0 E)ᶜ
  hroot : E.Nonempty → pt xs ys v0 ∈ ⋃ e ∈ E, segment ℝ (pt xs ys e.1) (pt xs ys e.2)

lemma treeInv_step {v0 : Fin nx × Fin ny} {V : Finset (Fin nx × Fin ny)}
    {E : Finset ((Fin nx × Fin ny) × (Fin nx × Fin ny))}
    (hinv : TreeInv xs ys U v0 V E)
    {u v : Fin nx × Fin ny} (hu : u ∈ V) (hv : v ∉ V) (huv : GridAdj xs ys U u v) :
    TreeInv xs ys U v0 (insert v V) (insert (u, v) E) := by
  classical
  have hset_eq : treeSet xs ys v0 (insert (u, v) E) =
      treeSet xs ys v0 E ∪ segment ℝ (pt xs ys u) (pt xs ys v) := by
    ext q
    simp only [treeSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨e, rfl | heE, hqe⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hqe
      · exact Or.inl (Or.inr ⟨e, heE, hqe⟩)
    · rintro ((rfl | ⟨e, heE, hqe⟩) | hq)
      · exact Or.inl rfl
      · exact Or.inr ⟨e, Or.inr heE, hqe⟩
      · exact Or.inr ⟨(u, v), Or.inl rfl, hq⟩
  have hinter : treeSet xs ys v0 E ∩ segment ℝ (pt xs ys u) (pt xs ys v) = {pt xs ys u} := by
    ext q
    constructor
    · rintro ⟨hqT, hqS⟩
      rw [Set.mem_singleton_iff]
      rcases hqT with rfl | hqE
      · rcases grid_point_on_grid_edge xs ys U huv hqS with rfl | rfl
        · rfl
        · exact absurd hinv.hv0 hv
      · simp only [Set.mem_iUnion] at hqE
        rcases hqE with ⟨e, heE, hqe⟩
        have he := hinv.hedges e heE
        exact grid_edges_inter xs ys U he.2.2 huv
          (fun h => hv (h ▸ he.1)) (fun h => hv (h ▸ he.2.1)) hqe hqS
    · rintro rfl
      exact ⟨hinv.hverts u hu, left_mem_segment ℝ _ _⟩
  refine ⟨Finset.mem_insert_of_mem hinv.hv0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heE
    · exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self v V, huv⟩
    · have h := hinv.hedges e heE
      exact ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1, h.2.2⟩
  · intro w hw
    rw [hset_eq]
    rcases Finset.mem_insert.mp hw with rfl | hwV
    · exact Or.inr (right_mem_segment ℝ _ _)
    · exact Or.inl (hinv.hverts w hwV)
  · rw [hset_eq]
    exact hinv.hcomp.union (isCompact_segment _ _)
  · rw [hset_eq]
    exact hinv.hconn.union ⟨pt xs ys u, hinv.hverts u hu, left_mem_segment ℝ _ _⟩
      (isConnected_segment _ _)
  · rw [hset_eq]
    exact isPathConnected_compl_union_axis hinv.hcomp hinv.hcompl hinter (gridAdj_axis xs ys U huv)
  · intro _
    by_cases hE : E.Nonempty
    · have hr := hinv.hroot hE
      simp only [Set.mem_iUnion] at hr ⊢
      rcases hr with ⟨e, heE, hqe⟩
      exact ⟨e, Finset.mem_insert_of_mem heE, hqe⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      have hu0 : u = v0 := by
        have hmem := hinv.hverts u hu
        simp only [treeSet, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.union_empty, Set.mem_singleton_iff] at hmem
        exact pt_injective xs ys hmem
      subst hu0
      simp only [Set.mem_iUnion]
      exact ⟨(u, v), Finset.mem_insert_self _ _, left_mem_segment ℝ _ _⟩

lemma grow_spanning_tree (v0 : Fin nx × Fin ny) :
    ∀ (k : ℕ) (V : Finset (Fin nx × Fin ny)) (E : Finset ((Fin nx × Fin ny) × (Fin nx × Fin ny))),
      (Finset.univ \ V).card ≤ k →
      TreeInv xs ys U v0 V E →
      ∃ V' E', V ⊆ V' ∧ TreeInv xs ys U v0 V' E' ∧
        ∀ u ∈ V', ∀ v, GridAdj xs ys U u v → v ∈ V' := by
  classical
  intro k
  induction k with
  | zero =>
    intro V E hk hinv
    have hfull : Finset.univ \ V = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    refine ⟨V, E, Finset.Subset.refl _, hinv, fun _ _ v _ => ?_⟩
    by_contra hv
    have : v ∈ Finset.univ \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    simp [hfull] at this
  | succ m ih =>
    intro V E hk hinv
    by_cases hstep : ∃ u ∈ V, ∃ v, v ∉ V ∧ GridAdj xs ys U u v
    · rcases hstep with ⟨u, hu, v, hv, huv⟩
      have hcard : (Finset.univ \ insert v V).card ≤ m := by
        have hss : Finset.univ \ insert v V ⊂ Finset.univ \ V := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩,
              fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v V)⟩
          · intro w hw
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ w, fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)⟩
        have hlt := Finset.card_lt_card hss
        omega
      obtain ⟨V', E', hsub, hinv', hclosed⟩ :=
        ih (insert v V) (insert (u, v) E) hcard (treeInv_step xs ys U hinv hu hv huv)
      exact ⟨V', E', (Finset.subset_insert v V).trans hsub, hinv', hclosed⟩
    · push Not at hstep
      exact ⟨V, E, Finset.Subset.refl _, hinv, fun u hu v huv => by
        by_contra hv; exact hstep u hu v hv huv⟩

end Grid

/-! ### Section 5: Empty interior of finite union of grid lines -/

lemma interior_grid_lines_empty (X Y : Finset ℝ) {P : Set Point}
    (hP : P ⊆ {q : Point | q.1 ∈ X ∨ q.2 ∈ Y}) :
    interior P = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  have hx_inf : (Set.Ioo (q.1 - r) (q.1 + r)).Infinite :=
    Set.Ioo_infinite (by linarith)
  have hy_inf : (Set.Ioo (q.2 - r) (q.2 + r)).Infinite :=
    Set.Ioo_infinite (by linarith)
  obtain ⟨x', hx'_Ioo, hx'_nX⟩ := (hx_inf.sdiff X.finite_toSet).nonempty
  obtain ⟨y', hy'_Ioo, hy'_nY⟩ := (hy_inf.sdiff Y.finite_toSet).nonempty
  have hmem_ball : (x', y') ∈ Metric.ball q r := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ?_ ?_
    · rw [abs_lt]; constructor <;> linarith [hx'_Ioo.1, hx'_Ioo.2]
    · rw [abs_lt]; constructor <;> linarith [hy'_Ioo.1, hy'_Ioo.2]
  have hmem_P : (x', y') ∈ P := interior_subset (hr_sub hmem_ball)
  rcases hP hmem_P with hX | hY
  · exact hx'_nX hX
  · exact hy'_nY hY

/-! ### Section 6: Main Theorem -/

theorem main_proof : OMA.R_opg_obstacle_number_of_planar_graphs_R1.H1 := by
  classical
  intro U S hU_open hU_conn hS_ne hS_sub
  obtain ⟨s0, hs0_S⟩ := hS_ne
  have hs0_U : s0 ∈ U := hS_sub hs0_S
  -- Add a second distinct point s1 ∈ U so the spanning tree has at least one edge
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hU_open s0 hs0_U
  let s1 : Point := (s0.1 + r0 / 2, s0.2)
  have hs1_U : s1 ∈ U := by
    apply hr0_sub
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [s1, sub_self, abs_zero]
    refine max_lt ?_ hr0_pos
    rw [abs_lt]; constructor <;> linarith
  have hs1_ne : s1 ≠ s0 := by
    intro h
    have : s0.1 + r0 / 2 = s0.1 := congrArg Prod.fst h
    linarith
  let S' : Finset Point := insert s1 S
  have hS'_sub : (S' : Set Point) ⊆ U := by
    intro x hx
    simp only [S', Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | h
    · exact hs1_U
    · exact hS_sub h
  -- For each s ∈ S', choose an axis-aligned chain from s0 to s in U
  have hchains : ∀ s ∈ S', ∃ L : List Point, s0 ∈ L ∧ s ∈ L ∧
      (∀ i (hi : i + 1 < L.length), AxisStep U L[i] L[i + 1]) ∧
      L.head? = some s0 ∧ L.getLast? = some s := fun s hs =>
    exists_axis_chain (axisReach_all hU_open hU_conn hs0_U s (hS'_sub hs))
  choose chain hchain_s0 hchain_s hchain_steps hchain_head hchain_last using hchains
  -- Collect all x and y coordinates of all vertices appearing in S' and all chains
  let allPts : Finset Point :=
    S' ∪ S'.attach.biUnion (fun s => (chain s.1 s.2).toFinset)
  let X : Finset ℝ := allPts.image Prod.fst
  let Y : Finset ℝ := allPts.image Prod.snd
  let xs : Fin X.card ↪o ℝ := X.orderEmbOfFin rfl
  let ys : Fin Y.card ↪o ℝ := Y.orderEmbOfFin rfl
  have hpt_of_mem : ∀ p ∈ allPts, ∃ v : Fin X.card × Fin Y.card, pt xs ys v = p := by
    intro p hp
    have hx : p.1 ∈ Set.range xs := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem Prod.fst hp
    have hy : p.2 ∈ Set.range ys := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem Prod.snd hp
    rcases hx with ⟨i, hi⟩
    rcases hy with ⟨j, hj⟩
    exact ⟨(i, j), Prod.ext hi hj⟩
  have hs0_all : s0 ∈ allPts := Finset.mem_union_left _ (Finset.mem_insert_of_mem hs0_S)
  have hs1_all : s1 ∈ allPts := Finset.mem_union_left _ (Finset.mem_insert_self s1 S)
  obtain ⟨v0, hv0_eq⟩ := hpt_of_mem s0 hs0_all
  obtain ⟨v1, hv1_eq⟩ := hpt_of_mem s1 hs1_all
  -- Every s ∈ S' is GridAdj-reachable from v0
  have hgrid_reach_S' : ∀ s ∈ S', ∃ v : Fin X.card × Fin Y.card,
      pt xs ys v = s ∧ Relation.ReflTransGen (GridAdj xs ys U) v0 v := by
    intro s hs
    let L := chain s hs
    have hL_all : ∀ p ∈ L, p ∈ allPts := fun p hp =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨s, hs⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr hp⟩)
    have hL_ne : L ≠ [] := by
      intro h; have := hchain_s0 s hs; simp [L, h] at this
    have hL_len_pos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
    have hL_reach : ∀ k (hk : k < L.length),
        ∃ v : Fin X.card × Fin Y.card,
          pt xs ys v = L[k] ∧ Relation.ReflTransGen (GridAdj xs ys U) v0 v := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨v0, ?_, Relation.ReflTransGen.refl⟩
        have hhd := hchain_head s hs
        rw [List.head?_eq_some_iff] at hhd
        rcases hhd with ⟨tl, htl⟩
        have : L[0] = s0 := by
          have h0 : L[0] = (s0 :: tl)[0]'(by rw [← htl]; exact hk) := by
            congr 1
          exact h0
        rw [this, hv0_eq]
      | succ m ih =>
        intro hk
        obtain ⟨vm, hvm_eq, hvm_reach⟩ := ih (by omega)
        obtain ⟨vm1, hvm1_eq⟩ := hpt_of_mem L[m + 1] (hL_all _ (List.getElem_mem hk))
        have hstep : AxisStep U (pt xs ys vm) (pt xs ys vm1) := by
          rw [hvm_eq, hvm1_eq]
          exact hchain_steps s hs m hk
        exact ⟨vm1, hvm1_eq, hvm_reach.trans (gridReach_of_axisStep xs ys U hstep)⟩
    obtain ⟨v, hv_eq, hv_reach⟩ := hL_reach (L.length - 1) (by omega)
    have hlast_eq : L[L.length - 1]'(by omega) = s := by
      have hgl := hchain_last s hs
      rw [List.getLast?_eq_some_getLast hL_ne] at hgl
      have := Option.some.inj hgl
      rw [List.getLast_eq_getElem] at this
      exact this
    rw [hlast_eq] at hv_eq
    exact ⟨v, hv_eq, hv_reach⟩
  -- Build the initial tree invariant at {v0}
  have hinit : TreeInv xs ys U v0 {v0} ∅ := by
    have hset : treeSet xs ys v0 (∅ : Finset _) = {pt xs ys v0} := by
      simp [treeSet]
    refine ⟨Finset.mem_singleton_self v0, fun e he => by simp at he, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton.mp hw, hset]
      exact Set.mem_singleton _
    · rw [hset]; exact isCompact_singleton
    · rw [hset]; exact isConnected_singleton
    · rw [hset]; exact isPathConnected_compl_singleton _
    · intro h; simp at h
  -- Grow the spanning tree to cover the entire GridAdj-component of v0
  obtain ⟨Vfin, Efin, _, hinv, hclosed⟩ :=
    grow_spanning_tree xs ys U v0 (Finset.univ \ {v0}).card {v0} ∅ (le_refl _) hinit
  have hreach_in_Vfin : ∀ v, Relation.ReflTransGen (GridAdj xs ys U) v0 v → v ∈ Vfin := by
    intro v hv
    induction hv with
    | refl => exact hinv.hv0
    | tail _ hstep ih => exact hclosed _ ih _ hstep
  have hv1_in : v1 ∈ Vfin := by
    obtain ⟨v1', hv1'_eq, hv1'_reach⟩ := hgrid_reach_S' s1 (Finset.mem_insert_self s1 S)
    have : v1' = v1 := pt_injective xs ys (hv1'_eq.trans hv1_eq.symm)
    subst this
    exact hreach_in_Vfin v1' hv1'_reach
  have hEfin_ne : Efin.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hmem := hinv.hverts v1 hv1_in
    simp only [treeSet, hE, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.union_empty, Set.mem_singleton_iff] at hmem
    rw [hv1_eq, hv0_eq] at hmem
    exact hs1_ne hmem
  let P : Set Point := treeSet xs ys v0 Efin
  have hP_eq_union : P = ⋃ e ∈ Efin, segment ℝ (pt xs ys e.1) (pt xs ys e.2) := by
    dsimp [P, treeSet]
    exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (hinv.hroot hEfin_ne))
  -- Verify P ⊆ grid lines, hence interior P = ∅ and frontier P = P
  have hP_grid_lines : P ⊆ {q : Point | q.1 ∈ X ∨ q.2 ∈ Y} := by
    rw [hP_eq_union]
    intro q hq
    simp only [Set.mem_iUnion] at hq
    rcases hq with ⟨e, heE, hqe⟩
    have hadj := (hinv.hedges e heE).2.2
    rcases gridAdj_axis xs ys U hadj with ⟨hy, _⟩ | ⟨hx, _⟩
    · right
      rw [mem_segment_iff_prod] at hqe
      rcases hqe with ⟨t, _, _, _, hq2⟩
      have hq2' : q.2 = ys e.1.2 := by
        dsimp [pt] at hy hq2; rw [← hy] at hq2; linarith
      rw [hq2']
      have : ys e.1.2 ∈ Set.range ys := ⟨e.1.2, rfl⟩
      rw [Finset.range_orderEmbOfFin] at this
      exact this
    · left
      rw [mem_segment_iff_prod] at hqe
      rcases hqe with ⟨t, _, _, hq1, _⟩
      have hq1' : q.1 = xs e.1.1 := by
        dsimp [pt] at hx hq1; rw [← hx] at hq1; linarith
      rw [hq1']
      have : xs e.1.1 ∈ Set.range xs := ⟨e.1.1, rfl⟩
      rw [Finset.range_orderEmbOfFin] at this
      exact this
  have hfront : frontier P = P := by
    rw [frontier, hinv.hcomp.isClosed.closure_eq, interior_grid_lines_empty X Y hP_grid_lines,
      Set.sdiff_empty]
  -- Assemble the polygon
  let segs : Finset (Point × Point) := Efin.image (fun e => (pt xs ys e.1, pt xs ys e.2))
  refine ⟨P, ⟨hinv.hcomp, hinv.hconn, hinv.hcompl.isConnected, segs, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, heE, rfl⟩
    intro heq
    exact gridAdj_ne xs ys U (hinv.hedges e heE).2.2 (pt_injective xs ys heq)
  · intro q
    rw [hfront, hP_eq_union]
    simp only [Set.mem_iUnion, segs, Finset.mem_image]
    constructor
    · rintro ⟨e, heE, hqe⟩
      exact ⟨(pt xs ys e.1, pt xs ys e.2), ⟨e, heE, rfl⟩, hqe⟩
    · rintro ⟨p, ⟨e, heE, rfl⟩, hqp⟩
      exact ⟨e, heE, hqp⟩
  · intro s hs
    obtain ⟨v, hv_eq, hv_reach⟩ := hgrid_reach_S' s (Finset.mem_insert_of_mem hs)
    rw [← hv_eq]
    exact hinv.hverts v (hreach_in_Vfin v hv_reach)
  · rw [hP_eq_union]
    intro q hq
    simp only [Set.mem_iUnion] at hq
    rcases hq with ⟨e, heE, hqe⟩
    exact (hinv.hedges e heE).2.2.2 hqe

end OpGObstacleH1

theorem OMA.solution : OMA.R_opg_obstacle_number_of_planar_graphs_R1.H1 :=
  OpGObstacleH1.main_proof
