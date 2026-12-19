import OMAStatements.S_mo_483655
open OMA.S_mo_483655 Set Metric MeasureTheory Module
open scoped ENNReal RealInnerProductSpace
namespace OMA_Helpers
variable {d n : ℕ} {K : Set (Space d)}

def Small (K : Set (Space d)) := ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1

lemma cut (x y z : Space d) (hx : dist x z ≤ 1) (hy : dist y z ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    dist (x - s • (x-y)) z ^ 2 ≤ 1 - s*(1-s)*‖x-y‖^2 := by
  rw [dist_eq_norm, sub_right_comm, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  have h : ‖(x-z)-(x-y)‖^2 ≤ 1 := by
    rw [show (x-z)-(x-y) = y-z by abel, ← dist_eq_norm]
    nlinarith [dist_nonneg (x := y) (y := z)]
  rw [norm_sub_sq_real] at h
  have h' : ‖x-z‖^2 ≤ 1 := by
    rw [← dist_eq_norm]
    nlinarith [dist_nonneg (x := x) (y := z)]
  linarith only [mul_le_mul_of_nonneg_left h hs,
    mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr ht)]

lemma support (h : Small K) (full : ∀ w, (∀ z ∈ K, dist w z ≤ 1) → w ∈ K)
    (x u : Space d) (hx : x ∈ K) (hu : ‖u‖ = 1)
    (hm : ∀ w ∈ K, ⟪w,u⟫ ≤ ⟪x,u⟫) : x-u ∈ K := by
  apply full
  intro y hy
  by_contra! bad
  rw [dist_eq_norm, sub_right_comm] at bad
  have g : 0 < ‖x-y‖^2 / 2 - ⟪x-y,u⟫ := by
    have hh : 1 < ‖x-y-u‖^2 := by nlinarith
    rw [norm_sub_sq_real, hu] at hh
    linarith
  let s := min (‖x-y‖^2 / 2 - ⟪x-y,u⟫) (1/2)
  have hs : 0 < s := lt_min g (by norm_num)
  have ht : s ≤ 1/2 := min_le_right _ _
  have hb : ‖x-y‖^2 ≤ 1 := by
    rw [← dist_eq_norm]
    nlinarith [h x hx y hy, dist_nonneg (x := x) (y := y)]
  let r := s*(1-s)*‖x-y‖^2/2
  have hr : 0 ≤ r := by
    have : 0 ≤ 1-s := by linarith
    unfold r
    positivity
  have hw : x - s • (x-y) + r • u ∈ K := by
    apply full
    intro z hz
    have hc := cut x y z (h x hx z hz) (h y hy z hz) s hs.le (by linarith)
    rw [dist_eq_norm] at hc ⊢
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu]
    unfold r
    nlinarith only [hc, sq_nonneg (‖x - s • (x-y) - z‖ - 1)]
  have he := hm _ hw
  rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu] at he
  have hl : s ≤ ‖x-y‖^2 / 2 - ⟪x-y,u⟫ := min_le_left _ _
  have hp : 0 < (1-s)*‖x-y‖^2/2 - ⟪x-y,u⟫ := by
    nlinarith [mul_le_mul_of_nonneg_left hb hs.le]
  unfold r at he
  linarith only [he, mul_pos hs hp]

lemma unitVec (hd : 0 < d) : ∃ u : Space d, ‖u‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0,hd⟩ (1 : ℝ), by simp⟩

lemma center {x y : Space d} (hx : x ∈ K) (hy : y ∈ K)
    (h : Small K) (he : 1 ≤ dist x y) :
    ∃ c : Space d, ∀ z ∈ K, dist c z ≤ 7/8 := by
  refine ⟨x - (1/2 : ℝ) • (x-y), fun z hz => ?_⟩
  have hh := cut x y z (h x hx z hz) (h y hy z hz) (1/2) (by norm_num) (by norm_num)
  rw [← dist_eq_norm] at hh
  nlinarith

lemma extend (hd : 0 < d) (h : Small K) : ∃ L, WidthOne L ∧ K ⊆ L := by
  obtain ⟨L, hKL, hL, hmax⟩ := zorn_subset_nonempty {S : Set (Space d) | Small S}
    (by
      intro c hc chain _
      refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
      intro x hx y hy
      obtain ⟨a, ha, hxa⟩ := mem_sUnion.mp hx
      obtain ⟨b, hb, hyb⟩ := mem_sUnion.mp hy
      by_cases e : a = b
      · subst b
        exact hc ha x hxa y hyb
      rcases chain ha hb e with hab | hba
      · exact hc hb x (hab hxa) y hyb
      · exact hc ha x hxa y (hba hyb)) K h
  change Small L at hL
  have full : ∀ w, (∀ z ∈ L, dist w z ≤ 1) → w ∈ L := by
    intro w hw
    apply hmax (y := insert w L) _ (subset_insert _ _) (mem_insert _ _)
    rintro a (rfl | ha) b (rfl | hb)
    · simp
    · exact hw _ hb
    · rw [dist_comm]; exact hw _ ha
    · exact hL _ ha _ hb
  have ne : L.Nonempty := by
    by_contra hn
    exact hn ⟨0, full _ fun z hz => (hn ⟨z,hz⟩).elim⟩
  have eq : L = ⋂ z ∈ L, closedBall z 1 := by
    ext x
    simp only [mem_iInter, mem_closedBall]
    exact ⟨hL x, full x⟩
  have cl : IsClosed L := by
    rw [eq]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closedBall
  have cp := (isCompact_iff_isClosed_bounded.mpr ⟨cl,
    isBounded_iff.mpr ⟨1, fun _ hx _ hy => hL _ hx _ hy⟩⟩)
  have chord : ∀ u : Space d, ‖u‖ = 1 → ∃ x ∈ L, x-u ∈ L := by
    intro u hu
    obtain ⟨x,hx,hm⟩ := cp.exists_isMaxOn ne
      (show ContinuousOn (fun w => ⟪w,u⟫) L by fun_prop)
    exact ⟨x,hx,support hL full x u hx hu (fun _ hw => hm hw)⟩
  refine ⟨L, ⟨cp, ?_, ?_, ?_⟩, hKL⟩
  · rw [eq]
    exact convex_iInter fun _ => convex_iInter fun _ => convex_closedBall _ _
  · obtain ⟨u,hu⟩ := unitVec hd
    obtain ⟨x,hx,hy⟩ := chord u hu
    obtain ⟨c,hc⟩ := center hx hy hL (by simp [hu])
    refine ⟨c, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨1/8, by norm_num, fun w hw => full w fun z hz => ?_⟩)⟩
    rw [mem_ball] at hw
    linarith [dist_triangle w c z, hc z hz]
  · intro u hu
    obtain ⟨x,hx,hy⟩ := chord u hu
    refine ⟨⟨x,hx,x-u,hy,by simp [hu]⟩, ?_⟩
    rintro t ⟨a,ha,b,hb,rfl⟩
    simpa [hu, ← dist_eq_norm] using (real_inner_le_norm (a-b) u).trans
      (mul_le_mul_of_nonneg_right
        (show ‖a-b‖ ≤ 1 by rw [← dist_eq_norm]; exact hL _ ha _ hb)
        (norm_nonneg u))

lemma small (h : WidthOne K) : Small K := by
  intro x hx y hy
  rw [dist_eq_norm]
  by_cases e : x-y = 0
  · simp [e]
  have hp := norm_pos_iff.mpr e
  have hu : ‖‖x-y‖⁻¹ • (x-y)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hh := (h.2.2.2 _ hu).2 (show ⟪x-y,‖x-y‖⁻¹ • (x-y)⟫ ∈
    {t : ℝ | ∃ a ∈ K, ∃ b ∈ K, t = ⟪a-b,‖x-y‖⁻¹ • (x-y)⟫} from ⟨x,hx,y,hy,rfl⟩)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul] at hh
  exact hh

lemma far {L : Set (Space d)} (h : WidthOne K) (k : WidthOne L) (dis : Disjoint K L) :
    ∃ a ∈ K, ∃ b ∈ L, 2 < dist a b := by
  obtain ⟨f,r,s,hr,hrs,hs⟩ := geometric_hahn_banach_compact_closed
    h.2.1 h.1 k.2.1 k.1.isClosed dis
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm f
  have fv (x : Space d) : ⟪x,v⟫ = f x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have sep : ∀ a ∈ K, ∀ b ∈ L, ⟪a,v⟫ < ⟪b,v⟫ := by
    intro a ha b hb
    rw [fv, fv]
    exact (hr a ha).trans (hrs.trans (hs b hb))
  have hv : 0 < ‖v‖ := by
    obtain ⟨a,ha⟩ := h.2.2.1
    obtain ⟨b,hb⟩ := k.2.2.1
    apply norm_pos_iff.mpr
    intro e
    simpa [e] using sep a (interior_subset ha) b (interior_subset hb)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  obtain ⟨a,ha,x,hx,he⟩ := (h.2.2.2 u hu).1
  obtain ⟨y,hy,b,hb,hg⟩ := (k.2.2.2 u hu).1
  refine ⟨x,hx,y,hy,?_⟩
  have he' : ⟪a,u⟫ < ⟪b,u⟫ := by
    unfold u
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_lt_mul_of_pos_left (sep a ha b hb) (inv_pos.mpr hv)
  have hh := real_inner_le_norm (y-x) u
  rw [hu, mul_one, inner_sub_left, ← dist_eq_norm, dist_comm] at hh
  rw [inner_sub_left] at he hg
  linarith

lemma forward (h : Attainable d n) : PointTest d n := by
  classical
  obtain ⟨F,B,hF,hB,dis,touch⟩ := h
  choose c hc using touch
  have aux : ∀ i j, ∃ x ∈ B i, ∃ y ∈ B j, i ≠ j → 2 < dist x y := by
    intro i j
    by_cases e : i = j
    · exact ⟨c i,(hc i).2,c j,(hc j).2,fun ne => (ne e).elim⟩
    obtain ⟨a,ha,b,hb,hab⟩ := far (hB i) (hB j) (dis e)
    exact ⟨a,ha,b,hb,fun _ => hab⟩
  choose x hx y hy hxy using aux
  let p := fun i j => if i = j then c i else if i < j then x i j else y j i
  have hp : ∀ i j, p i j ∈ B i := by
    intro i j
    unfold p
    split_ifs
    · exact (hc i).2
    · exact hx i j
    · exact hy j i
  refine ⟨p, fun i j => ?_, fun i j k => small (hB i) _ (hp i j) _ (hp i k), ?_⟩
  · simpa [p] using small hF _ (hc i).1 _ (hc j).1
  intro i j ne
  rcases ne.lt_or_gt with lt | gt
  · simpa [p, ne, ne.symm, lt, lt.asymm] using hxy i j ne
  · rw [dist_comm]
    simpa [p, ne, ne.symm, gt, gt.asymm] using hxy j i ne.symm

lemma reverse (hd : 0 < d) (h : PointTest d n) : Attainable d n := by
  obtain ⟨p,hc,hr,hs⟩ := h
  obtain ⟨F,hF,hsub⟩ := extend hd (K := range (fun i => p i i))
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact hc i j)
  have ex (i : Fin n) := extend hd (K := range (p i))
    (by rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩; exact hr i j k)
  choose B hB hb using ex
  refine ⟨F,B,hF,hB,?_,fun i => ⟨p i i,hsub ⟨i,rfl⟩,hb i ⟨i,rfl⟩⟩⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  intro z hi hj
  have a := small (hB i) (p i j) (hb i ⟨j,rfl⟩) z hi
  have b := small (hB j) z hj (p j i) (hb j ⟨i,rfl⟩)
  linarith [hs i j ne, dist_triangle (p i j) z (p j i)]

lemma pack (c : Fin n → Space d) (o : Space d)
    (hc : ∀ i, dist (c i) o ≤ 2)
    (hs : ∀ i j, i ≠ j → 1/4 ≤ dist (c i) (c j)) : n ≤ 17^d := by
  let μ : Measure (Space d) := Measure.addHaar
  have dis : Pairwise (fun i j => Disjoint (ball (c i) (1/8)) (ball (c j) (1/8))) := by
    intro i j ne
    apply ball_disjoint_ball
    linarith [hs i j ne]
  have sub : (⋃ i, ball (c i) (1/8)) ⊆ ball o (17/8) := by
    apply iUnion_subset
    intro i
    apply ball_subset_ball'
    linarith [hc i]
  have m := measure_mono (μ := μ) sub
  rw [measure_iUnion dis (fun _ => measurableSet_ball), tsum_fintype] at m
  have md : finrank ℝ (Space d) = d := by simp [Space]
  simp only [μ.addHaar_ball_of_pos _ (show (0:ℝ) < 1/8 by norm_num),
    μ.addHaar_ball_of_pos _ (show (0:ℝ) < 17/8 by norm_num), md,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at m
  have J : (n : ℝ≥0∞) * ENNReal.ofReal ((1/8 : ℝ)^d) ≤ ENNReal.ofReal ((17/8 : ℝ)^d) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : Space d) zero_lt_one).ne'
      measure_ball_lt_top.ne).1 m
  have hh : (n : ℝ) ≤ (17 : ℝ)^d := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg (show (0:ℝ) ≤ 17/8 by norm_num) d) J
    simpa [div_eq_mul_inv, mul_pow] using this
  exact_mod_cast hh

lemma bound (hd : 0 < d) (h : Attainable d n) : n ≤ 17^d := by
  obtain ⟨F,B,hF,hB,dis,touch⟩ := h
  obtain ⟨o,ho⟩ := hF.2.2.1
  obtain ⟨u,hu⟩ := unitVec hd
  have ex : ∀ i, ∃ c : Space d, ∀ z ∈ B i, dist c z ≤ 7/8 := by
    intro i
    obtain ⟨x,hx,y,hy,he⟩ := ((hB i).2.2.2 u hu).1
    apply center hx hy (small (hB i))
    have hh := real_inner_le_norm (x-y) u
    rw [hu, mul_one, ← dist_eq_norm] at hh
    exact he.le.trans hh
  choose c hc using ex
  apply pack c o
  · intro i
    obtain ⟨z,hz,hb⟩ := touch i
    linarith [dist_triangle (c i) z o, hc i z hb, small hF z hz o (interior_subset ho)]
  intro i j ne
  obtain ⟨x,hx,y,hy,he⟩ := far (hB i) (hB j) (dis ne)
  have hh := hc i x hx
  rw [dist_comm] at hh
  linarith [hc j y hy, dist_triangle x (c i) y, dist_triangle (c i) (c j) y]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_483655.main := by
  classical
  intro d hd
  unfold answer
  have h0 : PointTest d 0 := ⟨fun _ _ => 0, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  refine ⟨OMA_Helpers.reverse hd (Nat.findGreatest_spec (Nat.zero_le _) h0), ?_⟩
  intro n hn
  exact Nat.le_findGreatest (OMA_Helpers.bound hd hn) (OMA_Helpers.forward hn)
