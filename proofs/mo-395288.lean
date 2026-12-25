import OMAStatements.S_mo_395288

namespace OMA.P_mo_395288

open OMA.S_mo_395288 Filter Topology

lemma compact_hopf (n : ℕ) : CompactSpace (Hopf n) := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.closedBall 0 2 ∩ {v | 1 ≤ ‖v‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have h0 : ∀ v : K, (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
    rintro ⟨v, _, h⟩ rfl
    simp only [Set.mem_setOf_eq, norm_zero] at h
    linarith
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let f : K → Hopf n := fun v => proj ⟨v, h0 v⟩
  have hf : Continuous f := continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨v, rfl⟩ := Quotient.exists_rep p
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 v.2) (one_lt_two : (1 : ℝ) < 2)
    have e : ‖(2 : ℝ) ^ (-k) • (v : EuclideanSpace ℝ (Fin (n + 1)))‖ = ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ / 2 ^ k := by
      rw [norm_smul, zpow_neg, norm_inv, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    refine ⟨⟨(2 : ℝ) ^ (-k) • v, ?_, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, e, div_le_iff₀ hp]
      rw [zpow_add_one₀ two_ne_zero] at hk2
      linarith
    · change 1 ≤ ‖_‖
      rw [e, le_div_iff₀ hp]; linarith
    · exact Quotient.sound ⟨k, by simp [smul_smul, hp.ne']⟩
  exact ⟨by rw [← hs.range_eq]; exact isCompact_range hf⟩

section geod
variable {X : Type} [MetricSpace X] [CompactSpace X]

lemma midpoint (h : IsLengthMetric X) (p q : X) : ∃ m : X, dist p m ≤ dist p q / 2 ∧ dist m q ≤ dist p q / 2 := by
  choose m h1 h2 using fun k : ℕ => h p q (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_univ.tendsto_subseq (fun k => Set.mem_univ (m k))
  have hz : Tendsto (fun k => dist p q / 2 + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (dist p q / 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [add_zero] at hz
  exact ⟨a, le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist ha) hz fun k => h1 _,
    le_of_tendsto_of_tendsto' (ha.dist tendsto_const_nhds) hz fun k => h2 _⟩

lemma chain (h : IsLengthMetric X) (k : ℕ) : ∀ p q : X, ∃ c : ℕ → X, c 0 = p ∧ c (2 ^ k) = q ∧
    ∀ i, i < 2 ^ k → dist (c i) (c (i + 1)) ≤ dist p q / 2 ^ k := by
  induction k with
  | zero =>
    intro p q
    refine ⟨fun i => if i = 0 then p else q, by simp, by simp, fun i hi => ?_⟩
    have : i = 0 := by simpa using hi
    subst this; simp
  | succ k ih =>
    intro p q
    obtain ⟨m, h1, h2⟩ := midpoint h p q
    obtain ⟨a, a0, a1, ha⟩ := ih p m
    obtain ⟨b, b0, b1, hb⟩ := ih m q
    have hN : 0 < 2 ^ k := by positivity
    refine ⟨fun i => if i < 2 ^ k then a i else b (i - 2 ^ k), by simp [a0], ?_, fun i hi => ?_⟩
    · have : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
      have h' : ¬ 2 ^ (k + 1) < 2 ^ k := by rw [pow_succ]; omega
      simp only [h', if_false, this, b1]
    · have hpow : dist p q / 2 ^ (k + 1) = dist p q / 2 / 2 ^ k := by rw [pow_succ]; field_simp
      rw [hpow]
      by_cases h3 : i + 1 < 2 ^ k
      · have h4 : i < 2 ^ k := by omega
        simp only [h3, h4, if_true]
        exact (ha i h4).trans (by gcongr)
      · by_cases h4 : i < 2 ^ k
        · have h5 : i + 1 = 2 ^ k := by omega
          simp only [h3, h4, if_true, if_false, h5, Nat.sub_self, b0]
          have := ha i h4
          rw [h5, a1] at this
          simp only [lt_irrefl, if_false]
          exact this.trans (by gcongr)
        · have h5 : i + 1 - 2 ^ k = (i - 2 ^ k) + 1 := by omega
          simp only [h3, h4, if_false, h5]
          exact (hb (i - 2 ^ k) (by rw [pow_succ] at hi; omega)).trans (by gcongr)

lemma chain_eq (h : IsLengthMetric X) (k : ℕ) (p q : X) : ∃ c : ℕ → X, c 0 = p ∧ c (2 ^ k) = q ∧
    ∀ i j, i ≤ j → j ≤ 2 ^ k → dist (c i) (c j) = ((j : ℝ) - i) * (dist p q / 2 ^ k) := by
  obtain ⟨c, c0, c1, hc⟩ := chain h k p q
  have up : ∀ i j, i ≤ j → j ≤ 2 ^ k → dist (c i) (c j) ≤ ((j : ℝ) - i) * (dist p q / 2 ^ k) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; simp
    | succ j hij ih =>
      intro hj
      have := dist_triangle (c i) (c j) (c (j + 1))
      have h1 := ih (by omega)
      have h2 := hc j (by omega)
      push_cast
      nlinarith
  refine ⟨c, c0, c1, fun i j hij hj => le_antisymm (up i j hij hj) ?_⟩
  have h1 := up 0 i (Nat.zero_le _) (hij.trans hj)
  have h2 := up j (2 ^ k) hj le_rfl
  have h3 := dist_triangle4 (c 0) (c i) (c j) (c (2 ^ k))
  rw [c0, c1] at h3
  rw [c0] at h1; rw [c1] at h2
  have h4 : ((2 ^ k : ℕ) : ℝ) * (dist p q / 2 ^ k) = dist p q := by push_cast; field_simp
  simp only [Nat.cast_zero, sub_zero] at h1
  nlinarith

lemma exists_geodesic (h : IsLengthMetric X) (p q : X) : ∃ c : unitInterval → X, c 0 = p ∧ c 1 = q ∧ IsMinGeodesic c := by
  choose c c0 c1 hc using fun k => chain_eq h k p q
  let N : ℕ → unitInterval → ℕ := fun k t => ⌊(t : ℝ) * 2 ^ k⌋₊
  let g : ℕ → unitInterval → X := fun k t => c k (N k t)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hlim : ∀ t, ∃ a, Tendsto (fun k => g k t) U (𝓝 a) := fun t => by
    obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun k => g k t) (by simp)
    exact ⟨a, ha⟩
  choose γ hγ using hlim
  have hNle : ∀ k t, N k t ≤ 2 ^ k := fun k t => by
    have h1 : (t : ℝ) * 2 ^ k ≤ ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) t.2.2
    exact Nat.floor_le_of_le h1
  have hNlim : ∀ t : unitInterval, Tendsto (fun k => (N k t : ℝ) / 2 ^ k) U (𝓝 t) := fun t => by
    refine Tendsto.mono_left ?_ hU
    have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) t.2.1).comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
    exact this
  have key : ∀ s t : unitInterval, dist (γ s) (γ t) = |(s : ℝ) - t| * dist p q := by
    intro s t
    have h1 : Tendsto (fun k => dist (g k s) (g k t)) U (𝓝 (dist (γ s) (γ t))) := (hγ s).dist (hγ t)
    have h2 : Tendsto (fun k => |(N k s : ℝ) / 2 ^ k - (N k t : ℝ) / 2 ^ k| * dist p q) U (𝓝 (|(s : ℝ) - t| * dist p q)) :=
      (((hNlim s).sub (hNlim t)).abs).mul_const _
    refine tendsto_nhds_unique (h1.congr fun k => ?_) h2
    simp only [g]
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    rw [← sub_div, abs_div, abs_of_pos hp, div_mul_eq_mul_div, ← mul_div_assoc']
    rcases le_total (N k s) (N k t) with h3 | h3
    · rw [hc k _ _ h3 (hNle k t), abs_sub_comm, abs_of_nonneg (by simpa using h3)]
    · rw [dist_comm, hc k _ _ h3 (hNle k s), abs_of_nonneg (by simpa using h3)]
  have g0 : γ 0 = p := tendsto_nhds_unique (hγ 0) (by
    refine tendsto_const_nhds.congr fun k => ?_
    simp [g, N, c0])
  have g1 : γ 1 = q := tendsto_nhds_unique (hγ 1) (by
    refine tendsto_const_nhds.congr fun k => ?_
    have : ⌊(2 : ℝ) ^ k⌋₊ = 2 ^ k := by exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ k)
    simp [g, N, this, c1])
  refine ⟨γ, g0, g1, fun s t => ?_⟩
  rw [g0, g1, key]

end geod

lemma no_line {n : ℕ} (v : Punct n) (c : unitInterval → Hopf n) (h0 : c 0 = proj v)
    (h1 : c 1 = proj ⟨-(v : EuclideanSpace ℝ (Fin (n + 1))), neg_ne_zero.2 v.2⟩) : ¬ IsLine c := by
  rintro ⟨s, hs, hcs, p, d, hl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((s 0 : Punct n) : EuclideanSpace ℝ (Fin (n + 1))) = (2 : ℝ) ^ k • (v : EuclideanSpace ℝ (Fin (n + 1))) :=
    Quotient.exact (s := hopfSetoid n) (h0.symm.trans (hcs 0))
  obtain ⟨l, hl'⟩ : ∃ k : ℤ, ((s 1 : Punct n) : EuclideanSpace ℝ (Fin (n + 1))) = (2 : ℝ) ^ k • (-(v : EuclideanSpace ℝ (Fin (n + 1)))) :=
    Quotient.exact (s := hopfSetoid n) (h1.symm.trans (hcs 1))
  set w : EuclideanSpace ℝ (Fin (n + 1)) := (v : EuclideanSpace ℝ (Fin (n + 1))) with hw
  have hw0 : w ≠ 0 := v.2
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have pl : (0 : ℝ) < 2 ^ l := by positivity
  -- every point of the curve is a multiple of w
  obtain ⟨a, ha⟩ := hl 0
  obtain ⟨b, hb⟩ := hl 1
  have e1 : (2 : ℝ) ^ k • w = p + a • d := hk.symm.trans ha
  have e2 : (2 : ℝ) ^ l • (-w) = p + b • d := hl'.symm.trans hb
  have hab : a - b ≠ 0 := by
    intro h
    have : a = b := by linarith
    rw [this, ← e2, smul_neg, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at e1
    rcases e1 with h | h
    · linarith
    · exact hw0 h
  have hd : d = (((2 : ℝ) ^ k + 2 ^ l) / (a - b)) • w := by
    have : (a - b) • d = ((2 : ℝ) ^ k + 2 ^ l) • w := by
      have h3 : (2 : ℝ) ^ k • w - (2 : ℝ) ^ l • (-w) = (p + a • d) - (p + b • d) := by rw [e1, e2]
      rw [smul_neg, sub_neg_eq_add, ← add_smul] at h3
      rw [h3, sub_smul]; abel
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hab, one_smul]
  have hall : ∀ t, ∃ r : ℝ, ((s t : Punct n) : EuclideanSpace ℝ (Fin (n + 1))) = r • w := by
    intro t
    obtain ⟨x, hx⟩ := hl t
    have hp : p = (2 : ℝ) ^ k • w - a • d := by rw [e1]; abel
    refine ⟨2 ^ k - a * (((2 : ℝ) ^ k + 2 ^ l) / (a - b)) + x * (((2 : ℝ) ^ k + 2 ^ l) / (a - b)), ?_⟩
    rw [hx, hp, hd]
    simp only [add_smul, sub_smul, mul_smul]
  -- the scalar product with w changes sign
  let f : unitInterval → ℝ := fun t => inner ℝ w ((s t : Punct n) : EuclideanSpace ℝ (Fin (n + 1)))
  have hf : Continuous f := continuous_const.inner (continuous_subtype_val.comp hs)
  have hw2 : 0 < inner ℝ w w := real_inner_self_pos.2 hw0
  have f0 : 0 ≤ f 0 := by
    simp only [f]; rw [hk, inner_smul_right]; positivity
  have f1 : f 1 ≤ 0 := by
    simp only [f]; rw [hl', smul_neg, inner_neg_right, inner_smul_right]
    have := mul_pos pl hw2
    linarith
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨1, f1⟩ ⟨0, f0⟩
  obtain ⟨r, hr⟩ := hall t
  simp only [f] at ht
  rw [hr, inner_smul_right] at ht
  rcases mul_eq_zero.1 ht with h | h
  · exact (s t).2 (by rw [hr, h, zero_smul])
  · exact hw2.ne' h

section torus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : AddSubgroup E) [DiscreteTopology L]

lemma norm_mk_le' (v : E) (l : E) (hl : l ∈ L) : ‖(QuotientAddGroup.mk v : E ⧸ L)‖ ≤ ‖v - l‖ := by
  have : (QuotientAddGroup.mk v : E ⧸ L) = QuotientAddGroup.mk (v - l) := by
    rw [QuotientAddGroup.eq]
    simpa [sub_eq_add_neg] using L.neg_mem hl
  rw [this]
  exact QuotientAddGroup.norm_mk_le_norm

lemma attained (v : E) : ∃ l ∈ L, ‖(QuotientAddGroup.mk v : E ⧸ L)‖ = ‖v - l‖ := by
  have := FiniteDimensional.proper ℝ E
  have hc : IsClosed (L : Set E) := AddSubgroup.isClosed_of_discrete
  obtain ⟨l, hl, h⟩ := hc.exists_infDist_eq_dist ⟨0, L.zero_mem⟩ v
  exact ⟨l, hl, by rw [QuotientAddGroup.norm_mk, h, dist_eq_norm]⟩

lemma dist_mk (x y : E) : dist (QuotientAddGroup.mk x : E ⧸ L) (QuotientAddGroup.mk y) =
    ‖(QuotientAddGroup.mk (x - y) : E ⧸ L)‖ := by
  rw [dist_eq_norm]; rfl

lemma torus1 (p q : E ⧸ L) : ∃ x v : E, (QuotientAddGroup.mk x : E ⧸ L) = p ∧ (QuotientAddGroup.mk (x + v) : E ⧸ L) = q ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
          dist (QuotientAddGroup.mk (x + s • v) : E ⧸ L) (QuotientAddGroup.mk (x + t • v)) = |s - t| * dist p q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨l, hl, h⟩ := attained L (y - x)
  set v := y - x - l with hv
  have hdist : dist (QuotientAddGroup.mk x : E ⧸ L) (QuotientAddGroup.mk y) = ‖v‖ := by
    rw [dist_comm, dist_mk, h]
  have hy : (QuotientAddGroup.mk (x + v) : E ⧸ L) = QuotientAddGroup.mk y := by
    rw [QuotientAddGroup.eq, hv]
    have : -(x + (y - x - l)) + y = l := by abel
    rwa [this]
  have up : ∀ s t : ℝ, dist (QuotientAddGroup.mk (x + s • v) : E ⧸ L) (QuotientAddGroup.mk (x + t • v)) ≤ |s - t| * ‖v‖ := by
    intro s t
    rw [dist_mk]
    refine QuotientAddGroup.norm_mk_le_norm.trans (le_of_eq ?_)
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have main : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      dist (QuotientAddGroup.mk (x + s • v) : E ⧸ L) (QuotientAddGroup.mk (x + t • v)) = |s - t| * ‖v‖ := by
    intro s t h0 hst h1
    refine le_antisymm (up s t) ?_
    have a := up 0 s
    have b := up t 1
    have c := dist_triangle4 (QuotientAddGroup.mk (x + (0 : ℝ) • v) : E ⧸ L) (QuotientAddGroup.mk (x + s • v))
      (QuotientAddGroup.mk (x + t • v)) (QuotientAddGroup.mk (x + (1 : ℝ) • v))
    have e : dist (QuotientAddGroup.mk (x + (0 : ℝ) • v) : E ⧸ L) (QuotientAddGroup.mk (x + (1 : ℝ) • v)) = ‖v‖ := by
      rw [zero_smul, add_zero, one_smul, hy, hdist]
    rw [e] at c
    rw [abs_of_nonpos (by linarith)] at a b ⊢
    nlinarith
  refine ⟨x, v, rfl, hy, fun s t h0 h1 h2 h3 => ?_⟩
  rw [hdist]
  rcases le_total s t with h | h
  · exact main s t h0 h h3
  · rw [dist_comm, abs_sub_comm]; exact main t s h2 h h1

lemma torus2 : ∃ r : ℝ, 0 < r ∧ ∀ x y : E, ‖x - y‖ ≤ r →
        dist (QuotientAddGroup.mk x : E ⧸ L) (QuotientAddGroup.mk y) = ‖x - y‖ := by
  obtain ⟨U, hU, hU2⟩ : ∃ U : Set E, IsOpen U ∧ (Subtype.val : L → E) ⁻¹' U = {0} :=
    isOpen_induced_iff.1 (isOpen_discrete ({0} : Set L))
  have h0 : (0 : E) ∈ U := by
    have : (0 : L) ∈ (Subtype.val : L → E) ⁻¹' U := by rw [hU2]; rfl
    exact this
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hmin : ∀ l ∈ L, l ≠ 0 → r ≤ ‖l‖ := by
    intro l hl hne
    by_contra hlt
    push Not at hlt
    have h1 : (⟨l, hl⟩ : L) ∈ (Subtype.val : L → E) ⁻¹' U := hr (by simpa using hlt)
    rw [hU2] at h1
    exact hne (congrArg Subtype.val h1)
  refine ⟨r / 2, by positivity, fun x y hxy => ?_⟩
  rw [dist_mk]
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm ?_
  obtain ⟨l, hl, h⟩ := attained L (x - y)
  rw [h]
  by_cases hl0 : l = 0
  · simp [hl0]
  · have h1 := hmin l hl hl0
    have h2 := norm_sub_norm_le l (x - y)
    rw [norm_sub_rev l (x - y)] at h2
    linarith

end torus

end OMA.P_mo_395288

open OMA.P_mo_395288 OMA.S_mo_395288

theorem OMA.solution : type_of% @OMA.S_mo_395288.main := by
  refine ⟨fun n => ⟨compact_hopf n, ?_⟩, fun E _ _ _ L _ => ⟨torus1 L, torus2 L⟩⟩
  rintro ⟨d, hd, hlen, hgeo⟩
  have hcomp : @CompactSpace (Hopf n) d.toUniformSpace.toTopologicalSpace := by
    rw [hd]; exact compact_hopf n
  let v : Punct n := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨c, c0, c1, hc⟩ := @exists_geodesic (Hopf n) d hcomp hlen (proj v)
    (proj ⟨-(v : EuclideanSpace ℝ (Fin (n + 1))), neg_ne_zero.2 v.2⟩)
  exact no_line v c c0 c1 (hgeo c hc)
