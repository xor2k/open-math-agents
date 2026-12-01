import OMAStatements.S_mo_426874

open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_426874

private def unit : Set ℝ := Set.Icc 0 1

private def shortInterval (r : ℝ) (x : unit) : Set ℝ :=
  Set.Icc (max 0 ((x : ℝ) - r)) (min 1 ((x : ℝ) + r))

private lemma shortInterval_subset (r : ℝ) (x : unit) :
    shortInterval r x ⊆ unit := fun _ hy =>
  ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩

private lemma shortInterval_length_pos {r : ℝ} (hr : 0 < r) (x : unit) :
    0 < min 1 ((x : ℝ) + r) - max 0 ((x : ℝ) - r) := by
  have hx : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 := x.property
  exact sub_pos.mpr (lt_min (max_lt (by norm_num) (by linarith))
    (max_lt (by linarith) (by linarith)))

private lemma shortInterval_close {δ : ℝ} (hδ : 0 < δ) (x : unit) {y z : ℝ}
    (hy : y ∈ shortInterval (δ / 3) x) (hz : z ∈ shortInterval (δ / 3) x) :
    |y - z| < δ := by
  have lower {w : ℝ} (hw : w ∈ shortInterval (δ / 3) x) : (x : ℝ) - δ / 3 ≤ w :=
    (le_max_right _ _).trans hw.1
  have upper {w : ℝ} (hw : w ∈ shortInterval (δ / 3) x) : w ≤ (x : ℝ) + δ / 3 :=
    hw.2.trans (min_le_right _ _)
  exact abs_lt.mpr ⟨by linarith [lower hy, upper hz], by linarith [upper hy, lower hz]⟩

private lemma shortInterval_cover {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset unit, ∀ y ∈ unit, ∃ x : t, y ∈ shortInterval r x.1 := by
  classical
  let U (x : unit) := Metric.ball (x : ℝ) r
  have compactUnit : IsCompact unit := isCompact_Icc
  obtain ⟨t, ht⟩ := compactUnit.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self hr⟩)
  refine ⟨t, fun y hy => ?_⟩
  obtain ⟨x, hxt, hball⟩ := Set.mem_iUnion₂.mp (ht hy)
  change y ∈ Metric.ball (x : ℝ) r at hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  exact ⟨⟨x, hxt⟩, max_le hy.1 (by linarith [hball.1]),
    le_min hy.2 (by linarith [hball.2])⟩

/-- Adding unit-length sides leaves box volume unchanged.
adapted from `volume_cell` in proofs/mo-130446.lean -/
private lemma volume_box {A : Type} [Fintype A] (lo hi : A → ℝ)
    (h : ∀ i, lo i ≤ hi i) (n : ℕ) :
    volume (Set.univ.pi (Sum.elim (fun i => Set.Icc (lo i) (hi i))
      (fun _ : Fin n => unit))) = ENNReal.ofReal (∏ i, (hi i - lo i)) := by
  rw [volume_pi_pi, Fintype.prod_sum_type,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (h i))]
  simp [unit, Real.volume_Icc]

private lemma one_le_kernel {I : Type} [Fintype I] [DecidableEq I] {b δ ε : ℝ}
    (hb : 0 ≤ b) (hε : 0 < ε) (hδ : 0 < δ) (a : I → ℝ) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal
      (∏ i : I, ∏ j ∈ Finset.univ.filter (· ≠ i),
        (δ / min (max ε |a i - a j|) δ) ^ b) := by
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Finset.one_le_prod
  intro i _
  apply Finset.one_le_prod
  intro j _
  have hpos : 0 < min (max ε |a i - a j|) δ :=
    lt_min (hε.trans_le (le_max_left _ _)) hδ
  exact Real.one_le_rpow ((one_le_div₀ hpos).mpr (min_le_right _ _)) hb

end OMA.S_mo_426874

open OMA.S_mo_426874 in
theorem OMA.solution : type_of% @OMA.S_mo_426874.main := by
  classical
  intro b hb _
  rintro ⟨C, k, hC, hk, hbound⟩
  have hC2 : 0 < C + 2 := by linarith
  let δ : ℝ := (C + 2) ^ (-(k⁻¹))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hC2 _
  have hδone : δ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr (inv_pos.mpr hk))
  have hδk : δ ^ k = (C + 2)⁻¹ := by
    dsimp [δ]
    rw [← Real.rpow_mul hC2.le, neg_mul, inv_mul_cancel₀ hk.ne', Real.rpow_neg_one]
  have hq : C * δ ^ k < 1 := by
    rw [hδk, ← div_eq_mul_inv]
    exact (div_lt_one hC2).mpr (by linarith)
  have hr : 0 < δ / 3 := by positivity
  obtain ⟨centers, hcover⟩ := shortInterval_cover hr
  -- Two coordinates in each short interval provide neighbors for all coordinates.
  let A := (↑centers : Type) × Bool
  let lo (i : A) : ℝ := max 0 ((i.1.1.1 : ℝ) - δ / 3)
  let hi (i : A) : ℝ := min 1 ((i.1.1.1 : ℝ) + δ / 3)
  have hlength (i : A) : 0 < hi i - lo i := shortInterval_length_pos hr i.1.1
  let v := ∏ i : A, (hi i - lo i)
  have hv : 0 < v := Finset.prod_pos (fun i _ => hlength i)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hv hq
  let I := A ⊕ Fin n
  let B : Set (I → ℝ) := Set.univ.pi
    (Sum.elim (fun i => Set.Icc (lo i) (hi i)) (fun _ => unit))
  let S : Set (I → ℝ) := {a | (∀ i, a i ∈ unit) ∧
    ∀ i, ∃ j, j ≠ i ∧ |a i - a j| < δ}
  have hanchor {a : I → ℝ} (ha : a ∈ B) (i : A) :
      a (Sum.inl i) ∈ shortInterval (δ / 3) i.1.1 :=
    Set.mem_pi.mp ha (Sum.inl i) (Set.mem_univ _)
  have hsub : B ⊆ S := by
    intro a ha
    have hunit (i : I) : a i ∈ unit := by
      cases i with
      | inl i => exact shortInterval_subset _ _ (hanchor ha i)
      | inr i => exact Set.mem_pi.mp ha (Sum.inr i) (Set.mem_univ _)
    refine ⟨hunit, fun i => ?_⟩
    cases i with
    | inl i =>
      refine ⟨Sum.inl (i.1, !i.2), ?_, ?_⟩
      · intro he
        exact Bool.not_ne_self i.2 (congrArg Prod.snd (Sum.inl_injective he))
      · exact shortInterval_close hδ i.1.1 (hanchor ha i) (hanchor ha (i.1, !i.2))
    | inr i =>
      obtain ⟨x, hx⟩ := hcover (a (Sum.inr i)) (hunit _)
      exact ⟨Sum.inl (x, false), Sum.inl_ne_inr,
        shortInterval_close hδ x.1 hx (hanchor ha (x, false))⟩
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : ε < δ := by dsimp [ε]; linarith
  let f (a : I → ℝ) := ENNReal.ofReal
    (∏ i : I, ∏ j ∈ Finset.univ.filter (· ≠ i),
      (δ / min (max ε |a i - a j|) δ) ^ b)
  have hlow : ENNReal.ofReal v ≤ ∫⁻ a in S, f a := calc
    _ = volume B := (volume_box lo hi (fun i => (sub_pos.mp (hlength i)).le) n).symm
    _ = ∫⁻ _ : I → ℝ in B, (1 : ℝ≥0∞) := by rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ _ : I → ℝ in S, (1 : ℝ≥0∞) := lintegral_mono_set hsub
    _ ≤ _ := lintegral_mono (one_le_kernel hb.le hε hδ)
  have hsmall : C ^ Fintype.card I * δ ^ (k * (Fintype.card I : ℝ)) < v := by
    rw [Real.rpow_mul hδ.le, Real.rpow_natCast, ← mul_pow]
    have hcard : Fintype.card I = Fintype.card A + n := by
      change Fintype.card (A ⊕ Fin n) = _
      rw [Fintype.card_sum, Fintype.card_fin]
    rw [hcard, pow_add]
    have hq0 : 0 ≤ C * δ ^ k := by positivity
    exact (mul_le_of_le_one_left (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq.le)).trans_lt hn
  exact (not_lt_of_ge (hlow.trans (hbound I δ ε hε hεδ hδone)))
    ((ENNReal.ofReal_lt_ofReal_iff hv).2 hsmall)
