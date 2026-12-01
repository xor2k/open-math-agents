import OMAStatements.S_mo_271482

open Set Function Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace AlmostLipschitzGraph

private abbrev Digits := ℕ → Fin 2

private def verticalIndex (n : ℕ) : ℕ := n + n.sqrt

private def spareIndex (n : ℕ) : ℕ := (n + 1)^2 + n

private theorem verticalIndex_injective : Injective verticalIndex :=
  (show StrictMono verticalIndex from fun _ _ h ↦
    Nat.add_lt_add_of_lt_of_le h (Nat.sqrt_le_sqrt h.le)).injective

private theorem spareIndex_injective : Injective spareIndex :=
  (show StrictMono spareIndex from fun m n h ↦ by
    unfold spareIndex
    gcongr).injective

private theorem verticalIndex_ne_spareIndex (m n : ℕ) : verticalIndex m ≠ spareIndex n := by
  unfold verticalIndex spareIndex
  rcases lt_or_ge m ((n + 1)^2) with h | h
  · have hs : m.sqrt < n + 1 := Nat.sqrt_lt'.2 h
    omega
  · have hs : n + 1 ≤ m.sqrt := Nat.le_sqrt'.2 h
    omega

private theorem exists_interleaved (a b : Digits) :
    ∃ c : Digits, (∀ n, c (spareIndex n) = a n) ∧ (∀ n, c (verticalIndex n) = b n) := by
  classical
  let c : Digits := fun k ↦
    if h : ∃ n, verticalIndex n = k then b h.choose
    else if h : ∃ n, spareIndex n = k then a h.choose else 0
  refine ⟨c, ?_, ?_⟩
  · intro n
    have hn : ¬ ∃ m, verticalIndex m = spareIndex n :=
      fun ⟨m, hm⟩ ↦ verticalIndex_ne_spareIndex m n hm
    simp only [c, dif_neg hn]
    let h : ∃ m, spareIndex m = spareIndex n := ⟨n, rfl⟩
    rw [dif_pos h, spareIndex_injective h.choose_spec]
  · intro n
    let h : ∃ m, verticalIndex m = verticalIndex n := ⟨n, rfl⟩
    simp only [c, dif_pos h, verticalIndex_injective h.choose_spec]

/- The tail weights telescope, leaving a positive gap at the first differing digit. -/
private noncomputable def scale (n : ℕ) : ℝ := (1 / 2 : ℝ)^n / (n + 1)

private noncomputable def weight (n : ℕ) : ℝ := scale n - scale (n + 1)

private noncomputable def gap (n : ℕ) : ℝ := (1 / 2 : ℝ)^n / ((n + 1) * (n + 2))

private theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

private theorem weight_sub_scale (n : ℕ) : weight n - scale (n + 1) = gap n := by
  unfold weight scale gap
  push_cast
  rw [pow_succ]
  ring_nf
  field_simp
  ring

private theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity

private theorem weight_bounds (n : ℕ) : 0 ≤ weight n ∧ weight n ≤ (1 / 2 : ℝ)^n := by
  have := weight_sub_scale n
  have := gap_pos n
  have := scale_nonneg (n + 1)
  refine ⟨by linarith, ?_⟩
  calc
    weight n ≤ scale n := sub_le_self _ (scale_nonneg _)
    _ ≤ _ := div_le_self (by positivity) (by norm_cast; omega)

private theorem gap_antitone : Antitone gap := by
  apply antitone_nat_of_succ_le
  intro n
  unfold gap
  push_cast
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  · rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  · gcongr <;> linarith

private theorem summable_weight : Summable weight :=
  Summable.of_nonneg_of_le (fun n ↦ (weight_bounds n).1) (fun n ↦ (weight_bounds n).2)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem tsum_weight_tail (k : ℕ) : (∑' n, weight (n + k)) = scale k := by
  have hs : Summable (fun n ↦ weight (n + k)) := (summable_nat_add_iff k).2 summable_weight
  have hscale : Tendsto (fun n : ℕ ↦ scale (n + k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ scale_nonneg (n + k))
      (g := fun n : ℕ ↦ (1 / 2 : ℝ)^(n + k))
    · intro n
      exact div_le_self (by positivity) (by norm_cast; omega)
    · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat k)
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  convert tendsto_const_nhds.sub hscale using 1
  · ext n
    simpa [weight, Nat.add_right_comm] using
      (Finset.sum_range_sub' (fun i ↦ scale (i + k)) n)
  · simp

private theorem digit_bounds (b : Fin 2) : 0 ≤ (b : ℝ) ∧ (b : ℝ) ≤ 1 :=
  ⟨by positivity, by exact_mod_cast (show b.val ≤ 1 by omega)⟩

private noncomputable def horizontal (b : Digits) : ℝ := ∑' n, (b n : ℝ) * weight n

private theorem digitWeight_bounds (b : Digits) (n : ℕ) :
    0 ≤ (b n : ℝ) * weight n ∧ (b n : ℝ) * weight n ≤ weight n :=
  ⟨mul_nonneg (digit_bounds _).1 (weight_bounds _).1,
    mul_le_of_le_one_left (weight_bounds _).1 (digit_bounds _).2⟩

private theorem summable_digitWeight (b : Digits) : Summable (fun n ↦ (b n : ℝ) * weight n) :=
  Summable.of_nonneg_of_le (fun n ↦ (digitWeight_bounds b n).1)
    (fun n ↦ (digitWeight_bounds b n).2) summable_weight

private theorem continuous_horizontal : Continuous horizontal := by
  refine continuous_tsum (f := fun n (b : Digits) ↦ (b n : ℝ) * weight n)
    (u := weight) (fun n ↦ ?_) summable_weight (fun n b ↦ ?_)
  · have hc : Continuous (fun d : Fin 2 ↦ (d : ℝ)) := continuous_of_discreteTopology
    exact (hc.comp (continuous_apply n)).mul continuous_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (digitWeight_bounds b n).1]
    exact (digitWeight_bounds b n).2

private theorem horizontal_prefix (b : Digits) (k : ℕ) :
    horizontal b = (∑ n ∈ Finset.range k, (b n : ℝ) * weight n) +
      (b k : ℝ) * weight k + (∑' n, (b (n + (k + 1)) : ℝ) * weight (n + (k + 1))) := by
  rw [horizontal, ← (summable_digitWeight b).sum_add_tsum_nat_add (k + 1),
    Finset.sum_range_succ]

private theorem horizontal_tail_bounds (b : Digits) (k : ℕ) :
    0 ≤ (∑' n, (b (n + k) : ℝ) * weight (n + k)) ∧
      (∑' n, (b (n + k) : ℝ) * weight (n + k)) ≤ scale k := by
  refine ⟨tsum_nonneg (fun n ↦ (digitWeight_bounds b _).1), ?_⟩
  rw [← tsum_weight_tail k]
  exact ((summable_nat_add_iff k).2 (summable_digitWeight b)).tsum_mono
    ((summable_nat_add_iff k).2 summable_weight) (fun n ↦ (digitWeight_bounds b _).2)

private theorem first_digit_gap {a b : Digits} {k : ℕ}
    (h : ∀ i < k, a i = b i) (ha : a k = 0) (hb : b k = 1) :
    gap k ≤ dist (horizontal a) (horizontal b) := by
  have hp : (∑ i ∈ Finset.range k, (a i : ℝ) * weight i) =
      ∑ i ∈ Finset.range k, (b i : ℝ) * weight i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]
  have ht := (horizontal_tail_bounds a (k + 1)).2
  have hu := (horizontal_tail_bounds b (k + 1)).1
  have hg := weight_sub_scale k
  rw [Real.dist_eq, abs_sub_comm, horizontal_prefix a k, horizontal_prefix b k, hp, ha, hb]
  norm_num
  exact (by linarith : gap k ≤ _ - _).trans (le_abs_self _)

private theorem digit_gap {a b : Digits} {j : ℕ} (h : a j ≠ b j) :
    gap j ≤ dist (horizontal a) (horizontal b) := by
  classical
  have hex : ∃ i, a i ≠ b i := ⟨j, h⟩
  let k := Nat.find hex
  have hk : a k ≠ b k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex h
  have hp : ∀ i < k, a i = b i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have binary (d : Fin 2) : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  apply (gap_antitone hkj).trans
  rcases binary (a k) with ha | ha <;> rcases binary (b k) with hb | hb
  · exact (hk (ha.trans hb.symm)).elim
  · exact first_digit_gap hp ha hb
  · rw [dist_comm]
    exact first_digit_gap (fun i hi ↦ (hp i hi).symm) hb ha
  · exact (hk (ha.trans hb.symm)).elim

private theorem horizontal_injective : Injective horizontal := by
  intro a b hab
  funext j
  by_contra h
  have hd := digit_gap h
  rw [hab, dist_self] at hd
  exact (gap_pos j).not_ge hd

/- The distance to the zero-digit set gives a bounded Lipschitz extension of each digit. -/
private def zeroDigitSet (j : ℕ) : Set ℝ := horizontal '' {b : Digits | b j = 0}

private theorem zeroDigitSet_nonempty (j : ℕ) : (zeroDigitSet j).Nonempty :=
  ⟨horizontal (fun _ ↦ 0), ⟨fun _ ↦ 0, rfl, rfl⟩⟩

private noncomputable def digitExtension (j : ℕ) (x : ℝ) : ℝ :=
  min ((gap j)⁻¹ * Metric.infDist x (zeroDigitSet j)) 1

private theorem digitExtension_bounds (j : ℕ) (x : ℝ) :
    0 ≤ digitExtension j x ∧ digitExtension j x ≤ 1 := by
  unfold digitExtension
  exact ⟨le_min (mul_nonneg (inv_nonneg.mpr (gap_pos j).le) Metric.infDist_nonneg)
    zero_le_one, min_le_right _ _⟩

private theorem digitExtension_horizontal (j : ℕ) (b : Digits) :
    digitExtension j (horizontal b) = (b j : ℝ) := by
  unfold digitExtension
  by_cases hb : b j = 0
  · have hmem : horizontal b ∈ zeroDigitSet j := ⟨b, hb, rfl⟩
    rw [Metric.infDist_zero_of_mem hmem, hb]
    norm_num
  have hb' : b j = 1 := by
    have := (b j).isLt
    apply Fin.ext
    have hn : (b j).val ≠ 0 := fun h ↦ hb (Fin.ext h)
    simp
    omega
  have hd : gap j ≤ Metric.infDist (horizontal b) (zeroDigitSet j) := by
    refine (Metric.le_infDist (zeroDigitSet_nonempty j)).2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact digit_gap (fun h ↦ hb (h.trans ha))
  have hone : 1 ≤ (gap j)⁻¹ * Metric.infDist (horizontal b) (zeroDigitSet j) := calc
    1 = (gap j)⁻¹ * gap j := (inv_mul_cancel₀ (gap_pos j).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (gap_pos j).le)
  rw [min_eq_right hone, hb']
  norm_num

private theorem digitExtension_lipschitz (j : ℕ) :
    LipschitzWith ⟨(gap j)⁻¹, inv_nonneg.mpr (gap_pos j).le⟩ (digitExtension j) := by
  have h : LipschitzWith ⟨(gap j)⁻¹, inv_nonneg.mpr (gap_pos j).le⟩
      (fun x ↦ (gap j)⁻¹ * Metric.infDist x (zeroDigitSet j)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((gap j)⁻¹ * Metric.infDist x (zeroDigitSet j))
      ((gap j)⁻¹ * Metric.infDist y (zeroDigitSet j)) ≤ (gap j)⁻¹ * dist x y
    simpa only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (gap_pos j).le),
      NNReal.coe_one, one_mul] using
      mul_le_mul_of_nonneg_left ((Metric.lipschitz_infDist_pt (zeroDigitSet j)).dist_le_mul x y)
        (inv_nonneg.mpr (gap_pos j).le)
  unfold digitExtension
  exact h.min_const 1

private theorem digitExtension_holder_bound (j : ℕ) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (x y : ℝ) :
    |digitExtension j x - digitExtension j y| ≤ ((gap j)⁻¹)^α * (dist x y)^α := by
  rw [← Real.mul_rpow (inv_nonneg.mpr (gap_pos j).le) dist_nonneg]
  have hl := (digitExtension_lipschitz j).dist_le_mul x y
  rw [Real.dist_eq] at hl
  change _ ≤ (gap j)⁻¹ * dist x y at hl
  by_cases hd : (gap j)⁻¹ * dist x y ≤ 1
  · exact hl.trans (Real.self_le_rpow_of_le_one
      (mul_nonneg (inv_nonneg.mpr (gap_pos j).le) dist_nonneg) hd hα')
  · have hb := abs_sub_le_of_le_of_le (digitExtension_bounds j x).1
      (digitExtension_bounds j x).2 (digitExtension_bounds j y).1 (digitExtension_bounds j y).2
    exact (show _ ≤ (1 : ℝ) by simpa using hb).trans (Real.one_le_rpow (le_of_not_ge hd) hα)

private noncomputable def binaryWeight (n : ℕ) : ℝ := (1 / 2 : ℝ)^n / 2

private theorem summable_binaryWeight : Summable binaryWeight :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).div_const 2

private noncomputable def witness (x : ℝ) : ℝ :=
  ∑' n, binaryWeight n * digitExtension (verticalIndex n) x

private theorem summable_witness_terms (x : ℝ) :
    Summable (fun n ↦ binaryWeight n * digitExtension (verticalIndex n) x) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by unfold binaryWeight; positivity) (digitExtension_bounds _ _).1)
    (fun n ↦ mul_le_of_le_one_right (by unfold binaryWeight; positivity)
      (digitExtension_bounds _ _).2) summable_binaryWeight

private theorem witness_horizontal (b : Digits) :
    witness (horizontal b) = Real.ofDigits (fun n ↦ b (verticalIndex n)) := by
  unfold witness Real.ofDigits
  congr 1
  funext n
  rw [digitExtension_horizontal]
  simp only [Real.ofDigitsTerm, binaryWeight, pow_succ, mul_inv, ← inv_pow]
  norm_num
  ring

private theorem gap_inv (j : ℕ) :
    (gap j)⁻¹ = (2 : ℝ)^j * (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  unfold gap
  rw [inv_div, div_eq_mul_inv, ← inv_pow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, mul_comm]

/- The excess of the vertical digit index over its rank is at most square-root growth. -/
private theorem summable_holder_constants {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    Summable (fun n ↦ binaryWeight n * ((gap (verticalIndex n))⁻¹)^α) := by
  let δ : ℝ := (1 - α) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let B : ℝ := (4 * δ)⁻¹
  let r : ℝ := (2 : ℝ) ^ (α + δ - 1)
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp [δ]; linarith)
  have hg := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1)
  have hg' : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)^2 * r^n) := by
    apply (((summable_nat_add_iff 1).2 hg).div_const r).congr
    intro n
    change ((↑(n + 1) : ℝ)^2 * r^(n + 1)) / r = _
    rw [Nat.cast_add, Nat.cast_one, pow_succ r, ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne']
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (hg'.mul_left (2 * (2 : ℝ)^B))
  · unfold binaryWeight
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr (gap_pos _).le) _)
  let j := verticalIndex n
  have hj : (j : ℝ) ≤ 2 * n := by
    have h := Nat.sqrt_le_self n
    dsimp [j, verticalIndex]
    push_cast
    exact_mod_cast (show n + n.sqrt ≤ 2 * n by omega)
  have hsquare : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hsqrt : (n.sqrt : ℝ) ≤ δ * n + B := by
    have hsq := mul_nonneg hδ.le (sq_nonneg ((n.sqrt : ℝ) - (2 * δ)⁻¹))
    have hiden : δ * (2 * δ)⁻¹ = 1 / 2 := by field_simp
    have hiden' : δ * ((2 * δ)⁻¹)^2 = B := by dsimp [B]; field_simp; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hsquare hδ.le,
      congrArg (fun x : ℝ ↦ x * (n.sqrt : ℝ)) hiden]
  have hexp : (j : ℝ) * α ≤ (α + δ) * n + B := by
    dsimp [j, verticalIndex]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hα'.le (Nat.cast_nonneg (α := ℝ) n.sqrt)]
  let P : ℝ := ((j : ℝ) + 1) * ((j : ℝ) + 2)
  have hP : 1 ≤ P := by dsimp [P]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hP' : P ≤ 4 * ((n : ℝ) + 1)^2 := by
    calc
      P ≤ (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1)) := by
        dsimp [P]
        gcongr <;> linarith
      _ = _ := by ring
  change binaryWeight n * ((gap j)⁻¹)^α ≤ _
  rw [gap_inv, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num)]
  change binaryWeight n * ((2 : ℝ)^((j : ℝ) * α) * P^α) ≤ _
  have hpow : (2 : ℝ)^((j : ℝ) * α) ≤ (2 : ℝ)^((α + δ) * (n : ℝ) + B) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  calc
    _ ≤ binaryWeight n * ((2 : ℝ)^((α + δ) * (n : ℝ) + B) * (4 * ((n : ℝ) + 1)^2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hpow ((Real.rpow_le_self_of_one_le hP hα'.le).trans hP')
          (Real.rpow_nonneg (zero_le_one.trans hP) _) (by positivity))
        (by unfold binaryWeight; positivity)
    _ = _ := by
      have hbase : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        rw [← inv_pow, one_div]
      have hratio : r ^ n = (2 : ℝ) ^ ((α + δ - 1) * (n : ℝ)) :=
        (Real.rpow_mul_natCast (by norm_num) _ _).symm
      have hcombine : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ)^((α + δ) * (n : ℝ) + B) =
          (2 : ℝ)^B * (2 : ℝ)^((α + δ - 1) * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        ring
      rw [binaryWeight, hbase, hratio]
      calc
        _ = ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ)^((α + δ) * (n : ℝ) + B)) *
            (2 * ((n : ℝ) + 1)^2) := by ring
        _ = _ := by rw [hcombine]; ring

private theorem witness_holder (α : ℝ≥0) (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ≥0, HolderWith C α witness := by
  have ha : 0 < (α : ℝ) := hα
  have hb : (α : ℝ) < 1 := by exact_mod_cast hα'
  let c : ℕ → ℝ := fun n ↦ binaryWeight n * ((gap (verticalIndex n))⁻¹)^(α : ℝ)
  have hc : Summable c := summable_holder_constants ha hb
  have hc0 : 0 ≤ ∑' n, c n := by
    apply tsum_nonneg
    intro n
    dsimp [c, binaryWeight]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr (gap_pos _).le) _)
  let C : ℝ≥0 := ⟨∑' n, c n, hc0⟩
  refine ⟨C, ?_⟩
  intro x y
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow,
    ← dist_nndist, ← dist_nndist]
  change dist (witness x) (witness y) ≤ (∑' n, c n) * dist x y ^ (α : ℝ)
  rw [Real.dist_eq (witness x)]
  unfold witness
  rw [← (summable_witness_terms x).tsum_sub (summable_witness_terms y)]
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hc.hasSum.mul_right (dist x y ^ (α : ℝ))) (fun n ↦ ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold binaryWeight; positivity)]
  simpa only [c, mul_assoc] using
    mul_le_mul_of_nonneg_left (digitExtension_holder_bound (verticalIndex n) ha.le hb.le x y)
      (by unfold binaryWeight; positivity : 0 ≤ binaryWeight n)

private theorem digits_uncountable : Uncountable Digits := by
  classical
  refine uncountable_iff_forall_not_surjective.mpr (fun f hf ↦ ?_)
  let b : Digits := fun n ↦ if f n n = 0 then 1 else 0
  obtain ⟨n, hn⟩ := hf b
  have he := congrFun hn n
  by_cases h : f n n = 0
  · simp [b, h] at he
  · simp [b, h] at he

private noncomputable def graphPoint (b : Digits) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![horizontal b, Real.ofDigits (fun n ↦ b (verticalIndex n))]

private theorem continuous_graphPoint : Continuous graphPoint := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_horizontal
  · exact Real.continuous_ofDigits.comp
      (continuous_pi fun n ↦ continuous_apply (verticalIndex n))

/- Fixing the spare digits gives compact slices, each projecting onto the unit interval. -/
private def slice (a : Digits) : Set (EuclideanSpace ℝ (Fin 2)) :=
  graphPoint '' {b : Digits | ∀ n, b (spareIndex n) = a n}

private theorem slice_compact (a : Digits) : IsCompact (slice a) := by
  apply IsCompact.image _ continuous_graphPoint
  have h : {b : Digits | ∀ n, b (spareIndex n) = a n} =
      ⋂ n, (fun b : Digits ↦ b (spareIndex n)) ⁻¹' {a n} := by
    ext b
    simp
  rw [h]
  exact (isClosed_iInter fun n ↦ isClosed_singleton.preimage (continuous_apply _)).isCompact

private theorem slice_subset_graph (a : Digits) : slice a ⊆ OMA.S_mo_271482.graph witness := by
  rintro p ⟨b, _, rfl⟩
  exact (witness_horizontal b).symm

private theorem slice_disjoint : Pairwise (Disjoint on slice) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  rintro p ⟨c, hc, rfl⟩ ⟨d, hd, he⟩
  have hcd : d = c :=
    horizontal_injective (congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) he)
  subst d
  exact hab (funext fun n ↦ (hc n).symm.trans (hd n))

private theorem slice_measure_pos (a : Digits) :
    0 < (μH[1]).restrict (OMA.S_mo_271482.graph witness) (slice a) := by
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 1
  have hp : LipschitzWith 1 proj :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [proj] using PiLp.dist_apply_le x y 1
  have hproj : Icc (0 : ℝ) 1 ⊆ proj '' slice a := by
    intro y hy
    obtain ⟨b, _, hb⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) hy
    obtain ⟨c, hc, hc'⟩ := exists_interleaved a b
    refine ⟨graphPoint c, ⟨c, hc, rfl⟩, ?_⟩
    change Real.ofDigits (fun n ↦ c (verticalIndex n)) = y
    rwa [funext hc']
  have hl := hp.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (slice a)
  have hvol : 0 < (μH[1] : Measure ℝ) (Icc 0 1) := by
    rw [hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  rw [Measure.restrict_apply (slice_compact a).measurableSet,
    inter_eq_left.mpr (slice_subset_graph a)]
  exact hvol.trans_le ((measure_mono hproj).trans (by simpa using hl))

private theorem witness_not_sigmaFinite :
    ¬ SigmaFinite ((μH[1]).restrict (OMA.S_mo_271482.graph witness)) := by
  intro h
  let : Uncountable Digits := digits_uncountable
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := (μH[1]).restrict (OMA.S_mo_271482.graph witness))
    (fun a ↦ (slice_compact a).measurableSet) slice_disjoint
  have hu : {a : Digits |
      0 < (μH[1]).restrict (OMA.S_mo_271482.graph witness) (slice a)} = univ :=
    eq_univ_of_forall slice_measure_pos
  exact not_countable_univ (hu ▸ hc)

end AlmostLipschitzGraph

theorem OMA.solution : type_of% @OMA.S_mo_271482.main := by
  exact ⟨AlmostLipschitzGraph.witness, AlmostLipschitzGraph.witness_holder,
    AlmostLipschitzGraph.witness_not_sigmaFinite⟩
