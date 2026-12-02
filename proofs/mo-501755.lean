import OMAStatements.S_mo_501755

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.Mo501755

open S_mo_501755

private theorem covers_mono {x a c : ℝ} (hx : covers x a) (hac : a ≤ c) :
    covers x c := by
  intro b hb n hn w hw
  obtain ⟨j, hj, hword⟩ := hx b hb n hn w hw
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  exact ⟨j, hj.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hb'
    (mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg n)))), hword⟩

/-- In base two, four distinct words of length two require at least four starting positions. -/
private theorem one_le_rate {x a : ℝ} (hx : covers x a) : 1 ≤ a := by
  by_contra! ha
  have hpower : (2 : ℝ) ^ (a * 2) ≤ 4 := calc
    _ ≤ (2 : ℝ) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ = _ := by rw [Real.rpow_natCast]; norm_num
  have hfloor : ⌊(2 : ℝ) ^ (a * 2)⌋₊ ≤ 4 := by
    simpa using Nat.floor_mono hpower
  have hwords : ∀ w : Fin 4, ∃ j : ℕ, j + 2 ≤ 4 ∧ block 2 2 j x = w.val := by
    intro w
    obtain ⟨j, hj, hw⟩ := hx 2 (by decide) 2 (by decide) w.val w.isLt
    exact ⟨j, (show j + 2 ≤ ⌊(2 : ℝ) ^ (a * 2)⌋₊ by simpa using hj).trans hfloor, hw⟩
  choose j hj hw using hwords
  let f (w : Fin 4) : Fin 3 := ⟨j w, by have := hj w; omega⟩
  have hf : Function.Injective f := by
    intro u v huv
    have he : j u = j v := congrArg Fin.val huv
    apply Fin.ext
    rw [← hw u, ← hw v, he]
  have h := Fintype.card_le_of_injective f hf
  simp at h

private noncomputable def digitPrefix (q t : ℕ) (x : ℝ) : ℕ :=
  ⌊(q : ℝ) ^ t * Int.fract x⌋₊

/-- adapted from `WallBridge.digitPrefix_succ` in proofs/AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H1.lean. -/
private theorem prefix_succ_div {q : ℕ} (hq : 0 < q) (t : ℕ) (x : ℝ) :
    digitPrefix q (t + 1) x / q = digitPrefix q t x := by
  unfold digitPrefix
  rw [← Nat.floor_div_natCast]
  congr 1
  rw [pow_succ]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

private def cell (q t p : ℕ) : Set ℝ :=
  Ico ((p : ℝ) / (q : ℝ) ^ t) (((p : ℝ) + 1) / (q : ℝ) ^ t)

/-- adapted from `WallBridge.digitPrefix_eq_iff` in proofs/AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H1.lean. -/
private theorem mem_cell_of_prefix {q : ℕ} (hq : 0 < q) {t : ℕ} {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : x ∈ cell q t (digitPrefix q t x) := by
  have hq' : (0 : ℝ) < (q : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hq) _
  have hfr : Int.fract x = x := Int.fract_eq_self.2 hx
  rw [cell, mem_Ico, div_le_iff₀ hq', lt_div_iff₀ hq', mul_comm x, digitPrefix, hfr]
  exact (Nat.floor_eq_iff (mul_nonneg hq'.le hx.1)).1 rfl

private theorem volume_cell (q t p : ℕ) :
    volume (cell q t p) = ENNReal.ofReal ((1 : ℝ) / (q : ℝ) ^ t) := by
  rw [cell, Real.volume_Ico, ← sub_div]
  simp

private def avoidingPrefixes (q w : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 => ((avoidingPrefixes q w t) ×ˢ ((Finset.range q).erase w)).image
      (fun pr => q * pr.1 + pr.2)

private theorem prefix_mem_avoiding {q : ℕ} (hq : 0 < q) (w t : ℕ) (x : ℝ)
    (h : ∀ i < t, digitPrefix q (i + 1) x % q ≠ w) :
    digitPrefix q t x ∈ avoidingPrefixes q w t := by
  induction t with
  | zero =>
    simp [avoidingPrefixes, digitPrefix, Nat.floor_eq_zero.mpr (Int.fract_lt_one x)]
  | succ t ih =>
    rw [avoidingPrefixes, Finset.mem_image]
    refine ⟨(digitPrefix q t x, digitPrefix q (t + 1) x % q), ?_, ?_⟩
    · exact Finset.mem_product.2
        ⟨ih (fun i hi => h i (by omega)),
          Finset.mem_erase.2 ⟨h t (by omega), Finset.mem_range.2 (Nat.mod_lt _ hq)⟩⟩
    · rw [← prefix_succ_div hq t x]
      exact Nat.div_add_mod _ _

private theorem card_avoiding {q w : ℕ} (hw : w < q) (t : ℕ) :
    (avoidingPrefixes q w t).card ≤ (q - 1) ^ t := by
  induction t with
  | zero => simp [avoidingPrefixes]
  | succ t ih =>
    rw [avoidingPrefixes, pow_succ]
    apply Finset.card_image_le.trans
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.2 hw), Finset.card_range]
    exact Nat.mul_le_mul_right _ ih

/-- A missing digit permits at most `(q - 1) ^ t` prefixes, each of measure `q⁻ᵗ`. -/
private theorem volume_avoiding {q w : ℕ} (hw : w < q) (t : ℕ) :
    volume {x ∈ Ico (0 : ℝ) 1 | ∀ i < t, digitPrefix q (i + 1) x % q ≠ w} ≤
      ENNReal.ofReal (((q - 1 : ℕ) : ℝ) / q) ^ t := by
  have hq : 0 < q := by omega
  let P := avoidingPrefixes q w t
  have hsub : {x ∈ Ico (0 : ℝ) 1 | ∀ i < t, digitPrefix q (i + 1) x % q ≠ w} ⊆
      ⋃ p ∈ P, cell q t p := by
    rintro x ⟨hx, havoid⟩
    exact mem_iUnion.2 ⟨digitPrefix q t x, mem_iUnion.2
      ⟨prefix_mem_avoiding hq w t x havoid, mem_cell_of_prefix hq hx⟩⟩
  calc
    _ ≤ volume (⋃ p ∈ P, cell q t p) := measure_mono hsub
    _ ≤ ∑ p ∈ P, volume (cell q t p) := measure_biUnion_finset_le _ _
    _ = (P.card : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) / (q : ℝ) ^ t) := by
      simp [volume_cell, nsmul_eq_mul]
    _ ≤ (((q - 1) ^ t : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) / (q : ℝ) ^ t) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_avoiding hw t) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
      push_cast
      rw [div_pow]
      ring_nf

private theorem ratio_pow_le_half {q : ℕ} (hq : 0 < q) :
    (((q - 1 : ℕ) : ℝ) / q) ^ q ≤ 1 / 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let u : ℝ := (q : ℝ)⁻¹
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hratio : ((q - 1 : ℕ) : ℝ) / q = 1 - u := by
    rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one, sub_div, div_self hq'.ne']
    simp [u, one_div]
  have hnonneg : 0 ≤ 1 - u := by rw [← hratio]; positivity
  have htwo : (2 : ℝ) ≤ (1 + u) ^ q := by
    have H := one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) q
    have hqu : (q : ℝ) * u = 1 := mul_inv_cancel₀ hq'.ne'
    simpa only [hqu, one_add_one_eq_two] using H
  have hprod : (1 - u) * (1 + u) ≤ 1 := by nlinarith [sq_nonneg u]
  have H := pow_le_pow_left₀ (mul_nonneg hnonneg (by linarith)) hprod q
  rw [mul_pow, one_pow] at H
  rw [hratio]
  have H' := (mul_le_mul_of_nonneg_left htwo (pow_nonneg hnonneg q)).trans H
  linarith

private def bad (b n w : ℕ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | 2 ≤ b ∧ 2 ≤ n ∧ w < b ^ n ∧
    ∀ i < (b ^ n) ^ 3, digitPrefix (b ^ n) (i + 1) x % (b ^ n) ≠ w}

private theorem size_bounds {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) :
    4 ≤ b ^ n ∧ b ≤ b ^ n ∧ n ≤ b ^ n := by
  have hn' : n ≠ 0 := by omega
  refine ⟨?_, Nat.le_self_pow hn' _, ?_⟩
  · exact (show 4 ≤ 2 ^ n from Nat.pow_le_pow_right (n := 2) (by decide) hn).trans
      (Nat.pow_le_pow_left hb _)
  · exact (Nat.lt_pow_self (show 1 < b by omega)).le

private theorem volume_bad (b n w : ℕ) :
    volume (bad b n w) ≤ ENNReal.ofReal (1 / 2 : ℝ) ^ (4 + b + n + w) := by
  by_cases h : 2 ≤ b ∧ 2 ≤ n ∧ w < b ^ n
  · obtain ⟨hb, hn, hw⟩ := h
    let q := b ^ n
    have hw' : w < q := hw
    obtain ⟨hq, hbq, hnq⟩ := size_bounds hb hn
    have hq' : 0 < q := by dsimp [q]; omega
    have hbudget : 4 + b + n + w ≤ q ^ 2 := by
      change 4 ≤ q at hq
      change b ≤ q at hbq
      change n ≤ q at hnq
      have hq4 : 4 * q ≤ q * q := Nat.mul_le_mul_right q hq
      rw [pow_two]
      omega
    have hratio : 0 ≤ (((q - 1 : ℕ) : ℝ) / q) := by positivity
    have hpow : (((q - 1 : ℕ) : ℝ) / q) ^ (q ^ 3) ≤ (1 / 2 : ℝ) ^ (4 + b + n + w) := calc
      _ = ((((q - 1 : ℕ) : ℝ) / q) ^ q) ^ (q ^ 2) := by
        calc
          _ = (((q - 1 : ℕ) : ℝ) / q) ^ (q * q ^ 2) := by congr 1; ring
          _ = _ := pow_mul _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (q ^ 2) :=
        pow_le_pow_left₀ (pow_nonneg hratio _) (ratio_pow_le_half hq') _
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hbudget
    have hsub : bad b n w ⊆
        {x ∈ Ico (0 : ℝ) 1 | ∀ i < q ^ 3, digitPrefix q (i + 1) x % q ≠ w} :=
      fun _ hx => ⟨hx.1, hx.2.2.2.2⟩
    refine (measure_mono hsub).trans ((volume_avoiding hw' (q ^ 3)).trans ?_)
    rw [← ENNReal.ofReal_pow hratio, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal hpow
  · have hempty : bad b n w = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x hx
      exact h ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
    simp [hempty]

private theorem half_geometric :
    (∑' k : ℕ, ENNReal.ofReal (1 / 2 : ℝ) ^ k) = 2 := by
  simp_rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)), tsum_geometric_two]
  norm_num

/-- The sum of the measures of all word-avoidance events is at most one half. -/
private theorem exists_avoids_bad : ∃ x ∈ Ico (0 : ℝ) 1, ∀ b n w, x ∉ bad b n w := by
  let U := ⋃ b : ℕ, ⋃ n : ℕ, ⋃ w : ℕ, bad b n w
  let c := ENNReal.ofReal (1 / 2 : ℝ)
  have hvol : volume U ≤ c := calc
    _ ≤ ∑' b : ℕ, ∑' n : ℕ, ∑' w : ℕ, volume (bad b n w) :=
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun b =>
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => measure_iUnion_le _))
    _ ≤ ∑' b : ℕ, ∑' n : ℕ, ∑' w : ℕ, c ^ (4 + b + n + w) :=
      ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum fun n =>
        ENNReal.tsum_le_tsum fun w => volume_bad b n w
    _ = c ^ 4 * 2 * 2 * 2 := by
      have hc : (∑' k : ℕ, c ^ k) = 2 := half_geometric
      simp only [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hc]
    _ = c := by
      dsimp [c]
      rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← show ENNReal.ofReal 2 = 2 by norm_num]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num
  have hlt : volume U < volume (Ico (0 : ℝ) 1) := by
    refine hvol.trans_lt ?_
    rw [Real.volume_Ico, sub_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hsub : ¬ Ico (0 : ℝ) 1 ⊆ U :=
    fun hs => (not_le_of_gt hlt) (measure_mono hs)
  obtain ⟨x, hx, hxU⟩ := not_subset.1 hsub
  exact ⟨x, hx, fun b n w h => hxU (mem_iUnion.2
    ⟨b, mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨w, h⟩⟩⟩)⟩

/-- Testing disjoint length-`n` blocks is equivalent to testing digits in base `b ^ n`. -/
private theorem four_feasible : ∃ x : ℝ, covers x 4 := by
  obtain ⟨x, hx, hgood⟩ := exists_avoids_bad
  refine ⟨x, ?_⟩
  intro b hb n hn w hw
  let q := b ^ n
  have hex : ∃ i < q ^ 3, digitPrefix q (i + 1) x % q = w := by
    by_contra! h
    exact hgood b n w ⟨hx, hb, hn, hw, h⟩
  obtain ⟨i, hi, hword⟩ := hex
  have hnq := (size_bounds hb hn).2.2
  have hpositions : n * i + n ≤ q ^ 4 := calc
    _ = n * (i + 1) := by ring
    _ ≤ q * q ^ 3 := Nat.mul_le_mul hnq (by omega)
    _ = _ := by ring
  have hcut : ⌊(b : ℝ) ^ (4 * (n : ℝ))⌋₊ = q ^ 4 := by
    rw [show 4 * (n : ℝ) = ((n * 4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, ← Nat.cast_pow, ← Nat.cast_pow, Nat.floor_natCast]
  refine ⟨n * i, hcut ▸ hpositions, ?_⟩
  unfold block
  unfold digitPrefix at hword
  simpa only [q, Nat.cast_pow, ← pow_mul, Nat.mul_add, Nat.mul_one] using hword

private def feasible : Set ℝ := {a | ∃ x : ℝ, covers x a}

private theorem minimum_mem {d : ℕ} (hd : 0 < d) :
    0 < minimumIndex d ∧ ∃ x : ℝ, covers x ((minimumIndex d : ℝ) / d) := by
  let indices : Set ℕ := {k | 0 < k ∧ ∃ x : ℝ, covers x ((k : ℝ) / d)}
  change sInf indices ∈ indices
  apply Nat.sInf_mem
  obtain ⟨x, hx⟩ := four_feasible
  refine ⟨4 * d, Nat.mul_pos (by decide) hd, x, ?_⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simpa [Nat.cast_mul, hd'] using hx

private theorem minimum_le_ceil {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : a ∈ feasible) :
    (minimumIndex d : ℝ) / d < a + 1 / d := by
  obtain ⟨x, hx⟩ := ha
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha' := one_le_rate hx
  have hpos : 0 < a * d := mul_pos (by linarith) hd'
  have hceil : a * d ≤ (⌈a * d⌉₊ : ℝ) := Nat.le_ceil _
  have hindex : minimumIndex d ≤ ⌈a * d⌉₊ := by
    apply Nat.sInf_le
    exact ⟨by exact_mod_cast (hpos.trans_le hceil), x,
      covers_mono hx ((le_div_iff₀ hd').2 hceil)⟩
  calc
    (minimumIndex d : ℝ) / d ≤ (⌈a * d⌉₊ : ℝ) / d :=
      div_le_div_of_nonneg_right (by exact_mod_cast hindex) hd'.le
    _ < a + 1 / d := by
      calc
        (⌈a * d⌉₊ : ℝ) / d < (a * d + 1) / d :=
          div_lt_div_of_pos_right (Nat.ceil_lt_add_one hpos.le) hd'
        _ = a + 1 / d := by field_simp

/-- The feasible rates on the grids of mesh `1 / d` approach the infimum of all feasible rates. -/
private theorem limit_feasible :
    ∃ Y : ℝ, 1 ≤ Y ∧ Y ≤ 4 ∧
      Tendsto (fun d : ℕ => (minimumIndex d : ℝ) / d) atTop (nhds Y) := by
  have hfour : (4 : ℝ) ∈ feasible := four_feasible
  have hlower : ∀ a ∈ feasible, (1 : ℝ) ≤ a := by
    rintro a ⟨x, hx⟩
    exact one_le_rate hx
  have hb : BddBelow feasible := ⟨1, hlower⟩
  have hne : feasible.Nonempty := ⟨4, hfour⟩
  refine ⟨sInf feasible, le_csInf hne hlower, csInf_le hb hfour, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro y hy
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
    obtain ⟨x, hx⟩ := (minimum_mem (by omega : 0 < d)).2
    exact hy.trans_le (csInf_le hb ⟨x, hx⟩)
  · intro y hy
    obtain ⟨a, ha, hay⟩ := exists_lt_of_csInf_lt hne hy
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - a))
    filter_upwards [eventually_ge_atTop (max N 1)] with d hd
    have hdpos : 0 < d := by omega
    have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hNd : (N : ℝ) ≤ d := by exact_mod_cast (show N ≤ d by omega)
    have hsmall : 1 / (d : ℝ) < y - a := by
      apply (div_lt_iff₀ hd').2
      have hya : 0 < y - a := by linarith
      have h := (div_lt_iff₀ hya).1 (hN.trans_le hNd)
      simpa [mul_comm] using h
    exact (minimum_le_ceil hdpos ha).trans (by linarith)

end OMA.Mo501755

theorem OMA.solution : type_of% @OMA.S_mo_501755.main :=
  ⟨fun _ hd => (OMA.Mo501755.minimum_mem hd).1, OMA.Mo501755.limit_feasible⟩
