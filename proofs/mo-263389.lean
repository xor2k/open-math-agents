import OMAStatements.S_mo_263389
import Mathlib.Tactic.Ring

open OMA.S_mo_263389

private lemma demandPrefix_mono {d : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) :
    Monotone (demandPrefix d) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun t _ _ => hd t)

private lemma product_le_wolsey {d Y : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t)
    (hY : Monotone Y) {i j : ℕ} (hij : i ≤ j) :
    productRhs d Y i j ≤ wolseyRhs d Y i j := by
  have hdemand : (∑ t ∈ Finset.Ico i j, d t) = demandPrefix d j - demandPrefix d i :=
    Finset.sum_Ico_eq_sub d hij
  rw [productRhs, wolseyRhs, ← hdemand, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  have h := hY (Nat.succ_le_of_lt (Finset.mem_Ico.mp ht).2)
  exact mul_le_mul_of_nonneg_left (by linarith) (hd t)

private lemma product_monge {d Y : ℕ → ℝ} (hD : Monotone (demandPrefix d))
    (hY : Monotone Y) {i k j l : ℕ} (hik : i ≤ k) (hjl : j ≤ l) :
    productRhs d Y i l + productRhs d Y k j ≤
      productRhs d Y i j + productRhs d Y k l := by
  apply sub_nonneg.mp
  calc
    productRhs d Y i j + productRhs d Y k l - (productRhs d Y i l + productRhs d Y k j) =
        (demandPrefix d k - demandPrefix d i) * (Y l - Y j) +
          (demandPrefix d l - demandPrefix d j) * (Y k - Y i) := by
      simp only [productRhs]
      ring
    _ ≥ 0 := add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hD hik)) (sub_nonneg.mpr (hY hjl)))
      (mul_nonneg (sub_nonneg.mpr (hD hjl)) (sub_nonneg.mpr (hY hik)))

private lemma exists_rightmost (R : ℕ → ℕ → ℝ) {N i : ℕ} (hi : i < N) :
    ∃ j, Rightmost R N i j := by
  let endpoints := Finset.Ioc i N
  obtain ⟨m, hm, hmax⟩ := endpoints.exists_max_image (R i) ⟨N, Finset.mem_Ioc.mpr ⟨hi, le_rfl⟩⟩
  let maximizers := endpoints.filter (fun j => R i j = R i m)
  have hnonempty : maximizers.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  let j := maximizers.max' hnonempty
  have hj : j ∈ maximizers := Finset.max'_mem _ _
  obtain ⟨hj, hvalue⟩ := Finset.mem_filter.mp hj
  obtain ⟨hij, hjN⟩ := Finset.mem_Ioc.mp hj
  refine ⟨j, ⟨hij, hjN, ?_⟩, ?_⟩
  · intro l hil hlN
    exact (hmax l (Finset.mem_Ioc.mpr ⟨hil, hlN⟩)).trans_eq hvalue.symm
  · intro l hil hlN hl
    exact maximizers.le_max' l (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hil, hlN⟩, hl.trans hvalue⟩)

private lemma rightmost_mono {R : ℕ → ℕ → ℝ} {N i k j l : ℕ}
    (hMonge : ∀ a b c e, a ≤ b → c ≤ e → R a e + R b c ≤ R a c + R b e)
    (hik : i ≤ k) (hj : Rightmost R N i j) (hl : Rightmost R N k l) : j ≤ l := by
  by_contra! hlj
  have hkl := hl.1.1
  have hkj := hkl.trans hlj
  have hjN := hj.1.2.1
  have hleft := hj.1.2.2 l (hik.trans_lt hkl) hl.1.2.1
  have hright := hl.1.2.2 j hkj hjN
  have hcross := hMonge i k l j hik hlj.le
  have htie : R k j = R k l := by linarith
  exact (not_le_of_gt hlj) (hl.2 j hkj hjN htie)

private lemma exists_thresholdEnd {Y : ℕ → ℝ} {N i : ℕ} (hi : i < N)
    (hstep : Y (i + 1) ≤ Y i + 1) : ∃ j, ThresholdEnd Y N i j := by
  let feasible := (Finset.Ioc i N).filter (fun j => Y j ≤ Y i + 1)
  have hnonempty : feasible.Nonempty :=
    ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self i, hi⟩, hstep⟩⟩
  let j := feasible.max' hnonempty
  have hj : j ∈ feasible := Finset.max'_mem _ _
  obtain ⟨hj, hYj⟩ := Finset.mem_filter.mp hj
  obtain ⟨hij, hjN⟩ := Finset.mem_Ioc.mp hj
  refine ⟨j, hij, hjN, hYj, ?_⟩
  intro l hil hlN hYl
  exact feasible.le_max' l (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hil, hlN⟩, hYl⟩)

private lemma thresholdEnd_mono {Y : ℕ → ℝ} (hY : Monotone Y) {N i k j l : ℕ}
    (hik : i ≤ k) (hj : ThresholdEnd Y N i j) (hl : ThresholdEnd Y N k l) : j ≤ l := by
  rcases le_or_gt j k with hjk | hkj
  · exact hjk.trans hl.1.le
  · exact hl.2.2.2 j hkj hj.2.1 (hj.2.2.1.trans (add_le_add (hY hik) le_rfl))

private lemma thresholdEnd_rowMax {d Y : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t)
    (hY : Monotone Y) {N i j : ℕ} (hj : ThresholdEnd Y N i j) :
    RowMax (wolseyRhs d Y) N i j := by
  obtain ⟨hij, hjN, hYj, hlast⟩ := hj
  refine ⟨hij, hjN, ?_⟩
  intro l hil hlN
  let term (t : ℕ) := d t * (1 - (Y (t + 1) - Y i))
  change (∑ t ∈ Finset.Ico i l, term t) ≤ ∑ t ∈ Finset.Ico i j, term t
  rcases le_total l j with hlj | hjl
  · rw [← Finset.sum_Ico_consecutive term hil.le hlj]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro t ht
    have htj := hY (Nat.succ_le_of_lt (Finset.mem_Ico.mp ht).2)
    exact mul_nonneg (hd t) (by linarith)
  · rw [← Finset.sum_Ico_consecutive term hij.le hjl]
    apply add_le_of_nonpos_right
    apply Finset.sum_nonpos
    intro t ht
    obtain ⟨hjt, htl⟩ := Finset.mem_Ico.mp ht
    have hjt' := Nat.lt_succ_of_le hjt
    have hYt : Y i + 1 < Y (t + 1) := by
      apply lt_of_not_ge
      intro h
      exact (not_le_of_gt hjt')
        (hlast (t + 1) (hij.trans hjt') ((Nat.succ_le_of_lt htl).trans hlN) h)
    exact mul_nonpos_of_nonneg_of_nonpos (hd t) (by linarith)

private lemma allCuts_iff_rowMax {R : ℕ → ℕ → ℝ} {stock : ℕ → ℝ} {N : ℕ} {endpoint : ℕ → ℕ}
    (hmax : ∀ i, i < N → RowMax R N i (endpoint i)) :
    AllCuts R stock N ↔ ∀ i, i < N → R i (endpoint i) ≤ stock i := by
  constructor
  · intro hall i hi
    exact hall i (endpoint i) (hmax i hi).1 (hmax i hi).2.1
  · intro hend i j hij hjN
    have hi := hij.trans_le hjN
    exact ((hmax i hi).2.2 j hij hjN).trans (hend i hi)

theorem OMA.solution : type_of% @OMA.S_mo_263389.main := by
  intro d Y N hd hY hstep
  have hMonge : ∀ i k j l, i ≤ k → j ≤ l →
      productRhs d Y i l + productRhs d Y k j ≤ productRhs d Y i j + productRhs d Y k l :=
    fun _ _ _ _ hik hjl => product_monge (demandPrefix_mono hd) hY hik hjl
  have hProduct (i : ℕ) : ∃ j, i < N → Rightmost (productRhs d Y) N i j := by
    by_cases hi : i < N
    · obtain ⟨j, hj⟩ := exists_rightmost (productRhs d Y) hi
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h => (hi h).elim⟩
  have hCumulative (i : ℕ) : ∃ j, i < N → ThresholdEnd Y N i j := by
    by_cases hi : i < N
    · obtain ⟨j, hj⟩ := exists_thresholdEnd hi (hstep i)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h => (hi h).elim⟩
  choose productEnd hProduct using hProduct
  choose cumulativeEnd hCumulative using hCumulative
  have hWolsey (i : ℕ) (hi : i < N) := thresholdEnd_rowMax hd hY (hCumulative i hi)
  refine ⟨fun _ _ hij => product_le_wolsey hd hY hij, hMonge, productEnd, cumulativeEnd,
    hProduct, fun i hi => ⟨hCumulative i hi, hWolsey i hi⟩, ?_, ?_⟩
  · intro i k hik hk
    have hi := hik.trans_lt hk
    exact ⟨rightmost_mono hMonge hik (hProduct i hi) (hProduct k hk),
      thresholdEnd_mono hY hik (hCumulative i hi) (hCumulative k hk)⟩
  · intro stock
    exact ⟨allCuts_iff_rowMax (fun i hi => (hProduct i hi).1), allCuts_iff_rowMax hWolsey⟩
