import OMAStatements.S_mo_297380

open MeasureTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_297380 (path)

private theorem path_sub {Ω : Type*} (ε : ℕ → Ω → ℝ) (β x y : ℝ)
    (n : ℕ) (ω : Ω) :
    path ε β y n ω - path ε β x n ω = β ^ n * (y - x) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    simp only [path, pow_succ]
    calc
      _ = β * (path ε β y n ω - path ε β x n ω) := by ring
      _ = _ := by rw [ih]; ring

private theorem measurable_path {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℕ m) (ε : ℕ → Ω → ℝ)
    (hε : ∀ n, @Measurable Ω ℝ (F n) _ (ε n))
    (β x : ℝ) (n : ℕ) : @Measurable Ω ℝ (F n) _ (path ε β x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_const.mul (ih.mono (F.mono (Nat.le_succ n)) le_rfl)).add (hε (n + 1))

private theorem exists_small_geometric_tail (c : ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ (N : ℕ) (q : ℝ), q < 1 ∧ HasSum (fun k : ℕ => c * β ^ (N + k + 1)) q := by
  let K := c * β * (1 - β)⁻¹
  have hlim : Tendsto (fun n : ℕ => K * β ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ hβ₁).const_mul K
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists
  refine ⟨N, K * β ^ N, hN, ?_⟩
  have hterms : (fun k : ℕ => c * β ^ (N + k + 1)) =
      fun k : ℕ => (c * β * β ^ N) * β ^ k := by
    funext k
    rw [pow_succ, pow_add]
    ring
  rw [hterms, show K * β ^ N = c * β * β ^ N * (1 - β)⁻¹ by dsimp [K]; ring]
  exact (hasSum_geometric_of_lt_one hβ hβ₁).mul_left (c * β * β ^ N)

-- adapted from `measureReal_countable_union_bound` in proofs/arxiv-1902.03207.R1.H1.lean
private theorem measure_iUnion_le_of_hasSum_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℕ → Set Ω) {b : ℕ → ℝ} {q : ℝ} (r : ℝ≥0∞)
    (hb : ∀ k, 0 ≤ b k) (hs : HasSum b q)
    (hB : ∀ k, μ (B k) ≤ ENNReal.ofReal (b k) * r) :
    μ (⋃ k, B k) ≤ ENNReal.ofReal q * r := by
  calc
    μ (⋃ k, B k) ≤ ∑' k, μ (B k) := measure_iUnion_le B
    _ ≤ ∑' k, ENNReal.ofReal (b k) * r := ENNReal.tsum_le_tsum hB
    _ = ENNReal.ofReal q * r := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hb hs.summable, hs.tsum_eq]

theorem OMA.solution : type_of% @OMA.S_mo_297380.main := by
  intro Ω m μ hprob F ε hε _hergodic hnonneg hbound β x y hβ hβ₁ hx hy
  obtain ⟨C, hC, hbound⟩ := hbound
  wlog hxy : x ≤ y generalizing x y with ih
  · have hsym : {ω | ∀ n, 0 < path ε β x n ω ↔ 0 < path ε β y n ω} =
        {ω | ∀ n, 0 < path ε β y n ω ↔ 0 < path ε β x n ω} := by
      ext ω
      exact forall_congr' fun _ => iff_comm
    rw [hsym]
    exact ih y x hy hx (le_of_not_ge hxy)
  obtain ⟨N, q, hq, hsum⟩ := exists_small_geometric_tail (C * (y - x)) hβ.le hβ₁
  -- A prefix of nonnegative innovations keeps both paths positive through time N.
  let A (n : ℕ) : Set Ω := {ω | ∀ k < n, 0 ≤ ε (k + 1) ω}
  have hA_succ (n : ℕ) : A (n + 1) = A n ∩ {ω | 0 ≤ ε (n + 1) ω} := by
    ext ω
    change (∀ k < n + 1, 0 ≤ ε (k + 1) ω) ↔
      (∀ k < n, 0 ≤ ε (k + 1) ω) ∧ 0 ≤ ε (n + 1) ω
    constructor
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩
    · rintro ⟨h, hn⟩ k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
      · exact h k hkn
      · exact hn
  have hA (n : ℕ) : @MeasurableSet Ω (F n) (A n) ∧ 0 < μ (A n) := by
    induction n with
    | zero =>
      have hA0 : A 0 = univ := by ext ω; simp [A]
      rw [hA0]
      exact ⟨MeasurableSet.univ, by simp⟩
    | succ n ih =>
      rw [hA_succ]
      exact ⟨(F.mono (Nat.le_succ n) _ ih.1).inter
        (measurableSet_le measurable_const (hε (n + 1))), hnonneg n _ ih.1 ih.2⟩
  have prefix_pos {z : ℝ} (hz : 0 < z) {ω : Ω} (hω : ω ∈ A N) :
      ∀ n ≤ N, 0 < path ε β z n ω := by
    intro n
    induction n with
    | zero => exact fun _ => hz
    | succ n ih =>
      intro hn
      change 0 < β * path ε β z n ω + ε (n + 1) ω
      exact add_pos_of_pos_of_nonneg (mul_pos hβ (ih (by omega))) (hω n (by omega))
  -- A later disagreement on the prefix event requires the innovation to land in a shrinking interval.
  let lower (n : ℕ) (ω : Ω) := -(β * path ε β y n ω)
  let upper (n : ℕ) (ω : Ω) := -(β * path ε β x n ω)
  let B (k : ℕ) := A N ∩ {ω | lower (N + k) ω < ε (N + k + 1) ω ∧
    ε (N + k + 1) ω ≤ upper (N + k) ω}
  have hwidth (n : ℕ) (ω : Ω) : upper n ω - lower n ω = β ^ (n + 1) * (y - x) := by
    calc
      _ = β * (path ε β y n ω - path ε β x n ω) := by dsimp [upper, lower]; ring
      _ = _ := by rw [path_sub, pow_succ]; ring
  have hB (k : ℕ) : μ (B k) ≤ ENNReal.ofReal (C * (y - x) * β ^ (N + k + 1)) * μ (A N) := by
    have hlower : @Measurable Ω ℝ (F (N + k)) _ (lower (N + k)) :=
      (measurable_const.mul (measurable_path F ε hε β y _)).neg
    have hupper : @Measurable Ω ℝ (F (N + k)) _ (upper (N + k)) :=
      (measurable_const.mul (measurable_path F ε hε β x _)).neg
    simpa only [B, mul_assoc, mul_left_comm, mul_comm] using
      hbound (N + k) (A N) (lower (N + k)) (upper (N + k)) (β ^ (N + k + 1) * (y - x))
        (F.mono (Nat.le_add_right N k) _ (hA N).1) hlower hupper
        (fun ω => (hwidth (N + k) ω).le)
  have hmass : μ (⋃ k, B k) ≤ ENNReal.ofReal q * μ (A N) :=
    measure_iUnion_le_of_hasSum_mul μ B (μ (A N))
      (fun _ => mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hxy)) (pow_nonneg hβ.le _)) hsum hB
  have hmass_lt : μ (⋃ k, B k) < μ (A N) := by
    refine hmass.trans_lt ?_
    simpa only [one_mul] using
      ENNReal.mul_lt_mul_left (ne_of_gt (hA N).2) (measure_ne_top μ _)
        (ENNReal.ofReal_lt_one.mpr hq)
  have hremain : 0 < μ (A N \ ⋃ k, B k) :=
    (tsub_pos_of_lt hmass_lt).trans_le le_measure_sdiff
  refine hremain.trans_le (measure_mono ?_)
  intro ω hω n
  by_cases hn : n ≤ N
  · exact iff_of_true (prefix_pos hx hω.1 n hn) (prefix_pos hy hω.1 n hn)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N + 1 ≤ n by omega)
  rw [show n = N + k + 1 by omega]
  have hle : path ε β x (N + k + 1) ω ≤ path ε β y (N + k + 1) ω := by
    apply sub_nonneg.mp
    rw [path_sub]
    exact mul_nonneg (pow_nonneg hβ.le _) (sub_nonneg.mpr hxy)
  refine ⟨fun hx' => hx'.trans_le hle, fun hy' => ?_⟩
  by_contra! hx'
  apply hω.2
  apply mem_iUnion.2
  refine ⟨k, hω.1, ?_, ?_⟩
  · change 0 < β * path ε β y (N + k) ω + ε (N + k + 1) ω at hy'
    change -(β * path ε β y (N + k) ω) < ε (N + k + 1) ω
    linarith
  · change β * path ε β x (N + k) ω + ε (N + k + 1) ω ≤ 0 at hx'
    change ε (N + k + 1) ω ≤ -(β * path ε β x (N + k) ω)
    linarith
