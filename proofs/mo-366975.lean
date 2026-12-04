import OMAStatements.S_mo_366975

open OMA.S_mo_366975

theorem OMA.solution : type_of% @OMA.S_mo_366975.main := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let a : ℝ := ε / 10
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hsmall : 5 * a < ε := by
    dsimp [a]
    linarith
  have hmem (t x y : ℝ) (ht : |t| < ε) (hx : |x| < ε) (hy : |y| < ε) :
      (t, x, y) ∈ U := by
    apply hball
    change dist (t, x, y) (0, 0, 0) < ε
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro ht (And.intro hx hy)
  let p : Minkowski := (0, 3 * a, 0)
  let q : Minkowski := (0, -(3 * a), 0)
  let r : Minkowski := (3 * a, 0, 0)
  let s : Minkowski := (5 * a, 0, 4 * a)
  have hp : p ∈ U := by
    apply hmem <;> apply abs_lt.mpr <;> constructor <;> linarith
  have hq : q ∈ U := by
    apply hmem <;> apply abs_lt.mpr <;> constructor <;> linarith
  have hr : r ∈ U := by
    apply hmem <;> apply abs_lt.mpr <;> constructor <;> linarith
  have hs : s ∈ U := by
    apply hmem <;> apply abs_lt.mpr <;> constructor <;> linarith
  have hpr : causal p r := by
    dsimp [causal, p, r]
    constructor <;> nlinarith
  have hqr : causal q r := by
    dsimp [causal, q, r]
    constructor <;> nlinarith
  have hps : causal p s := by
    dsimp [causal, p, s]
    constructor <;> nlinarith
  have hqs : causal q s := by
    dsimp [causal, q, s]
    constructor <;> nlinarith
  refine ⟨p, hp, q, hq, ⟨r, hr, hpr, hqr⟩, ?_⟩
  rintro ⟨⟨t, x, y⟩, _, hpj, hqj, hjleast⟩
  have hjr := hjleast r hr hpr hqr
  have hjs := hjleast s hs hps hqs
  change 0 ≤ t ∧ (x - 3 * a)^2 + (y - 0)^2 ≤ (t - 0)^2 at hpj
  change 0 ≤ t ∧ (x - -(3 * a))^2 + (y - 0)^2 ≤ (t - 0)^2 at hqj
  change t ≤ 3 * a ∧ (0 - x)^2 + (0 - y)^2 ≤ (3 * a - t)^2 at hjr
  change t ≤ 5 * a ∧ (0 - x)^2 + (4 * a - y)^2 ≤ (5 * a - t)^2 at hjs
  have ht : t = 3 * a := by
    by_contra hne
    have hlt : t < 3 * a := lt_of_le_of_ne hjr.1 hne
    have hprod := mul_pos (sub_pos.mpr hlt) (show 0 < 3 * a + t by linarith [hpj.1])
    nlinarith only [hpj.2, hqj.2, hprod, sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by
    by_contra hne
    have hypos := sq_pos_of_ne_zero hne
    rw [ht] at hpj hqj
    nlinarith only [hpj.2, hqj.2, sq_nonneg x, hypos]
  rw [ht, hy] at hjs
  nlinarith only [hjs.2, sq_nonneg x, mul_pos ha ha]
