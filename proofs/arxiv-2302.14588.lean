import OMAStatements.S_arxiv_2302_14588

open OMA.S_arxiv_2302_14588

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  let K : ℝ := max 1 lam
  have hK : 0 ≤ K := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left 1 lam)
  refine ⟨(K + 1) * ((M : ℝ) + 1), by positivity, ?_⟩
  intro n f hf x y a b ha hb
  let r := f x + (f x - a) / lam
  let R := separation x y r b
  change separation x y a b ≤ (K + 1) * ((M : ℝ) + 1) * R
  have hdist : dist x y ≤ R := by
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg (r - b)))
  have hgap : |r - b| ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg (dist x y))
  have hgraph : |f x - f y| ≤ (M : ℝ) * R := by
    have h := hf.dist_le_mul x y
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist M.coe_nonneg)
  let u := (a - f x) / lam
  let v := b - f y
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha.le) hlam.le
  have hv : 0 ≤ v := sub_nonneg.mpr hb.le
  have hscaled : lam * u = a - f x := by
    dsimp [u]
    rw [mul_comm, div_mul_cancel₀ _ hlam.ne']
  have hsum : u + v ≤ ((M : ℝ) + 1) * R := by
    have h : u + v = (f x - f y) - (r - b) := by
      dsimp [u, v, r]
      ring
    rw [h, add_mul, one_mul]
    linarith only [hgraph, hgap, le_abs_self (f x - f y), neg_le_abs (r - b)]
  have hheights : (a - f x) + (b - f y) ≤ K * (((M : ℝ) + 1) * R) := by
    calc
      _ = lam * u + 1 * v := by rw [hscaled, one_mul]
      _ ≤ K * u + K * v :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right 1 lam) hu)
          (mul_le_mul_of_nonneg_right (le_max_left 1 lam) hv)
      _ = K * (u + v) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hK
  have hvertical : |a - b| ≤ |f x - f y| + ((a - f x) + (b - f y)) := by
    apply abs_le.mpr
    constructor <;> linarith only [ha, hb, le_abs_self (f x - f y), neg_le_abs (f x - f y)]
  have hsep : separation x y a b ≤ dist x y + |a - b| := by
    unfold separation
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← sq_abs (a - b)]
    nlinarith only [mul_nonneg (dist_nonneg (x := x) (y := y)) (abs_nonneg (a - b))]
  calc
    separation x y a b ≤ dist x y + |a - b| := hsep
    _ ≤ R + ((M : ℝ) * R + K * (((M : ℝ) + 1) * R)) :=
      add_le_add hdist (hvertical.trans (add_le_add hgraph hheights))
    _ = _ := by ring
