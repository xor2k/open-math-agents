import OMAStatements.S_mo_311350

namespace OMA.Mo311350

open MeasureTheory
open scoped ENNReal

noncomputable section

private abbrev OffPivot {n : ℕ} (k : Fin n) := { j : Fin n // j ≠ k }

private abbrev GridData {n : ℕ} (m : ℕ) (k : Fin n) :=
  (Fin n → OffPivot k → Fin (2 * m + 1)) × (OffPivot k → Fin (2 * m + 1))

private def grid {m : ℕ} (q : Fin (2 * m + 1)) : ℝ :=
  (q.val : ℝ) / m - 1

private theorem abs_grid_le_one {m : ℕ} (hm : 0 < (m : ℝ)) (q : Fin (2 * m + 1)) :
    |grid q| ≤ 1 := by
  have hq : (q.val : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (Nat.le_of_lt_succ q.isLt)
  have hlo : 0 ≤ (q.val : ℝ) / m := by positivity
  have hhi : (q.val : ℝ) / m ≤ 2 := (div_le_iff₀ hm).2 hq
  rw [grid, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem exists_grid {m : ℕ} (hm : 0 < (m : ℝ)) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ q : Fin (2 * m + 1), |x - grid q| ≤ 1 / (m : ℝ) := by
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  let t : ℝ := (x + 1) * m
  have htlo : 0 ≤ t := mul_nonneg (by linarith) hm.le
  have hthi : t ≤ 2 * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hm.le
  have hq : ⌊t⌋₊ < 2 * m + 1 := (Nat.floor_lt htlo).2 (by push_cast; linarith)
  refine ⟨⟨⌊t⌋₊, hq⟩, ?_⟩
  have hlo : (⌊t⌋₊ : ℝ) / m ≤ x + 1 := (div_le_iff₀ hm).2 (Nat.floor_le htlo)
  have hhi : x + 1 ≤ ((⌊t⌋₊ : ℝ) + 1) / m :=
    (le_div_iff₀ hm).2 (Nat.lt_floor_add_one t).le
  rw [add_div] at hhi
  change |x - ((⌊t⌋₊ : ℝ) / m - 1)| ≤ 1 / (m : ℝ)
  rw [abs_of_nonneg (by linarith)]
  linarith

private theorem card_offPivot {n : ℕ} (k : Fin n) :
    Fintype.card (OffPivot k) = n - 1 := by
  change Fintype.card { j : Fin n // ¬ j = k } = n - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private theorem card_gridData {n : ℕ} (m : ℕ) (k : Fin n) :
    Fintype.card (GridData m k) = (2 * m + 1) ^ (n * n - 1) := by
  simp only [GridData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_offPivot,
    ← pow_mul, ← pow_add]
  congr 1
  have hn : 0 < n := (Nat.zero_le k.val).trans_lt k.isLt
  have hnn : n ≤ n * n := by nlinarith
  rw [Nat.sub_mul, one_mul]
  omega

private theorem card_centers (n m : ℕ) :
    Fintype.card (Σ k : Fin n, GridData m k) = n * (2 * m + 1) ^ (n * n - 1) := by
  simp only [Fintype.card_sigma, card_gridData, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- A singular matrix has a column expressible using the others with coefficients of
absolute value at most one. -/
private theorem exists_pivot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det = 0) :
    ∃ (k : Fin n) (c : OffPivot k → ℝ),
      (∀ j, |c j| ≤ 1) ∧ (∀ i, A i k = -∑ j : OffPivot k, A i j.val * c j) := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    simpa only [Pi.zero_apply] using Function.ne_iff.mp hv
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |v j|) ⟨j₀, Finset.mem_univ _⟩
  have hvk : v k ≠ 0 := abs_pos.mp ((abs_pos.mpr hj₀).trans_le (hk _ (Finset.mem_univ _)))
  refine ⟨k, fun j => v j.val / v k, ?_, ?_⟩
  · intro j
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hvk), one_mul]
    exact hk _ (Finset.mem_univ _)
  · intro i
    have hrow : ∑ j : Fin n, A i j * v j = 0 := by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hAv i
    have hsum : (∑ j : OffPivot k, A i j.val * v j.val) + A i k * v k = 0 := by
      rw [← Finset.sum_subtype (Finset.univ.erase k) (fun j => by simp) (fun j => A i j * v j),
        Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      exact hrow
    calc
      A i k = (-∑ j : OffPivot k, A i j.val * v j.val) / v k :=
        (eq_div_iff hvk).2 (by linarith)
      _ = -∑ j : OffPivot k, A i j.val * (v j.val / v k) := by
        simp only [neg_div, Finset.sum_div, mul_div_assoc]

private def center {n m : ℕ} (s : Σ k : Fin n, GridData m k) (i j : Fin n) : ℝ :=
  if h : j = s.1 then
    -∑ l : OffPivot s.1, grid (s.2.1 i l) * grid (s.2.2 l)
  else
    grid (s.2.1 i ⟨j, h⟩)

private theorem product_error {a b a' b' δ : ℝ} (ha : |a| ≤ 1) (hb' : |b'| ≤ 1)
    (h₁ : |a - a'| ≤ δ) (h₂ : |b - b'| ≤ δ) : |a * b - a' * b'| ≤ δ + δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h₁
  calc
    |a * b - a' * b'| = |a * (b - b') + (a - a') * b'| := by
      congr 1
      ring
    _ ≤ |a * (b - b')| + |(a - a') * b'| := abs_add_le _ _
    _ ≤ 1 * δ + δ * 1 := by
      rw [abs_mul, abs_mul]
      gcongr
    _ = δ + δ := by simp

/-- Rounding the free entries and the coefficients controls the error in each entry. -/
private theorem exists_center {n m : ℕ} (hm : 0 < (m : ℝ))
    {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det = 0)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : Σ k : Fin n, GridData m k, ∀ i j, |A i j - center s i j| ≤ (2 * n + 1) / (m : ℝ) := by
  classical
  obtain ⟨k, c, hc, hcol⟩ := exists_pivot hdet
  have hAabs (i j : Fin n) : |A i j| ≤ 1 :=
    (abs_of_nonneg (hA i j).1).trans_le (hA i j).2
  choose a ha using fun i (j : OffPivot k) => exists_grid hm (hAabs i j.val)
  choose b hb using fun j => exists_grid hm (hc j)
  refine ⟨⟨k, (a, b)⟩, ?_⟩
  intro i j
  by_cases hj : j = k
  · subst j
    rw [center, dif_pos rfl, hcol i, neg_sub_neg, abs_sub_comm, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _l : OffPivot k, (2 : ℝ) / m := by
        apply Finset.sum_le_sum
        intro l _
        rw [show (2 : ℝ) / m = 1 / m + 1 / m by ring]
        exact product_error (hAabs i l.val) (abs_grid_le_one hm (b l)) (ha i l) (hb l)
      _ = ((n - 1 : ℕ) : ℝ) * (2 / m) := by
        simp only [Finset.sum_const, Finset.card_univ, card_offPivot, nsmul_eq_mul]
      _ ≤ (2 * n + 1) / (m : ℝ) := by
        have hn : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        rw [← mul_div_assoc]
        exact (div_le_div_iff_of_pos_right hm).2 (by linarith)
  · rw [center, dif_neg hj]
    exact (ha i ⟨j, hj⟩).trans
      ((div_le_div_iff_of_pos_right hm).2 (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private def box {n : ℕ} (C : Fin n → Fin n → ℝ) (r : ℝ) : Set (Fin n → Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.pi Set.univ fun j => Set.Icc (C i j - r) (C i j + r)

private theorem volume_box {n : ℕ} (C : Fin n → Fin n → ℝ) (r : ℝ) :
    volume (box C r) = ENNReal.ofReal (2 * r) ^ (n * n) := by
  have h (x : ℝ) : x + r - (x - r) = 2 * r := by ring
  simp only [box, volume_pi_pi, Real.volume_Icc, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]

end

open OMA.S_mo_311350

private theorem bound : type_of% @OMA.S_mo_311350.main := by
  classical
  intro n m hm ε _hε
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let r : ℝ := ε + (2 * n + 1) / m
  let boxes (s : Σ k : Fin n, GridData m k) := box (center s) r
  have hcover : neighborhood n ε ⊆ ⋃ s, boxes s := by
    rintro B ⟨A, hdet, hA, hdist⟩
    obtain ⟨s, hs⟩ := exists_center hm' hdet hA
    refine Set.mem_iUnion.2 ⟨s, Set.mem_pi.2 (fun i _ => Set.mem_pi.2 (fun j _ => ?_))⟩
    have hij : |B i j - A i j| < ε := by
      have h := PiLp.dist_apply_le
        (WithLp.toLp 2 (fun p : Fin n × Fin n => B p.1 p.2) : EuclideanSpace ℝ (Fin n × Fin n))
        (WithLp.toLp 2 (fun p : Fin n × Fin n => A p.1 p.2)) (i, j)
      simpa only [PiLp.toLp_apply, Real.dist_eq] using h.trans_lt hdist
    have htotal : |B i j - center s i j| ≤ r :=
      (abs_sub_le _ (A i j) _).trans (add_le_add hij.le (hs i j))
    obtain ⟨hlo, hhi⟩ := abs_le.mp htotal
    exact ⟨by linarith, by linarith⟩
  calc
    volume (neighborhood n ε) ≤ volume (⋃ s, boxes s) := measure_mono hcover
    _ ≤ ∑' s, volume (boxes s) := measure_iUnion_le boxes
    _ = _ := by
      simp only [tsum_fintype, boxes, volume_box, Finset.sum_const, Finset.card_univ, card_centers,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, r]

end OMA.Mo311350

theorem OMA.solution : type_of% @OMA.S_mo_311350.main := OMA.Mo311350.bound
