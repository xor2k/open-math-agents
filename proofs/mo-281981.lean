import OMAStatements.S_mo_281981

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

namespace OMA.S_mo_281981

private theorem abs_coord_sub_le_dist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (x - y) i)

private theorem sphere_coord {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ x i = t := by
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card
    (α := Fin n) (by simpa using (show 1 < n from hn)) i
  have ht' : 0 ≤ 1 - t ^ 2 := by
    have := abs_le.mp ht
    nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ 1 + t by linarith)]
  let u := EuclideanSpace.single i t
  let v := EuclideanSpace.single j (Real.sqrt (1 - t ^ 2))
  have huv : ⟪u, v⟫ = 0 := by
    simp [u, v, EuclideanSpace.inner_single_left, hji.symm]
  refine ⟨u + v, ?_, ?_⟩
  · have hs : ‖u + v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, huv]
      simp [u, v, Real.norm_eq_abs, Real.sq_sqrt ht']
    nlinarith [norm_nonneg (u + v)]
  · simp [u, v, PiLp.add_apply, hji.symm]

/-- The projected intervals cover an interval of length two. -/
private theorem coordinate_card {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {A : Fin n → Finset ℝ} (hA : Covers A ε) (i : Fin n) :
    1 / ε ≤ ((A i).card : ℝ) := by
  let I (a : ℝ) := Set.Icc (a - ε) (a + ε)
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ ⋃ a ∈ A i, I a := by
    intro t ht
    obtain ⟨x, hx, hxi⟩ := sphere_coord hn i (abs_le.mpr ht)
    obtain ⟨y, hy, hxy⟩ := hA x hx
    refine Set.mem_iUnion.mpr ⟨y i, Set.mem_iUnion.mpr ⟨hy i, ?_⟩⟩
    have h := abs_lt.mp ((abs_coord_sub_le_dist x y i).trans_lt hxy)
    rw [hxi] at h
    change y i - ε ≤ t ∧ t ≤ y i + ε
    constructor <;> linarith [h.1, h.2]
  have hvol : volume (Set.Icc (-1 : ℝ) 1) ≤ ∑ a ∈ A i, volume (I a) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le (A i) I)
  have hlength (a : ℝ) : volume (I a) = ENNReal.ofReal (2 * ε) := by
    change volume (Set.Icc (a - ε) (a + ε)) = _
    rw [Real.volume_Icc]
    congr 1
    ring
  simp only [hlength, Real.volume_Icc, sub_neg_eq_add, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  apply (div_le_iff₀ hε).2
  linarith

private theorem cost_lower {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {A : Fin n → Finset ℝ} (hA : Covers A ε) :
    (n : ℝ) / ε ≤ (cost A : ℝ) := by
  calc
    (n : ℝ) / ε = ∑ _i : Fin n, (1 : ℝ) / ε := by simp [div_eq_mul_inv]
    _ ≤ (cost A : ℝ) := by
      simp only [cost, Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => coordinate_card hn hε hA i

private theorem one_dim_cost {ε : ℝ} (hε : 0 < ε) {A : Fin 1 → Finset ℝ}
    (hA : Covers A ε) (hmin : ∀ B : Fin 1 → Finset ℝ, Covers B ε → cost A ≤ cost B) :
    cost A = if ε ≤ 1 then 2 else 1 := by
  classical
  have hpos : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp
  obtain ⟨p, hp, hpd⟩ := hA _ hpos
  have hcard : 1 ≤ (A 0).card := Finset.card_pos.mpr ⟨p 0, hp 0⟩
  have hc : cost A = (A 0).card := by simp [cost]
  split_ifs with h
  · let B : Fin 1 → Finset ℝ := fun _ => {-1, 1}
    have hB : Covers B ε := by
      intro x hx
      refine ⟨x, ?_, by simpa using hε⟩
      have hsq := EuclideanSpace.real_norm_sq_eq x
      rw [hx, one_pow, Fin.sum_univ_one] at hsq
      have hx0 : x 0 = -1 ∨ x 0 = 1 :=
        (sq_eq_one_iff.mp hsq.symm).symm
      intro i
      rw [Subsingleton.elim i (0 : Fin 1)]
      simpa [B] using hx0
    have hupper : cost A ≤ 2 := (hmin B hB).trans (by norm_num [B, cost, Fin.sum_univ_one])
    have hneg : ‖EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)‖ = 1 := by
      simp
    obtain ⟨q, hq, hqd⟩ := hA _ hneg
    have hp' : |1 - p 0| < ε := by
      simpa [PiLp.single_apply] using (abs_coord_sub_le_dist _ p 0).trans_lt hpd
    have hq' : |-1 - q 0| < ε := by
      simpa [PiLp.single_apply] using (abs_coord_sub_le_dist _ q 0).trans_lt hqd
    have hne : p 0 ≠ q 0 := by
      intro he
      rw [he] at hp'
      linarith [(abs_lt.mp hp').2, (abs_lt.mp hq').1]
    have hpair : {p 0, q 0} ⊆ A 0 :=
      Finset.insert_subset (hp 0) (Finset.singleton_subset_iff.mpr (hq 0))
    have hlower : 2 ≤ (A 0).card := by
      simpa [hne] using Finset.card_le_card hpair
    omega
  · let B : Fin 1 → Finset ℝ := fun _ => {0}
    have hB : Covers B ε := by
      intro x hx
      exact ⟨0, by simp [B], by simpa [hx] using lt_of_not_ge h⟩
    have hupper : cost A ≤ 1 := (hmin B hB).trans (by simp [B, cost])
    omega

/-- A geometric grid translated to start at zero. -/
private def level (r c : ℝ) (k : ℕ) : ℝ := c * (r ^ k - 1)

private theorem round_nonneg {r c : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) {u : ℝ} (hu : 0 ≤ u) :
    ∀ m : ℕ, u ≤ level r c m →
      ∃ k ≤ m, |u - level r c k| ≤ (r - 1) * (u + c) := by
  intro m
  induction m with
  | zero =>
    intro h
    have hu0 : u = 0 := le_antisymm (by simpa [level] using h) hu
    subst u
    exact ⟨0, le_rfl, by simpa [level] using mul_nonneg (sub_nonneg.mpr hr) hc⟩
  | succ m ih =>
    intro h
    by_cases hm : u ≤ level r c m
    · obtain ⟨k, hk, hku⟩ := ih hm
      exact ⟨k, hk.trans (Nat.le_succ m), hku⟩
    · have hlt : level r c m < u := lt_of_not_ge hm
      refine ⟨m, Nat.le_succ m, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      calc
        u - level r c m ≤ level r c (m + 1) - level r c m := sub_le_sub_right h _
        _ = (r - 1) * (level r c m + c) := by simp [level, pow_succ]; ring
        _ ≤ (r - 1) * (u + c) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hlt.le c) (sub_nonneg.mpr hr)

private theorem grid_cover {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Fin n → Finset ℝ, Covers B ε ∧ cost B ≤ n * (2 * (steps n ε + 1)) := by
  classical
  let s := Real.sqrt (n : ℝ)
  let c : ℝ := 1 / s
  let r : ℝ := 1 + ε / 3
  let m := steps n ε
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.2 hnR
  have hc : 0 < c := one_div_pos.mpr hs
  have hr : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrlog : 0 < Real.log r := Real.log_pos hr
  have hlog : Real.log (1 + s) ≤ (m : ℝ) * Real.log r := by
    apply (div_le_iff₀ hrlog).mp
    exact Nat.le_ceil _
  have hpow : 1 + s ≤ r ^ m := by
    apply (Real.log_le_log_iff (by linarith) (pow_pos hr0 _)).mp
    rwa [Real.log_pow]
  have hend : 1 ≤ level r c m := by
    calc
      1 = c * s := by simp [c, hs.ne']
      _ ≤ level r c m := mul_le_mul_of_nonneg_left (by linarith) hc.le
  let K := Finset.range (m + 1)
  let G := K.image (level r c) ∪ K.image (fun k => -level r c k)
  have hG (t : ℝ) (ht : |t| ≤ 1) :
      ∃ a ∈ G, |t - a| ≤ (ε / 3) * (|t| + c) := by
    obtain ⟨k, hkm, hk⟩ :=
      round_nonneg hr.le hc.le (abs_nonneg t) m (ht.trans hend)
    have hK : k ∈ K := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
    have hr' : r - 1 = ε / 3 := by dsimp [r]; ring
    rw [hr'] at hk
    by_cases ht0 : 0 ≤ t
    · exact ⟨level r c k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hK),
        by simpa only [abs_of_nonneg ht0] using hk⟩
    · refine ⟨-level r c k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hK), ?_⟩
      rw [abs_of_neg (lt_of_not_ge ht0)] at hk ⊢
      rw [← abs_neg (t - -level r c k)]
      rwa [show -(t - -level r c k) = -t - level r c k by ring]
  refine ⟨fun _ => G, ?_, ?_⟩
  · intro x hx
    have habs (i : Fin n) : |x i| ≤ 1 := by
      simpa only [Real.norm_eq_abs, hx] using (PiLp.norm_apply_le x i)
    choose a ha herr using fun i => hG (x i) (habs i)
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
    refine ⟨y, ha, ?_⟩
    have hx2 : ∑ i, (x i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
    have hc2 : (n : ℝ) * c ^ 2 = 1 := by
      rw [show c = 1 / s from rfl, div_pow, one_pow, show s ^ 2 = (n : ℝ) from
        Real.sq_sqrt hnR.le, mul_one_div_cancel hnR.ne']
    -- The squared coordinate errors are controlled by the unit norm and the constant offset.
    have hterm (i : Fin n) :
        (x i - y i) ^ 2 ≤ 2 * (ε / 3) ^ 2 * ((x i) ^ 2 + c ^ 2) := by
      calc
        (x i - y i) ^ 2 = |x i - y i| ^ 2 := (sq_abs _).symm
        _ ≤ ((ε / 3) * (|x i| + c)) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (herr i)
        _ ≤ 2 * (ε / 3) ^ 2 * ((x i) ^ 2 + c ^ 2) := by
          rw [mul_pow, ← sq_abs (x i), mul_comm 2, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          nlinarith [sq_nonneg (|x i| - c)]
    have hdist : dist x y ^ 2 ≤ 4 * (ε / 3) ^ 2 := calc
      dist x y ^ 2 = ∑ i, (x i - y i) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
        rfl
      _ ≤ ∑ i, 2 * (ε / 3) ^ 2 * ((x i) ^ 2 + c ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * (ε / 3) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hx2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc2]
        ring
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp (hdist.trans_lt (by nlinarith [sq_pos_of_pos hε]))
  · have hcard : G.card ≤ 2 * (m + 1) := calc
      _ ≤ (K.image (level r c)).card + (K.image (fun k => -level r c k)).card :=
        Finset.card_union_le _ _
      _ ≤ K.card + K.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (m + 1) := by simp [K, two_mul]
    simpa [cost, m] using Nat.mul_le_mul_left n hcard

end OMA.S_mo_281981

open OMA.S_mo_281981 in
theorem OMA.solution : type_of% @OMA.S_mo_281981.main := by
  classical
  intro n hn ε hε
  obtain ⟨B, hB, hbound⟩ := grid_cover hn hε
  let P (k : ℕ) := ∃ A : Fin n → Finset ℝ, Covers A ε ∧ cost A = k
  have hex : ∃ k, P k := ⟨cost B, B, hB, rfl⟩
  obtain ⟨A, hA, hc⟩ := Nat.find_spec hex
  have hmin (C : Fin n → Finset ℝ) (hC : Covers C ε) : cost A ≤ cost C := by
    rw [hc]
    exact Nat.find_min' hex (show P (cost C) from ⟨C, hC, rfl⟩)
  refine ⟨A, hA, hmin, (hmin B hB).trans hbound, fun h => cost_lower h hε hA, ?_⟩
  rintro rfl
  exact one_dim_cost hε hA hmin
